-- | The runtime routines the three back ends share, written once against "Keel.Asm"
-- (spec/backends.md). Each back end's @emitRuntime@ calls these with its own emitters; what
-- only one target has (host I/O, sockets, RISC-V printing and traps) stays there.
module Keel.Runtime (alloc, dropBlock, dropFields, dropReuse, freeBlock, arenaOpen, arenaClose, arrays, markMt, dupMt, refillSlab, incRef) where

import Control.Monad (unless, when)
import Data.Bits (shiftL)
import Keel.Asm
import Keel.Lower (arrayLayout, countBitsMT, countBitsST, countMaskMT, countShift, countUnit, fieldLayouts, immortalShifted, layoutMask, numLargeBins)

-- | The array routines. Payload [length, capacity, elements…]; the layout is arrayLayout plus
-- the kind: 0 for 4-byte elements, 1 for 8-byte ones, 2 for pointers, 3 for bytes. On RV32 a kind-1
-- element is two words, its high half in the next argument register. The header's size field
-- is capacity + 2 words, capped at 255 (larger blocks are never recycled anyway). An update
-- to an array nothing else references happens in place; otherwise the array is copied first.
arrays :: Monad m => Asm m -> Integer -> m ()
arrays a maxSmall = do
  arrayAlloc a
  arrayNew a
  arrayClone a
  arraySet a
  arrayPush a maxSmall
  arrayPop a
  bytesCompare a

-- | _keel_array_alloc: A 0 = capacity, A 1 = kind → A 0 = an empty array.
arrayAlloc :: Monad m => Asm m -> m ()
arrayAlloc a = do
  fn a "_keel_array_alloc"
  frame a 3
  store a Word (A 0) Sp (slot a 0)
  store a Word (A 1) Sp (slot a 1)
  elemWords a (A 0) (A 0) (A 1) (T 0)
  store a Word (A 0) Sp (slot a 2)
  mov a (A 1) (I 0)
  call a "_keel_alloc"
  load a Word (T 0) Sp (slot a 0)
  load a Word (T 1) Sp (slot a 1)
  mov a (T 2) (I (countUnit + arrayLayout)) -- count 1, the kind's layout
  op a Add (T 2) (T 2) (R (T 1))
  store a (Half32 False) (T 2) (A 0) (-8)
  load a Word (T 3) Sp (slot a 2) -- its words, capped at 255
  capWords a (T 3) (T 4)
  store a (Half32 False) (T 3) (A 0) (-4)
  mov a (T 4) (I 0)
  store a Word (T 4) (A 0) 0
  store a Word (T 0) (A 0) (wordBytes a)
  unframe a 3
  ret a

-- | _keel_array_new: A 0 = length, A 1 = the element (owned), A 2 = kind → A 0.
arrayNew :: Monad m => Asm m -> m ()
arrayNew a = do
  fn a "_keel_array_new"
  frame a 4
  branch a Lts (A 0) (I 0) "_keel_panic_bounds"
  store a Word (A 1) Sp (slot a 0)
  store a Word (A 2) Sp (slot a 1)
  store a Word (A 0) Sp (slot a 2)
  when rv32 $ store a Word (A 3) Sp (slot a 3) -- an 8-byte element's high half
  mov a (A 1) (R (A 2))
  call a "_keel_array_alloc"
  load a Word (T 0) Sp (slot a 2)
  load a Word (T 1) Sp (slot a 0)
  load a Word (T 2) Sp (slot a 1)
  store a Word (T 0) (A 0) 0
  mov a (T 3) (I 0)
  branch a Eq (T 2) (I 0) fill4
  op a Sub (T 4) (T 2) (I 3)
  branch a Eq (T 4) (I 0) fill1
  when rv32 $ op a Sub (T 4) (T 2) (I 1) >> branch a Eq (T 4) (I 0) fill8
  label a fill
  branch a Geu (T 3) (R (T 0)) filled
  addScaled a (T 4) (A 0) (T 3) (wordShift a)
  store a Word (T 1) (T 4) elems
  op a Add (T 3) (T 3) (I 1)
  jump a fill
  label a fill4
  branch a Geu (T 3) (R (T 0)) filled
  addScaled a (T 4) (A 0) (T 3) 2
  store a (Half32 False) (T 1) (T 4) elems
  op a Add (T 3) (T 3) (I 1)
  jump a fill4
  label a fill1
  branch a Geu (T 3) (R (T 0)) filled
  op a Add (T 4) (A 0) (R (T 3))
  store a Byte (T 1) (T 4) elems
  op a Add (T 3) (T 3) (I 1)
  jump a fill1
  when rv32 $ do
    label a fill8
    load a Word (T 5) Sp (slot a 3)
    label a fill8Loop
    branch a Geu (T 3) (R (T 0)) filled
    addScaled a (T 4) (A 0) (T 3) 3
    store a Word (T 1) (T 4) 8
    store a Word (T 5) (T 4) 12
    op a Add (T 3) (T 3) (I 1)
    jump a fill8Loop
  label a filled
  mov a (T 4) (I 2)
  branch a Ne (T 2) (R (T 4)) done
  -- The element now has n references in the array; the caller gave one.
  branch a Eq (T 0) (I 0) dropIt
  load a (Half32 True) (T 4) (T 1) (-8)
  branch a Lts (T 4) (I 0) done
  when (usesPar a) $ do
    lSt <- newLabel a
    lMtImm <- newLabel a
    branchBit a False 30 (T 4) (T 3) lSt
    -- MT element: check ST overflow (count == 0) or large delta (>= 2^countBitsMT) -> immortalize.
    mov a (T 3) (I countMaskMT)
    op a And (T 3) (T 3) (R (T 4))
    branch a Eq (T 3) (I 0) lMtImm
    op a Sub (T 5) (T 0) (I 1)
    branch a Eq (T 5) (I 0) done
    mov a (T 3) (I (1 `shiftL` countBitsMT))
    branch a Geu (T 5) (R (T 3)) lMtImm
    op a Shl (T 5) (T 5) (I (toInteger countShift))
    atomicAdd32 a (T 3) (T 1) (R (T 5)) (T 4) (A 1)
    jump a done
    label a lMtImm
    atomicOr32 a (T 1) 0x80000000 (T 3) (T 4)
    jump a done
    label a lSt
  op a Shr (T 5) (T 4) (I (toInteger countShift)) -- the count
  op a Add (T 5) (T 5) (R (T 0))
  op a Sub (T 5) (T 5) (I 1)
  op a And (T 4) (T 4) (I layoutMask)
  op a Shr (T 3) (T 5) (I (toInteger (if usesPar a then countBitsMT else countBitsST)))
  branch a Eq (T 3) (I 0) counted
  mov a (T 5) (I immortalShifted) -- overflowed: immortal (bit 31 after the shift)
  label a counted
  op a Shl (T 5) (T 5) (I (toInteger countShift))
  op a Or (T 4) (T 4) (R (T 5))
  store a (Half32 False) (T 4) (T 1) (-8)
  jump a done
  label a dropIt
  store a Word (A 0) Sp (slot a 2)
  mov a (A 0) (R (T 1))
  call a "_keel_drop"
  load a Word (A 0) Sp (slot a 2)
  label a done
  unframe a 4
  ret a
  where
    rv32 = wordBytes a == 4
    elems = 2 * wordBytes a
    fill = local a "anew_fill"
    fill4 = local a "anew_fill4"
    fill1 = local a "anew_fill1"
    fill8 = local a "anew_fill8"
    fill8Loop = local a "anew_fill8_loop"
    filled = local a "anew_filled"
    counted = local a "anew_count"
    dropIt = local a "anew_drop"
    done = local a "anew_ret"

-- | _keel_array_clone: A 0 = array (owned), A 1 = capacity ≥ its length → A 0 = a fresh array
-- with the same elements. A unique array's elements move and its block is freed; a shared
-- one's are duplicated and its count decremented.
arrayClone :: Monad m => Asm m -> m ()
arrayClone a = do
  fn a "_keel_array_clone"
  frame a 3
  store a Word (A 0) Sp (slot a 0)
  kindOf a (T 0) (A 0)
  store a Word (T 0) Sp (slot a 1)
  mov a (A 0) (R (A 1))
  mov a (A 1) (R (T 0))
  call a "_keel_array_alloc"
  load a Word (T 0) Sp (slot a 0)
  load a Word (T 1) (T 0) 0
  store a Word (T 1) (A 0) 0
  -- Copy the elements' words.
  load a Word (T 2) Sp (slot a 1)
  elemWords a (T 5) (T 1) (T 2) (T 3)
  op a Sub (T 5) (T 5) (I 2)
  mov a (T 2) (I 0)
  label a copy
  branch a Geu (T 2) (R (T 5)) copied
  addScaled a (T 3) (T 0) (T 2) (wordShift a)
  load a Word (T 4) (T 3) elems
  addScaled a (T 3) (A 0) (T 2) (wordShift a)
  store a Word (T 4) (T 3) elems
  op a Add (T 2) (T 2) (I 1)
  jump a copy
  label a copied
  load a (Half32 True) (T 2) (T 0) (-8)
  op a Shr (T 3) (T 2) (I (toInteger countShift))
  op a Sub (T 3) (T 3) (I 1)
  branch a Ne (T 3) (I 0) shared
  op a And (T 3) (T 2) (I layoutMask) -- count 0
  store a (Half32 False) (T 3) (T 0) (-8)
  inOpenArena a (T 0) (T 3) done -- in an open arena: freed when it closes
  stat a 24 (T 3) (T 4)
  store a Word (A 0) Sp (slot a 1)
  mov a (A 0) (R (T 0))
  call a "_keel_free_block"
  load a Word (A 0) Sp (slot a 1)
  jump a done
  label a shared
  op a And (T 3) (T 2) (I layoutMask)
  mov a (T 4) (I (arrayLayout + 2))
  branch a Ne (T 3) (R (T 4)) dec
  mov a (T 3) (I 0)
  label a dup
  branch a Geu (T 3) (R (T 1)) dec
  addScaled a (T 4) (T 0) (T 3) (wordShift a)
  load a Word (T 4) (T 4) elems
  incRef a (T 4) (T 5) (A 1) (A 2)
  op a Add (T 3) (T 3) (I 1)
  jump a dup
  label a dec
  branch a Lts (T 2) (I 0) done -- immortal (static or overflowed): leave its header alone
  when (usesPar a) $ do
    lStDec <- newLabel a
    branchBit a False 30 (T 2) (T 3) lStDec
    -- MT array: drop via _keel_drop so atomic 1->0 also frees the old array and its elements.
    store a Word (A 0) Sp (slot a 1)
    mov a (A 0) (R (T 0))
    call a "_keel_drop"
    load a Word (A 0) Sp (slot a 1)
    jump a done
    label a lStDec
  op a Sub (T 2) (T 2) (I countUnit)
  store a (Half32 False) (T 2) (T 0) (-8)
  label a done
  unframe a 3
  ret a
  where
    elems = 2 * wordBytes a
    copy = local a "aclone_copy"
    copied = local a "aclone_copied"
    shared = local a "aclone_shared"
    dup = local a "aclone_dup"
    dec = local a "aclone_dec"
    done = local a "aclone_ret"

-- | _keel_array_set: A 0 = array (owned), A 1 = index, A 2 = element (owned) → A 0.
arraySet :: Monad m => Asm m -> m ()
arraySet a = do
  fn a "_keel_array_set"
  frame a 3
  load a Word (T 0) (A 0) 0
  branch a Geu (A 1) (R (T 0)) "_keel_panic_bounds"
  unique a (T 1) (A 0) put
  store a Word (A 1) Sp (slot a 0)
  store a Word (A 2) Sp (slot a 1)
  when rv32 $ store a Word (A 3) Sp (slot a 2)
  load a Word (A 1) (A 0) (wordBytes a)
  call a "_keel_array_clone"
  load a Word (A 1) Sp (slot a 0)
  load a Word (A 2) Sp (slot a 1)
  when rv32 $ load a Word (A 3) Sp (slot a 2)
  label a put
  kindOf a (T 2) (A 0)
  branch a Ne (T 2) (I 0) word
  addScaled a (T 0) (A 0) (A 1) 2
  store a (Half32 False) (A 2) (T 0) elems
  jump a done
  label a word
  op a Sub (T 4) (T 2) (I 3)
  branch a Ne (T 4) (I 0) notByte
  op a Add (T 0) (A 0) (R (A 1))
  store a Byte (A 2) (T 0) elems
  jump a done
  label a notByte
  when rv32 $ do -- 8-byte elements (kind 1) in A 2, A 3
    op a Sub (T 4) (T 2) (I 1)
    branch a Ne (T 4) (I 0) word4
    addScaled a (T 0) (A 0) (A 1) 3
    store a Word (A 2) (T 0) 8
    store a Word (A 3) (T 0) 12
    jump a done
    label a word4
  addScaled a (T 0) (A 0) (A 1) (wordShift a)
  load a Word (T 1) (T 0) elems
  store a Word (A 2) (T 0) elems
  op a Sub (T 2) (T 2) (I 2)
  branch a Ne (T 2) (I 0) done
  store a Word (A 0) Sp (slot a 0)
  mov a (A 0) (R (T 1))
  call a "_keel_drop" -- the element it replaced
  load a Word (A 0) Sp (slot a 0)
  label a done
  unframe a 3
  ret a
  where
    rv32 = wordBytes a == 4
    elems = 2 * wordBytes a
    put = local a "aset_store"
    word = local a "aset_word"
    notByte = local a "aset_not_byte"
    word4 = local a "aset_w4"
    done = local a "aset_ret"

-- | _keel_array_push: A 0 = array (owned), A 1 = element (owned; on RV32 an 8-byte one's high
-- half in A 2) → A 0. A full array doubles: in place when it is unique and the last block
-- before the bump pointer (then nothing lies after it, not even an arena's record), otherwise
-- into a copy.
arrayPush :: Monad m => Asm m -> Integer -> m ()
arrayPush a maxSmall = do
  fn a "_keel_array_push"
  frame a 2
  store a Word (A 1) Sp (slot a 0)
  when rv32 $ store a Word (A 2) Sp (slot a 1)
  load a Word (T 0) (A 0) 0
  load a Word (T 1) (A 0) (wordBytes a)
  branch a Geu (T 0) (R (T 1)) grow
  unique a (T 2) (A 0) put
  mov a (A 1) (R (T 1))
  call a "_keel_array_clone"
  jump a put
  label a grow
  op a Shl (A 1) (T 1) (I 1)
  mov a (T 3) (I 4)
  branch a Geu (A 1) (R (T 3)) capped
  mov a (A 1) (R (T 3))
  label a capped
  unique a (T 2) (A 0) inPlace
  jump a copy
  label a inPlace
  kindOf a (T 2) (A 0)
  elemWords a (T 4) (T 1) (T 2) (T 3)
  roundAllocWords a maxSmall (T 4) (T 3) (T 0)
  addScaled a (T 4) (A 0) (T 4) (wordShift a) -- the block's end
  rtAddr a RtHeapPtr (T 5)
  load a Word (T 3) (T 5) 0
  branch a Ne (T 4) (R (T 3)) copy
  elemWords a (T 4) (A 1) (T 2) (T 3)
  roundAllocWords a maxSmall (T 4) (T 3) (T 0)
  addScaled a (T 3) (A 0) (T 4) (wordShift a)
  load a Word (T 1) (T 5) 8
  branch a Gtu (T 3) (R (T 1)) (if usesPar a then copy else "_keel_panic_oom")
  store a Word (T 3) (T 5) 0
  store a Word (A 1) (A 0) (wordBytes a)
  capWords a (T 4) (T 1) -- the header's words, capped as in _keel_array_alloc
  store a Byte (T 4) (A 0) (-4)
  jump a put
  label a copy
  call a "_keel_array_clone"
  label a put
  load a Word (T 0) (A 0) 0
  load a Word (A 1) Sp (slot a 0)
  kindOf a (T 2) (A 0)
  branch a Ne (T 2) (I 0) word
  addScaled a (T 1) (A 0) (T 0) 2
  store a (Half32 False) (A 1) (T 1) elems
  jump a count
  label a word
  op a Sub (T 4) (T 2) (I 3)
  branch a Ne (T 4) (I 0) notByte
  op a Add (T 1) (A 0) (R (T 0))
  store a Byte (A 1) (T 1) elems
  jump a count
  label a notByte
  when rv32 $ do -- 8-byte elements (kind 1), the high half in slot 1
    op a Sub (T 4) (T 2) (I 1)
    branch a Ne (T 4) (I 0) word4
    addScaled a (T 1) (A 0) (T 0) 3
    store a Word (A 1) (T 1) 8
    load a Word (T 3) Sp (slot a 1)
    store a Word (T 3) (T 1) 12
    jump a count
    label a word4
  addScaled a (T 1) (A 0) (T 0) (wordShift a)
  store a Word (A 1) (T 1) elems
  label a count
  op a Add (T 0) (T 0) (I 1)
  store a Word (T 0) (A 0) 0
  unframe a 2
  ret a
  where
    rv32 = wordBytes a == 4
    elems = 2 * wordBytes a
    grow = local a "apush_grow"
    capped = local a "apush_cap"
    inPlace = local a "apush_in_place"
    copy = local a "apush_copy"
    put = local a "apush_store"
    word = local a "apush_word"
    notByte = local a "apush_not_byte"
    word4 = local a "apush_w4"
    count = local a "apush_count"

-- | _keel_array_pop: A 0 = array (owned) → A 0 without its last element.
arrayPop :: Monad m => Asm m -> m ()
arrayPop a = do
  fn a "_keel_array_pop"
  frame a 1
  load a Word (T 0) (A 0) 0
  branch a Eq (T 0) (I 0) "_keel_panic_bounds"
  unique a (T 1) (A 0) takeLast
  load a Word (A 1) (A 0) (wordBytes a)
  call a "_keel_array_clone"
  label a takeLast
  load a Word (T 0) (A 0) 0
  op a Sub (T 0) (T 0) (I 1)
  store a Word (T 0) (A 0) 0
  kindOf a (T 2) (A 0)
  mov a (T 3) (I 2)
  branch a Ne (T 2) (R (T 3)) done
  addScaled a (T 1) (A 0) (T 0) (wordShift a)
  store a Word (A 0) Sp (slot a 0)
  load a Word (A 0) (T 1) (2 * wordBytes a)
  call a "_keel_drop"
  load a Word (A 0) Sp (slot a 0)
  label a done
  unframe a 1
  ret a
  where
    takeLast = local a "apop_take"
    done = local a "apop_ret"

-- | _keel_bytes_compare: A 0, A 1 = two Array u8 (borrowed) → A 0 = -1, 0 or 1, in byte
-- order. A word at a time while both have one; at the first word that differs, the lowest set
-- bit of their xor is in the first byte that differs (the targets are little-endian).
bytesCompare :: Monad m => Asm m -> m ()
bytesCompare a = do
  fn a "_keel_bytes_compare"
  branch a Eq (A 0) (R (A 1)) same
  load a Word (T 0) (A 0) 0
  load a Word (T 1) (A 1) 0
  mov a (T 2) (R (T 0)) -- the shorter length
  branch a Ltu (T 0) (R (T 1)) shorter
  mov a (T 2) (R (T 1))
  label a shorter
  mov a (T 3) (I 0) -- the byte index
  mov a (A 2) (I (toInteger (wordBytes a)))
  label a wordLoop
  op a Sub (T 4) (T 2) (R (T 3))
  branch a Ltu (T 4) (R (A 2)) byteLoop
  op a Add (T 4) (A 0) (R (T 3))
  load a Word (T 4) (T 4) elems
  op a Add (T 5) (A 1) (R (T 3))
  load a Word (T 5) (T 5) elems
  branch a Ne (T 4) (R (T 5)) differ
  op a Add (T 3) (T 3) (I (toInteger (wordBytes a)))
  jump a wordLoop
  label a differ
  op a Xor (T 4) (T 4) (R (T 5))
  lowBit a (T 5) (T 4) (A 2)
  op a Shr (T 5) (T 5) (I 3)
  op a Add (T 3) (T 3) (R (T 5)) -- the first byte that differs
  label a byteLoop
  branch a Eq (T 3) (R (T 2)) lengths
  op a Add (T 4) (A 0) (R (T 3))
  load a Byte (T 4) (T 4) elems
  op a Add (T 5) (A 1) (R (T 3))
  load a Byte (T 5) (T 5) elems
  branch a Ne (T 4) (R (T 5)) found
  op a Add (T 3) (T 3) (I 1)
  jump a byteLoop
  label a found
  branch a Ltu (T 4) (R (T 5)) less
  mov a (A 0) (I 1)
  ret a
  label a less
  mov a (A 0) (I (-1))
  ret a
  -- One is a prefix of the other: the shorter comes first.
  label a lengths
  branch a Ltu (T 0) (R (T 1)) less
  branch a Ne (T 0) (R (T 1)) greater
  label a same
  mov a (A 0) (I 0)
  ret a
  label a greater
  mov a (A 0) (I 1)
  ret a
  where
    elems = 2 * wordBytes a
    same = local a "bcmp_same"
    shorter = local a "bcmp_shorter"
    wordLoop = local a "bcmp_words"
    differ = local a "bcmp_differ"
    byteLoop = local a "bcmp_bytes"
    found = local a "bcmp_found"
    less = local a "bcmp_less"
    lengths = local a "bcmp_lengths"
    greater = local a "bcmp_greater"

-- | The kind of the array in @b@ into @d@.
kindOf :: Monad m => Asm m -> Reg -> Reg -> m ()
kindOf a d b = do
  load a (Half32 False) d b (-8)
  op a And d d (I layoutMask)
  op a Sub d d (I arrayLayout)

-- | To @l@ when the block in @b@ has a count of exactly 1 (uses @t@).
unique :: Monad m => Asm m -> Reg -> Reg -> String -> m ()
unique a t b l = do
  load a (Half32 False) t b (-8)
  op a Shr t t (I (toInteger countShift))
  op a Sub t t (I 1)
  branch a Eq t (I 0) l

-- | Round payload words in @d@ up to the power-of-two allocation size used by '_keel_alloc'
-- when @d > maxSmall@ and within the largest recyclable bin (uses @t1@, @t2@).
roundAllocWords :: Monad m => Asm m -> Integer -> Reg -> Reg -> Reg -> m ()
roundAllocWords a maxSmall d t1 t2 = do
  lLoop <- newLabel a
  lSet <- newLabel a
  lDone <- newLabel a
  mov a t1 (I maxSmall)
  branch a Leu d (R t1) lDone
  mov a t2 (I ((maxSmall * 2) `shiftL` (numLargeBins - 1)))
  branch a Gtu d (R t2) lDone
  mov a t1 (I (maxSmall * 2))
  label a lLoop
  branch a Leu d (R t1) lSet
  op a Shl t1 t1 (I 1)
  jump a lLoop
  label a lSet
  mov a d (R t1)
  label a lDone

-- | An array's payload words for @n@ elements of kind @k@ into @d@ (≠ k, t; t ≠ n): 2 + the
-- elements, rounded up to words.
elemWords :: Monad m => Asm m -> Reg -> Reg -> Reg -> Reg -> m ()
elemWords a d n k t = do
  lOther <- newLabel a
  lBytes <- newLabel a
  lAdd <- newLabel a
  op a Sub t k (I 3)
  branch a Eq t (I 0) lBytes
  if wordBytes a == 4
    then do -- a word per element, two for kind 1, a byte for kind 3
      op a Sub t k (I 1)
      branch a Ne t (I 0) lOther
      op a Shl d n (I 1)
      jump a lAdd
      label a lOther
      unless (d == n) $ mov a d (R n)
      jump a lAdd
      label a lBytes
      op a Add d n (I 3)
      op a Shr d d (I 2)
      label a lAdd
      op a Add d d (I 2)
    else do -- 4-byte elements for kind 0, bytes for kind 3, 8-byte ones otherwise
      branch a Eq k (I 0) lOther
      op a Shl d n (I 3)
      jump a lAdd
      label a lOther
      op a Shl d n (I 2)
      jump a lAdd
      label a lBytes
      unless (d == n) $ mov a d (R n)
      label a lAdd
      op a Add d d (I 23) -- + 7 to round up, + 16 for length and capacity
      op a Shr d d (I 3)

-- | Cap the words in @r@ at 255, the header's size field (uses @t@).
capWords :: Monad m => Asm m -> Reg -> Reg -> m ()
capWords a r t = do
  lOk <- newLabel a
  mov a t (I 0xFF)
  branch a Ltu r (R t) lOk
  mov a r (R t)
  label a lOk

-- | _keel_alloc: A 0 = payload words, A 1 = header without its count (on RV32 its low half,
-- and A 2 the high one) → A 0 = payload. Clobbers T 0–3 only. Blocks of up to @maxSmall@
-- words come from their size's free list, unless an arena is open (the table is then empty);
-- the rest from the bump pointer.
alloc :: Monad m => Asm m -> Integer -> m ()
alloc a maxSmall = do
  fn a "_keel_alloc"
  mov a (T 0) (I maxSmall)
  branch a Gtu (A 0) (R (T 0)) large
  rtLoad a RtFl (T 0) -- the free lists, or an empty table while an arena is open
  loadIx a (T 1) (T 0) (A 0) 3
  branch a Eq (T 1) (I 0) bump
  branch a Eq (A 0) (I 0) link0
  load a Word (T 2) (T 1) 0 -- the next free block
  label a pop
  storeIx a (T 2) (T 0) (A 0) 3 (T 3)
  stat a 8 (T 2) (T 3)
  jump a header
  -- Blocks over maxSmall words use power-of-two size classes (128 .. 2^25 words), stored right
  -- after the small free lists in RtFl (so arenas disable them automatically via _keel_nofree).
  label a large
  mov a (T 0) (I (maxSmall + 1))
  mov a (T 1) (I (maxSmall * 2))
  mov a (T 2) (I (maxSmall + 1 + toInteger numLargeBins))
  label a largeLoop
  branch a Leu (A 0) (R (T 1)) largeFound
  op a Shl (T 1) (T 1) (I 1)
  op a Add (T 0) (T 0) (I 1)
  branch a Ltu (T 0) (R (T 2)) largeLoop
  jump a bump -- larger than the biggest bin: bump exact size
  label a largeFound
  rtLoad a RtFl (T 2)
  loadIx a (T 3) (T 2) (T 0) 3
  branch a Ne (T 3) (I 0) largeHit
  mov a (A 0) (R (T 1)) -- bump the rounded power-of-two size so freeBlock recycles it
  jump a bump
  label a largeHit
  mov a (A 0) (R (T 3)) -- save popped block in A 0, freeing T 3 for storeIx/stat
  load a Word (T 1) (A 0) 0
  storeIx a (T 1) (T 2) (T 0) 3 (T 3)
  stat a 8 (T 2) (T 3)
  mov a (T 1) (R (A 0))
  jump a header
  label a bump
  rtAddr a RtHeapPtr (T 0)
  load a Word (T 1) (T 0) 0
  addScaled a (T 2) (T 1) (A 0) (wordShift a)
  op a Add (T 2) (T 2) (I 8)
  load a Word (T 3) (T 0) 8
  branch a Gtu (T 2) (R (T 3)) (if usesPar a then refill else "_keel_panic_oom")
  store a Word (T 2) (T 0) 0
  op a Add (T 1) (T 1) (I 8)
  stat a 0 (T 2) (T 3)
  label a header
  op a Or (T 2) (A 1) (I countUnit) -- count 1
  store a Word (T 2) (T 1) (-8)
  when (wordBytes a == 4) $ store a Word (A 2) (T 1) (-4)
  mov a (A 0) (R (T 1))
  ret a
  -- A block of no words links to the next in its header's high half, in words from it.
  label a link0
  load a (Half32 True) (T 2) (T 1) (-4)
  branch a Eq (T 2) (I 0) pop
  addScaled a (T 2) (T 1) (T 2) (wordShift a)
  jump a pop
  when (usesPar a) $ do
    label a refill
    frame a 2
    store a Word (A 0) Sp (slot a 0)
    store a Word (A 1) Sp (slot a 1)
    op a Sub (A 0) (T 2) (R (T 1)) -- needed bytes
    call a "_keel_refill_slab"
    load a Word (A 0) Sp (slot a 0)
    load a Word (A 1) Sp (slot a 1)
    unframe a 2
    jump a bump
  where
    large = local a "alloc_large"
    largeLoop = local a "alloc_lloop"
    largeFound = local a "alloc_lfound"
    largeHit = local a "alloc_lhit"
    bump = local a "alloc_bump"
    pop = local a "alloc_pop"
    header = local a "alloc_header"
    link0 = local a "alloc_link0"
    refill = local a "alloc_refill"

-- | _keel_drop: A 0 = block. Decrement; at zero, drop the children and free the block. The
-- last pointer child is handled by looping, so dropping a long list uses constant stack.
-- Slots: the block, the map still to drop, its packed bit. Header (spec/memory.md): bits 0–9
-- layout, 10–30 count, 31 immortal; 32–39 words, 40–55 pointer map, 56 packed.
dropBlock :: Monad m => Asm m -> m ()
dropBlock a = do
  fn a "_keel_drop"
  -- Most drops only decrement: do that before setting up the frame.
  decrement fast
  frame a 3
  jump a zero
  label a fast
  ret a
  label a top
  decrement done
  label a zero
  inOpenArena a (A 0) (T 1) done -- in an open arena: freed when it closes
  stat a 24 (T 1) (T 2)
  store a Word (A 0) Sp (slot a 0)
  op a And (T 2) (T 0) (I layoutMask) -- the layout
  mov a (T 1) (I arrayLayout)
  branch a Geu (T 2) (R (T 1)) special
  headerMap a (T 0) (A 0)
  label a split
  splitPacked a (T 0) (T 1)
  label a loop
  branch a Eq (T 0) (I 0) free
  op a Sub (T 1) (T 0) (I 1)
  op a And (T 1) (T 1) (R (T 0)) -- the map without its lowest bit
  branch a Eq (T 1) (I 0) lastChild
  lowBit a (T 2) (T 0) (T 3)
  store a Word (T 1) Sp (slot a 1)
  load a Word (T 4) Sp (slot a 0)
  child a (A 0) (T 4) (T 2) (T 3)
  call a "_keel_drop"
  load a Word (T 0) Sp (slot a 1)
  jump a loop
  -- The last pointer child: free the block, then loop on the child instead of recursing.
  label a lastChild
  lowBit a (T 2) (T 0) (T 3)
  load a Word (T 4) Sp (slot a 0)
  child a (T 5) (T 4) (T 2) (T 3)
  store a Word (T 5) Sp (slot a 1)
  mov a (A 0) (R (T 4))
  call a "_keel_free_block"
  load a Word (A 0) Sp (slot a 1)
  jump a top
  label a free
  load a Word (A 0) Sp (slot a 0)
  call a "_keel_free_block"
  label a done
  unframe a 3
  ret a
  -- A block with a field in its header: its pointer map is in the table.
  label a special
  mov a (T 1) (I fieldLayouts)
  branch a Ltu (T 2) (R (T 1)) array
  op a Sub (T 2) (T 2) (I fieldLayouts)
  addr a (T 1) "_keel_layouts"
  addScaled a (T 3) (T 1) (T 2) 2
  load a (Half32 False) (T 0) (T 3) 0
  op a Shr (T 0) (T 0) (I 8)
  jump a split
  -- An array: drop its elements if they are pointers, last first, then free it.
  label a array
  mov a (T 1) (I (arrayLayout + 2))
  branch a Ne (T 2) (R (T 1)) free
  load a Word (T 0) (A 0) 0
  label a elems
  branch a Eq (T 0) (I 0) free
  op a Sub (T 0) (T 0) (I 1)
  store a Word (T 0) Sp (slot a 1)
  load a Word (T 4) Sp (slot a 0)
  addScaled a (T 1) (T 4) (T 0) (wordShift a)
  load a Word (A 0) (T 1) (2 * wordBytes a)
  call a "_keel_drop"
  load a Word (T 0) Sp (slot a 1)
  jump a elems
  where
    -- Decrement A 0's count; go to @out@ unless it reached zero (or the block is immortal).
    decrement out = do
      lZero <- newLabel a
      load a (Half32 True) (T 0) (A 0) (-8)
      branch a Lts (T 0) (I 0) out -- bit 31 = immortal
      when (usesPar a) $ do
        lMt <- newLabel a
        branchBit a True 30 (T 0) (T 1) lMt
        op a Shr (T 1) (T 0) (I (toInteger countShift))
        branch a Eq (T 1) (I 0) "_keel_panic_rc"
        op a Sub (T 0) (T 0) (I countUnit)
        store a (Half32 False) (T 0) (A 0) (-8)
        op a Shr (T 1) (T 0) (I (toInteger countShift))
        branch a Ne (T 1) (I 0) out
        jump a lZero
        label a lMt
        mov a (T 1) (I countMaskMT)
        op a And (T 1) (T 1) (R (T 0))
        branch a Eq (T 1) (I 0) out -- ST overflowed into bit 30: immortal
        atomicAdd32 a (T 0) (A 0) (I (negate countUnit)) (T 1) (T 2)
        mov a (T 1) (I countMaskMT)
        op a And (T 1) (T 1) (R (T 0))
        op a Shr (T 1) (T 1) (I (toInteger countShift))
        branch a Eq (T 1) (I 0) "_keel_panic_rc"
        op a Sub (T 1) (T 1) (I 1)
        branch a Ne (T 1) (I 0) out
        op a And (T 0) (T 0) (I layoutMask)
        store a (Half32 False) (T 0) (A 0) (-8)
      unless (usesPar a) $ do
        op a Shr (T 1) (T 0) (I (toInteger countShift))
        branch a Eq (T 1) (I 0) "_keel_panic_rc" -- the count was 0: a freed block
        op a Sub (T 0) (T 0) (I countUnit)
        store a (Half32 False) (T 0) (A 0) (-8)
        op a Shr (T 1) (T 0) (I (toInteger countShift))
        branch a Ne (T 1) (I 0) out
      label a lZero
    top = local a "drop_top"
    fast = local a "drop_fast"
    zero = local a "drop_zero"
    done = local a "drop_ret"
    split = local a "drop_split"
    loop = local a "drop_loop"
    lastChild = local a "drop_last"
    free = local a "drop_free"
    special = local a "drop_special"
    array = local a "drop_array"
    elems = local a "drop_elems"

-- | _keel_drop_fields: A 0 = block (data constructor or pair), A 1 = fields taken over (a mask
-- of words or packed slots). When unique (count reaches 0), drops only the pointer children not
-- in the mask and frees the block (tail-calling _keel_free_block with no frame when all pointer
-- fields are taken over, or tail-calling _keel_drop on the last remaining child). When shared
-- or immortal, decrements (unless immortal) and duplicates the fields taken over, frameless.
dropFields :: Monad m => Asm m -> m ()
dropFields a = do
  fn a "_keel_drop_fields"
  load a (Half32 True) (T 0) (A 0) (-8)
  branch a Lts (T 0) (I 0) dupMask -- immortal
  when (usesPar a) $ do
    lMt <- newLabel a
    branchBit a True 30 (T 0) (T 1) lMt
    op a Shr (T 1) (T 0) (I (toInteger countShift))
    branch a Eq (T 1) (I 0) "_keel_panic_rc"
    op a Sub (T 0) (T 0) (I countUnit)
    store a (Half32 False) (T 0) (A 0) (-8)
    op a Shr (T 1) (T 0) (I (toInteger countShift))
    branch a Ne (T 1) (I 0) dupMask -- shared
    jump a uniquePath
    label a lMt
    mov a (T 1) (I countMaskMT)
    op a And (T 1) (T 1) (R (T 0))
    branch a Eq (T 1) (I 0) dupMask -- ST overflowed: immortal
    atomicAdd32 a (T 0) (A 0) (I (negate countUnit)) (T 1) (T 2)
    mov a (T 1) (I countMaskMT)
    op a And (T 1) (T 1) (R (T 0))
    op a Shr (T 1) (T 1) (I (toInteger countShift))
    branch a Eq (T 1) (I 0) "_keel_panic_rc"
    op a Sub (T 1) (T 1) (I 1)
    branch a Ne (T 1) (I 0) dupMask -- still shared
    op a And (T 0) (T 0) (I layoutMask)
    store a (Half32 False) (T 0) (A 0) (-8)
  unless (usesPar a) $ do
    op a Shr (T 1) (T 0) (I (toInteger countShift))
    branch a Eq (T 1) (I 0) "_keel_panic_rc"
    op a Sub (T 0) (T 0) (I countUnit)
    store a (Half32 False) (T 0) (A 0) (-8)
    op a Shr (T 1) (T 0) (I (toInteger countShift))
    branch a Ne (T 1) (I 0) dupMask -- shared
  -- Unique (count reached 0).
  label a uniquePath
  inOpenArena a (A 0) (T 1) fastRet -- in an open arena: freed when it closes
  stat a 24 (T 1) (T 2)
  rawMap a (T 0) (A 0)
  op a Shr (T 5) (T 0) (I 16) -- packed bit
  op a Shl (T 0) (T 0) (I (xlen a - 16))
  op a Shr (T 0) (T 0) (I (xlen a - 16)) -- 16-bit pointer map
  op a And (T 1) (T 0) (R (A 1)) -- the fields taken over stay alive: they are the caller's now
  op a Xor (T 0) (T 0) (R (T 1))
  branch a Ne (T 0) (I 0) partial
  jump a "_keel_free_block" -- all pointer fields transferred: frameless tail-call
  -- Partial transfer: drop remaining children, tail-calling _keel_drop on the last one.
  label a partial
  frame a 3
  store a Word (A 0) Sp (slot a 0)
  store a Word (T 5) Sp (slot a 2)
  label a loop
  op a Sub (T 1) (T 0) (I 1)
  op a And (T 1) (T 1) (R (T 0)) -- the map without its lowest bit
  branch a Eq (T 1) (I 0) lastChild
  lowBit a (T 2) (T 0) (T 3)
  store a Word (T 1) Sp (slot a 1)
  load a Word (T 4) Sp (slot a 0)
  child a (A 0) (T 4) (T 2) (T 3)
  call a "_keel_drop"
  load a Word (T 0) Sp (slot a 1)
  jump a loop
  label a lastChild
  lowBit a (T 2) (T 0) (T 3)
  load a Word (T 4) Sp (slot a 0)
  child a (T 5) (T 4) (T 2) (T 3)
  store a Word (T 5) Sp (slot a 1)
  mov a (A 0) (R (T 4))
  call a "_keel_free_block"
  load a Word (A 0) Sp (slot a 1)
  unframe a 3
  jump a "_keel_drop"
  -- Shared or immortal: duplicate the fields taken over, frameless.
  label a dupMask
  branch a Eq (A 1) (I 0) fastRet
  rawMap a (T 0) (A 0)
  op a Shr (T 5) (T 0) (I 16) -- packed bit
  label a dupLoop
  lowBit a (T 2) (A 1) (T 3)
  op a Sub (T 1) (A 1) (I 1)
  op a And (A 1) (A 1) (R (T 1))
  branch a Ne (T 5) (I 0) dupPacked
  loadIx a (T 4) (A 0) (T 2) (wordShift a)
  jump a dupInc
  label a dupPacked
  addScaled a (T 3) (A 0) (T 2) 2
  load a (Half32 True) (T 4) (T 3) 0
  addScaled a (T 4) (A 0) (T 4) 3
  label a dupInc
  incRef a (T 4) (T 0) (T 1) (T 2)
  branch a Ne (A 1) (I 0) dupLoop
  label a fastRet
  ret a
  where
    uniquePath = local a "df_unique"
    partial = local a "df_partial"
    loop = local a "df_loop"
    lastChild = local a "df_last"
    dupMask = local a "df_dup_mask"
    dupLoop = local a "df_dup"
    dupPacked = local a "df_packed"
    dupInc = local a "df_inc"
    fastRet = local a "df_ret"

-- | _keel_drop_reuse: A 0 = block, A 1 = the fields taken over (a mask of words) → A 0 = the
-- block if it was unique (its other children dropped, count 0 until reused), or 0 after an
-- ordinary decrement and duplicating the fields taken over. Slots as in 'dropBlock'.
dropReuse :: Monad m => Asm m -> m ()
dropReuse a = do
  fn a "_keel_drop_reuse"
  frame a 3
  load a (Half32 True) (T 0) (A 0) (-8)
  branch a Lts (T 0) (I 0) none -- immortal
  op a Shr (T 1) (T 0) (I (toInteger countShift))
  branch a Eq (T 1) (I 0) "_keel_panic_rc"
  op a Sub (T 1) (T 1) (I 1)
  branch a Ne (T 1) (I 0) shared
  label a uniquePath
  stat a 24 (T 1) (T 2)
  store a Word (A 0) Sp (slot a 0)
  reuseMap a (T 0) (A 0)
  op a And (T 1) (T 0) (R (A 1)) -- the fields taken over stay alive: they are the caller's now
  op a Xor (T 0) (T 0) (R (T 1))
  label a loop
  branch a Eq (T 0) (I 0) dropped
  op a Sub (T 1) (T 0) (I 1)
  op a And (T 1) (T 1) (R (T 0))
  lowBit a (T 2) (T 0) (T 3)
  store a Word (T 1) Sp (slot a 1)
  load a Word (T 4) Sp (slot a 0)
  child a (A 0) (T 4) (T 2) (T 3)
  call a "_keel_drop"
  load a Word (T 0) Sp (slot a 1)
  jump a loop
  label a dropped
  load a Word (A 0) Sp (slot a 0)
  load a (Half32 False) (T 0) (A 0) (-8)
  op a And (T 0) (T 0) (I layoutMask) -- count 0 until reused
  store a (Half32 False) (T 0) (A 0) (-8)
  jump a done
  label a shared
  when (usesPar a) $ do
    lStShared <- newLabel a
    branchBit a False 30 (T 0) (T 1) lStShared
    mov a (T 1) (I countMaskMT)
    op a And (T 1) (T 1) (R (T 0))
    branch a Eq (T 1) (I 0) none -- ST overflowed: immortal
    atomicAdd32 a (T 0) (A 0) (I (negate countUnit)) (T 1) (T 2)
    mov a (T 1) (I countMaskMT)
    op a And (T 1) (T 1) (R (T 0))
    op a Shr (T 1) (T 1) (I (toInteger countShift))
    branch a Eq (T 1) (I 0) "_keel_panic_rc"
    op a Sub (T 1) (T 1) (I 1)
    branch a Ne (T 1) (I 0) none -- still shared
    -- MT block just became uniquely owned by this thread: clear bit 30 and reuse it!
    op a And (T 0) (T 0) (I layoutMask)
    store a (Half32 False) (T 0) (A 0) (-8)
    jump a uniquePath
    label a lStShared
  op a Sub (T 0) (T 0) (I countUnit)
  store a (Half32 False) (T 0) (A 0) (-8)
  -- The block keeps its references: duplicate the fields taken over.
  label a none
  branch a Eq (A 1) (I 0) zero
  reuseMap a (T 0) (A 0) -- only for its packed bit
  label a dup
  lowBit a (T 2) (A 1) (T 3)
  op a Sub (T 1) (A 1) (I 1)
  op a And (A 1) (A 1) (R (T 1))
  child a (T 4) (A 0) (T 2) (T 3)
  incRef a (T 4) (T 5) (T 0) (T 1)
  branch a Ne (A 1) (I 0) dup
  label a zero
  mov a (A 0) (I 0)
  label a done
  unframe a 3
  ret a
  where
    uniquePath = local a "reuse_unique"
    shared = local a "reuse_shared"
    none = local a "reuse_none"
    loop = local a "reuse_loop"
    dropped = local a "reuse_done"
    dup = local a "reuse_dup"
    zero = local a "reuse_zero"
    done = local a "reuse_ret"

-- | The 17-bit map (bit 16 = packed, bits 0–15 = pointer map) of the block in @b@ into @d@
-- (from the layout table when its header holds a field). Frameless; uses T 1–3.
rawMap :: Monad m => Asm m -> Reg -> Reg -> m ()
rawMap a d b = do
  lMap <- newLabel a
  headerMap a d b
  load a (Half32 False) (T 1) b (-8)
  branchBit a False fieldBit (T 1) (T 2) lMap
  op a And (T 1) (T 1) (I (fieldLayouts - 1))
  addr a (T 2) "_keel_layouts"
  addScaled a (T 3) (T 2) (T 1) 2
  load a (Half32 False) d (T 3) 0
  op a Shr d d (I 8)
  label a lMap

-- | The map of the block in @b@ into @d@ (from the layout table when its header holds a
-- field), its packed bit to slot 2. Uses T 1–3.
reuseMap :: Monad m => Asm m -> Reg -> Reg -> m ()
reuseMap a d b = rawMap a d b >> splitPacked a d (T 1)

-- | fieldLayouts = 2 ^ fieldBit: the header bit that says it holds a field.
fieldBit :: Int
fieldBit = length (takeWhile (< fieldLayouts) (iterate (* 2) 1))

-- | The pointer map and packed bit of the block in @b@ (its header's bits 40–56, the high
-- half's bits 8–24) into @d@.
headerMap :: Monad m => Asm m -> Reg -> Reg -> m ()
headerMap a d b = do
  load a (Half32 False) d b (-4)
  op a Shl d d (I (xlen a - 25))
  op a Shr d d (I (xlen a - 17))

-- | Split a 17-bit map in @r@: its packed bit to slot 2, @r@ the 16-bit map (uses @t@).
splitPacked :: Monad m => Asm m -> Reg -> Reg -> m ()
splitPacked a r t = do
  op a Shr t r (I 16)
  store a Word t Sp (slot a 2)
  op a Shl r r (I (xlen a - 16))
  op a Shr r r (I (xlen a - 16))

-- | Child @i@ (a map bit's index) of the block in @base@ into @d@ (≠ base): word i, or with the
-- packed bit in slot 2, 4-byte slot i holding (child - block) / 8. Uses @t@.
child :: Monad m => Asm m -> Reg -> Reg -> Reg -> Reg -> m ()
child a d base i t = do
  lPacked <- newLabel a
  lDone <- newLabel a
  load a Word t Sp (slot a 2)
  branch a Ne t (I 0) lPacked
  loadIx a d base i (wordShift a)
  jump a lDone
  label a lPacked
  addScaled a t base i 2
  load a (Half32 True) d t 0
  addScaled a d base d 3
  label a lDone

xlen :: Asm m -> Integer
xlen a = 8 * toInteger (wordBytes a)

wordShift :: Asm m -> Int
wordShift a = if wordBytes a == 4 then 2 else 3

-- | _keel_free_block: A 0 = block with count 0 → pushed on its size's free list. Clobbers T 0–3.
freeBlock :: Monad m => Asm m -> Integer -> m ()
freeBlock a maxSmall = do
  fn a "_keel_free_block"
  load a Byte (T 0) (A 0) (-4) -- its words (an array's: capped at 255)
  load a (Half32 False) (T 1) (A 0) (-8)
  branchBit a False fieldBit (T 1) (T 2) size -- the header holds a field: its size is in the table
  op a And (T 1) (T 1) (I (fieldLayouts - 1))
  addr a (T 2) "_keel_layouts"
  addScaled a (T 3) (T 2) (T 1) 2
  load a Byte (T 0) (T 3) 0
  label a size
  mov a (T 2) (I maxSmall)
  branch a Gtu (T 0) (R (T 2)) large
  rtAddr a RtFreelists (T 1)
  loadIx a (T 2) (T 1) (T 0) 3
  branch a Eq (T 0) (I 0) link0
  store a Word (T 2) (A 0) 0 -- the link, in the first word
  storeIx a (A 0) (T 1) (T 0) 3 (T 3)
  label a done
  ret a
  -- Large blocks (> maxSmall words): only arrays exceed maxSmall; recompute payload words
  -- from capacity and element kind, then push onto the matching power-of-two bin.
  label a large
  op a And (T 1) (T 1) (I layoutMask)
  mov a (T 2) (I arrayLayout)
  branch a Ltu (T 1) (R (T 2)) done
  mov a (T 2) (I fieldLayouts)
  branch a Geu (T 1) (R (T 2)) done
  op a Sub (T 1) (T 1) (I arrayLayout) -- T 1 = elemKind (0..3)
  load a Word (T 0) (A 0) (wordBytes a) -- T 0 = capacity
  elemWords a (T 0) (T 0) (T 1) (T 2) -- T 0 = exact payload words
  mov a (T 1) (I (maxSmall + 1))
  mov a (T 2) (I (maxSmall * 2))
  mov a (T 3) (I (maxSmall + 1 + toInteger numLargeBins))
  label a largeLoop
  branch a Leu (T 0) (R (T 2)) pushLarge
  op a Shl (T 2) (T 2) (I 1)
  op a Add (T 1) (T 1) (I 1)
  branch a Ltu (T 1) (R (T 3)) largeLoop
  ret a
  label a pushLarge
  rtAddr a RtFreelists (T 0)
  loadIx a (T 2) (T 0) (T 1) 3
  store a Word (T 2) (A 0) 0
  storeIx a (A 0) (T 0) (T 1) 3 (T 3)
  ret a
  -- A block of no words: the link in its header's high half, in words from it (0: none).
  label a link0
  branch a Eq (T 2) (I 0) link
  op a Sub (T 2) (T 2) (R (A 0))
  op a Sar (T 2) (T 2) (I (if wordBytes a == 4 then 2 else 3))
  label a link
  store a (Half32 False) (T 2) (A 0) (-4)
  store a Word (A 0) (T 1) 0
  ret a
  where
    size = local a "free_size"
    done = local a "free_ret"
    large = local a "free_large"
    largeLoop = local a "free_lloop"
    pushLarge = local a "free_lpush"
    link0 = local a "free_link0"
    link = local a "free_link"

-- | Arenas (spec/memory.md). Opening one takes a record [base before, enclosing record, bump
-- allocations so far] from the bump pointer; while any is open, _keel_drop leaves blocks at
-- or above _keel_arena_base (the outermost record) alone, and _keel_alloc takes everything
-- from the bump pointer. Closing resets the bump pointer to the record: everything allocated
-- since is freed at once, and counted as freed.
arenaOpen :: Monad m => Asm m -> m ()
arenaOpen a = do
  fn a "_keel_arena_open"
  label a top
  rtAddr a RtHeapPtr (T 0)
  load a Word (T 1) (T 0) 0 -- the record
  op a Add (T 2) (T 1) (I (if usesPar a then 32 else 24))
  load a Word (T 3) (T 0) 8
  branch a Gtu (T 2) (R (T 3)) (if usesPar a then refill else "_keel_panic_oom")
  store a Word (T 2) (T 0) 0
  when (usesPar a) $ store a Word (T 3) (T 1) 24 -- remember this slab's end
  rtLoad a RtArenaBase (T 2)
  store a Word (T 2) (T 1) 0
  rtLoad a RtArenaTop (T 4)
  store a Word (T 4) (T 1) 8
  rtStore a RtArenaTop (T 1) (T 3)
  rtAddr a RtStats (T 4)
  load a Word (T 4) (T 4) 0
  store a Word (T 4) (T 1) 16
  -- The base is the outermost record: the lowest (none is all ones).
  branch a Ltu (T 2) (R (T 1)) keep
  rtStore a RtArenaBase (T 1) (T 0)
  label a keep
  -- Everything from the bump pointer while it is open: an empty free-list table.
  addr a (T 0) "_keel_nofree"
  rtStore a RtFl (T 0) (T 1)
  mov a (A 0) (I 0)
  ret a
  when (usesPar a) $ do
    label a refill
    frame a 0
    mov a (A 0) (I 32)
    call a "_keel_refill_slab"
    unframe a 0
    jump a top
  where
    top = local a "arena_top"
    keep = local a "arena_keep"
    refill = local a "arena_refill"

arenaClose :: Monad m => Asm m -> m ()
arenaClose a = do
  fn a "_keel_arena_close"
  rtLoad a RtArenaTop (T 1) -- the record
  load a Word (T 2) (T 1) 8
  rtStore a RtArenaTop (T 2) (T 0)
  load a Word (T 2) (T 1) 0 -- the base before it
  rtStore a RtArenaBase (T 2) (T 3)
  -- Allocated inside: freed now…
  rtAddr a RtStats (T 3)
  load a Word (T 0) (T 3) 0
  load a Word (T 4) (T 1) 16
  op a Sub (T 0) (T 0) (R (T 4))
  load a Word (T 4) (T 3) 24
  op a Add (T 4) (T 4) (R (T 0))
  store a Word (T 4) (T 3) 24
  -- … and not again when the enclosing arena closes.
  load a Word (T 4) (T 1) 8
  branch a Eq (T 4) (I 0) outermost
  load a Word (T 5) (T 4) 16
  op a Add (T 5) (T 5) (R (T 0))
  store a Word (T 5) (T 4) 16
  label a outermost
  rtStore a RtHeapPtr (T 1) (T 3)
  when (usesPar a) $ do
    load a Word (T 4) (T 1) 24
    rtStore a RtHeapEnd (T 4) (T 3)
  -- The outermost arena closed (the base before it is all ones): the free lists are back.
  op a Add (T 4) (T 2) (I 1)
  branch a Ne (T 4) (I 0) done
  rtAddr a RtFreelists (T 0)
  rtStore a RtFl (T 0) (T 3)
  label a done
  mov a (A 0) (I 0)
  ret a
  where
    outermost = local a "close_outermost"
    done = local a "close_ret"

-- | Jump to @l@ if block @b@ belongs to an open arena (uses @t@). When 'usesPar', any
-- non-immortal block reaching count 0 while @arena_top /= 0@ was allocated inside the open
-- arena (arenas forbid capturing outer pointers and forbid parallel primitives).
inOpenArena :: Monad m => Asm m -> Reg -> Reg -> String -> m ()
inOpenArena a b t l
  | usesPar a = do
      rtLoad a RtArenaTop t
      branch a Ne t (I 0) l
  | otherwise = do
      rtLoad a RtArenaBase t
      branch a Geu b (R t) l

-- | Increment block @b@'s reference count, handling immortal and (when 'usesPar') MT blocks.
-- Uses @t0@, @t1@, @t2@.
incRef :: Monad m => Asm m -> Reg -> Reg -> Reg -> Reg -> m ()
incRef a b t0 t1 t2 = do
  lDone <- newLabel a
  load a (Half32 True) t0 b (-8)
  branch a Lts t0 (I 0) lDone
  when (usesPar a) $ do
    lMt <- newLabel a
    lImm <- newLabel a
    branchBit a True 30 t0 t1 lMt
    op a Add t0 t0 (I countUnit)
    store a (Half32 False) t0 b (-8)
    jump a lDone
    label a lMt
    mov a t1 (I countMaskMT)
    op a And t1 t1 (R t0)
    branch a Eq t1 (I 0) lImm
    atomicAdd32 a t0 b (I countUnit) t1 t2
    jump a lDone
    label a lImm
    atomicOr32 a b 0x80000000 t1 t2
  unless (usesPar a) $ do
    op a Add t0 t0 (I countUnit)
    store a (Half32 False) t0 b (-8)
  label a lDone

-- | _keel_dup_mt: T 3 = block with bit 30 set (MT or ST overflow). Clobbers T 0–2 only.
-- Called from inline dup on the cold MT path.
dupMt :: Monad m => Asm m -> m ()
dupMt a = do
  fn a "_keel_dup_mt"
  load a (Half32 False) (T 0) (T 3) (-8)
  mov a (T 1) (I countMaskMT)
  op a And (T 1) (T 1) (R (T 0))
  branch a Eq (T 1) (I 0) imm
  atomicAdd32 a (T 0) (T 3) (I countUnit) (T 1) (T 2)
  ret a
  label a imm
  atomicOr32 a (T 3) 0x80000000 (T 1) (T 2)
  ret a
  where
    imm = local a "dupmt_imm"

-- | _keel_mark_mt: A 0 = block. Marks this block and every reachable non-immortal/non-MT
-- heap child with bit 30 (MT), looping on the last child so deep lists use constant stack.
markMt :: Monad m => Asm m -> m ()
markMt a = do
  fn a "_keel_mark_mt"
  load a (Half32 True) (T 0) (A 0) (-8)
  branch a Lts (T 0) (I 0) fast -- immortal
  branchBit a True 30 (T 0) (T 1) fast -- already MT
  frame a 3
  jump a mark
  label a fast
  ret a
  label a top
  load a (Half32 True) (T 0) (A 0) (-8)
  branch a Lts (T 0) (I 0) done
  branchBit a True 30 (T 0) (T 1) done
  label a mark
  mov a (T 1) (I 0x40000000)
  op a Or (T 1) (T 1) (R (T 0))
  store a (Half32 False) (T 1) (A 0) (-8)
  store a Word (A 0) Sp (slot a 0)
  op a And (T 2) (T 0) (I layoutMask) -- the layout
  mov a (T 1) (I arrayLayout)
  branch a Geu (T 2) (R (T 1)) special
  headerMap a (T 0) (A 0)
  label a split
  splitPacked a (T 0) (T 1)
  label a loop
  branch a Eq (T 0) (I 0) done
  op a Sub (T 1) (T 0) (I 1)
  op a And (T 1) (T 1) (R (T 0))
  branch a Eq (T 1) (I 0) lastChild
  lowBit a (T 2) (T 0) (T 3)
  store a Word (T 1) Sp (slot a 1)
  load a Word (T 4) Sp (slot a 0)
  child a (A 0) (T 4) (T 2) (T 3)
  call a "_keel_mark_mt"
  load a Word (T 0) Sp (slot a 1)
  jump a loop
  label a lastChild
  lowBit a (T 2) (T 0) (T 3)
  load a Word (T 4) Sp (slot a 0)
  child a (A 0) (T 4) (T 2) (T 3)
  jump a top
  label a special
  mov a (T 1) (I fieldLayouts)
  branch a Ltu (T 2) (R (T 1)) array
  op a Sub (T 2) (T 2) (I fieldLayouts)
  addr a (T 1) "_keel_layouts"
  addScaled a (T 3) (T 1) (T 2) 2
  load a (Half32 False) (T 0) (T 3) 0
  op a Shr (T 0) (T 0) (I 8)
  jump a split
  label a array
  mov a (T 1) (I (arrayLayout + 2))
  branch a Ne (T 2) (R (T 1)) done
  load a Word (T 0) (A 0) 0
  label a elems
  branch a Eq (T 0) (I 0) done
  op a Sub (T 0) (T 0) (I 1)
  store a Word (T 0) Sp (slot a 1)
  load a Word (T 4) Sp (slot a 0)
  addScaled a (T 1) (T 4) (T 0) (wordShift a)
  load a Word (A 0) (T 1) (2 * wordBytes a)
  call a "_keel_mark_mt"
  load a Word (T 0) Sp (slot a 1)
  jump a elems
  label a done
  unframe a 3
  ret a
  where
    fast = local a "markmt_fast"
    top = local a "markmt_top"
    mark = local a "markmt_mark"
    split = local a "markmt_split"
    loop = local a "markmt_loop"
    lastChild = local a "markmt_last"
    special = local a "markmt_special"
    array = local a "markmt_array"
    elems = local a "markmt_elems"
    done = local a "markmt_ret"

-- | _keel_refill_slab: A 0 = minimum bytes needed. Atomically carves a fresh slab (at least
-- 1 MiB) from _keel_global_heap_ptr and installs it in the current thread's ctx. Clobbers
-- T 0–3 and A 0 only.
refillSlab :: Monad m => Asm m -> m ()
refillSlab a = do
  fn a "_keel_refill_slab"
  mov a (T 0) (I (1024 * 1024))
  branch a Geu (A 0) (R (T 0)) sized
  mov a (A 0) (R (T 0))
  label a sized
  op a Add (A 0) (A 0) (I 15)
  mov a (T 0) (I (-16))
  op a And (A 0) (A 0) (R (T 0))
  addr a (T 0) "_keel_global_heap_ptr"
  atomicAdd64 a (T 1) (T 0) (A 0) (T 2) (T 3)
  op a Add (T 2) (T 1) (R (A 0))
  loadSym a (T 3) "_keel_global_heap_end"
  branch a Gtu (T 2) (R (T 3)) "_keel_panic_oom"
  rtStore a RtHeapPtr (T 1) (T 3)
  rtStore a RtHeapEnd (T 2) (T 3)
  ret a
  where
    sized = local a "refill_sized"
