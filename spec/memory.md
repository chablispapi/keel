# Keel memory model (M2)

Keel has no garbage collector. Heap memory is managed by **reference counting inserted at
compile time**, in the style of Perceus (Koka) and Lean 4, with **in-place reuse**: when a
function takes apart a value nothing else references and builds a new one of the same size,
the old block is updated in place. Implementation: `ref/src/Keel/Lower.hs` (`refcount`) and
the runtime in `ref/src/Keel/AArch64.hs` (`emitRuntime`).

## Why reference counting is enough

Keel's heap is **acyclic by construction**. Values are immutable, evaluation is strict, `&mut`
is pure state passing (`spec/core.md` §3), and recursion goes through top-level definitions,
whose blocks are static. A block can only point to blocks that existed before it, so counting
references frees everything; there are no cycles for a collector to find. Linear types
(`spec/core.md` §1) guarantee that resources are released exactly once; reference counting
handles ordinary shared data.

## Heap blocks

Every value is one 64-bit word. Integers, `Bool` and `Unit` are stored directly. Data values,
pairs, closures and codata values are pointers to heap blocks. `Box` is the identity.

```
        ┌──────────────────────────────────────────┐
  p-8   │ header: layout (bits 0–11)                │   which constructor, words, pointer map
        │         count (12–29)                     │   moves by 4096; 0: freed
        │         MT (30)                           │   1: shared across threads (atomic RC)
        │         immortal (31)                     │   static blocks, and overflowed counts
        │         the field, or words (32–39)       │   layouts from 2048: a narrow field
        │         and pointer map (40–55)           │   below: bit i = payload word i
        ├──────────────────────────────────────────┤
  p     │ fields | code pointer                     │
  p+8   │ … | captured values                       │
        └──────────────────────────────────────────┘
```

| Block | Payload |
|---|---|
| data value | its fields, one word each, but the first narrow one: that one is in the header |
| pair | `[first, second]` |
| closure | `[code, captured₁, …]` |
| codata value | `[code₁, …, codeₙ, captured₁, …]` (one function per observation) |
| array | `[length, capacity, element₀, …]` |

**Layouts.** Lowering numbers every shape of block in the program: each constructor at each
field layout (`Some` at `i64` and at `i32` are two), and each size and pointer map of the other
blocks. A `case` compares layout ids. The runtime needs a block's words and pointer map to free
it: for most layouts the header's high half holds them; a data block whose layout puts its
first **narrow field** (an integer of at most 32 bits, or a `Bool`) in the high half instead
gets a layout id from 2048 up, and the runtime looks those up in a table. So `Leaf(i32)` is 8
bytes, the header alone, and `Node(i32, Box T, Box T)` 24. A program may have 2,044 plain
layouts and 2,048 header-field layouts.

**Packed layouts.** A constructor with two or more pointer fields keeps its word
fields first and then each pointer in a 4-byte slot holding `(child − block) / 8`, signed: so
`Node(i32, Box T, Box T)` is 16 bytes, `Node(Box T, Box T)` too. Bit 16 of the pointer map
(header bit 56, or table bit 24) marks the layout, and its map's bits are then 4-byte slots.
A slot reaches ±16 GB, which covers every heap block and the static blocks: on macOS the heap
is a 15 GB zero-fill section next to them, on x86-64 Linux a 14 GB mapping at 1 GB (the
`-no-pie` binary sits at 4 MB), and RISC-V's heap is 64 MB in the image.

An **array** has layout 2044 when its elements are narrow (an integer of 16 or 32 bits, or a
`Bool`: 4 bytes each, so `Array i32` holds two per word), 2045 for other words, 2046 when they
are pointers, and 2047 for bytes (`Array u8` and `Array i8`: eight per word, as strings and the
file and socket buffers use). Its words field is 2 + its capacity's elements in words, capped at 255
(for blocks over 64 words, `freeBlock` recomputes the exact size from capacity and kind and recycles
them through power-of-two size classes).

The **count** has 18 bits (bits 12–29; 19 bits in single-threaded builds). Bit 30 is the **MT**
(multi-threaded) flag, and bit 31 is **immortal**. A single-threaded count that overflows 2¹⁸ − 1
(262,143 references, or 524,287 when single-threaded) carries into bit 30 with count 0, which the
MT slow path immediately promotes to immortal; an MT count that overflows carries directly into
bit 31 (immortal). A free block keeps its free-list link in its first word, or, with no words, in
the header's high half (in words from itself).

Top-level definitions are static blocks in the data section with an immortal header: counting
skips them. So is each constructor without fields (`Nil`, `None`, `Leaf`): one static block
per layout, shared by every use. So are constructors, pairs, and constant-folded arrays whose
fields or elements are all constants (integers, fieldless constructors, other such blocks): a
string literal is a chain of static cells, and a constant `bytes.fromList "…"` or
`array.fromList …` is a static immortal array block (elements packed into words just as at run
time), built when assembling, with equal blocks shared. Reuse and in-place array updates never
take an immortal block (its count is never 1), so code that rebuilds or updates a static block
copies it without touching its header. A packed slot is the difference of two labels, so a
static packed block's children are static blocks of the same kind, fieldless ones included.

A data type whose constructors **all** have no fields (an enum: `Ordering`, `data Color = Red |
Green | Blue`) isn't on the heap at all. Its values are the constructor's number as a `u32`:
`Lower.enumTy` rewrites the type before lowering, so it is never dup'd or dropped, takes a
narrow slot in blocks and arrays (in the header when it is a constructor's first narrow field),
and a `case` on it is a chain of `==` tests. Only the result printers still see the source type.
A type with some fieldless constructors and some with fields (`List`, `Option`) keeps the static
blocks above.

## Ownership

Every pointer variable **owns** one reference. The calling convention is all-owned:

- a function receives its argument **owned**, and also **owns its closure block**: on entry it
  copies out the captured values, duplicates the captured pointers, and drops the block;
- a function returns an **owned** result;
- storing a value in a block, passing it, or returning it **consumes** that reference;
- reading a field (`case`, `let (x, y)`) **borrows** the block; the field is then duplicated
  so the variable owns it.

Two exceptions, both inferred by the compiler (`Lower.borrowSigs`, after Lean):

- a function that is only ever called directly (never as a closure) **borrows** a pointer
  parameter it only reads: the caller keeps the value alive across the call, and nothing is
  counted. A parameter stays owned if the function consumes it, could reuse its block, or
  receives an owned value for it in a tail call (which would otherwise stop being a jump);
- a field read from a borrowed value is borrowed too, not duplicated.

`let y = x` makes `y` another name for the same reference.

Owning the closure keeps calls in tail position: nothing is left to drop after the call, so
`loop (i - 1) (acc + i)` still compiles to a jump (constant stack).

## Inserting dup and drop

A backward liveness pass over the lowered code (`refcount`) places the operations. For each
statement and each pointer variable `v` in scope:

| Situation | Inserted |
|---|---|
| `v` consumed `c` times here and used again later | `c` dups before |
| `v` consumed `c` times here and dead afterwards | `c - 1` dups before |
| `v` only read here (field access) and dead afterwards | drop after |
| `v` unused here and dead afterwards | drop before |
| a branch of `if`/`case` | variables not needed after the join are dropped inside each branch |

Every variable is therefore dropped right after its last use, not at the end of its scope.

## In-place reuse

When a `case` scrutinee dies inside a branch, and that branch later allocates a block of the
same size in straight-line code, the drop becomes a **reuse token**:

```
case xs of Cons(x, rest) -> Cons(f x, map f rest)

  x, rest  = fields of xs (owned)
  tok      = drop_reuse(xs)       if xs is unique: its block, else 0 (and xs is decremented)
  …                               the calls
  new cell = alloc_at(tok, Cons)  in place when tok ≠ 0, otherwise a fresh allocation
```

When, as here, the call's result goes straight into the new cell and the cell is returned, the
call becomes a jump (`Lower.holes`; tail recursion modulo cons): the cell is allocated first with
that word open, and a second copy of the function, `map/into`, fills it. So `x :: f rest` takes
constant stack. Not for blocks with two or more pointers (trees), whose words are packed.

With a unique list, `map` rewrites every cell in place: `examples/reuse.kl` maps a 1,000-element
list 1,000 times with about 1,000 fresh allocations and 1,001,000 in-place updates. With a shared
list the same code allocates, so the shared copy is never changed. This is how pure code gets
mutation's performance without any `&mut`.

On AArch64, when a `case` proves that all pointer fields are transferred, a unique parent's
drop-to-token operation is emitted inline. The runtime count check includes the immortal bit;
shared or immortal parents, invalid counts and partial transfers still go through the generic
helper. This preserves the header's narrow field, arena behavior and allocator statistics.
See [the paired measurements](perf.md#full-field-constructor-reuse-aarch64-2026-10-22).

**Arrays** work the same way, without a token: `arraySet`, `arrayPush` and `arrayPop` take the
array owned and update it in place when its count is 1; otherwise they copy it first (duplicating
the elements) and decrement the original. `arrayGet` and `arrayLength` borrow the array, like a
field read, so `let x = arrayGet xs i in arraySet xs i (x + 1)` leaves `xs` unique and updates in
place. A full array doubles its capacity on push: in place when it is unique and the last block
before the bump pointer (AArch64), otherwise into a new block; when it was unique, the elements
move there and the old one is freed without touching them. `test/std/array.kl` does 200,000 pushes
and 100,000 updates with 36 allocations.

## Runtime

- **Allocation:** blocks up to 64 payload words come from exact **size-segregated free lists**,
  blocks from 65 to 2²⁵ payload words come from **19 power-of-two size-class free lists**
  (128 .. 2²⁵ words, stored right after the small lists so arenas bypass them automatically),
  and misses come from the bump region. Running out is a panic.
- **Drop:** decrements the count; at zero it drops the children named by the pointer map (an
  array's elements, if they are pointers) and frees the block. The last pointer child is handled by looping instead of recursing, so freeing
  a long list uses constant stack.
- **Checks:** duplicating or dropping a freed block (count 0) is a panic ("reference count
  error"), so a double free cannot go unnoticed.
- **Statistics:** with `KEEL_STATS=1`, a program reports on stderr
  `allocs recycled inplace freed live`. The native test suite runs every program this way and
  requires `live=0` at exit: **no program leaks**.

## Arenas

`arena (\u. e)` evaluates `e` and frees everything it allocated at once (the arena rows of
Goose's benchmarks, and the "compile-time-sized arenas" of M2, without the compile-time size).
Opening one records the bump pointer; while any is open, allocation skips the free lists (so
everything allocated inside lies above that mark) and `drop` leaves blocks above the outermost
open arena's mark alone: no child walk, no free list. Closing resets the bump pointer to the
mark. Arenas nest; an inner one's memory is reused by the outer one after it closes.

Nothing allocated inside may survive, which keelc checks when lowering: the result and every
captured local are not pointers, and `e` performs only built-in effects (a user handler's clause
could hand a pointer in or out). Counting still happens inside (in-place updates need it), and
the statistics count an arena's blocks as freed when it closes, so `live=0` still holds.

## Multithreading and thread-safe reference counting

Programs that do not use `par`, `parMap`, or `Thread` (`Lower.usesParallel == False`) emit
purely single-threaded code with global allocator state and zero atomic instructions or thread
runtime overhead.

When a program uses parallelism or OS threads on hosted targets (macOS AArch64, x86-64 Linux),
the compiler enables Lean 4–style thread-local allocation with lazy atomic reference counting
(`ref/src/Keel/Runtime.hs`, `ref/src/Keel/ParRuntime.hs`):

- **Per-thread context (`KeelCtx`):** Each thread owns a `KeelCtx` holding its bump slab
  pointers (`hp`, `hp_end`), its 64 size-segregated free lists, its arena nesting state, and
  its `KEEL_STATS` counters. A reserved callee-saved register (`x28` on AArch64, `r15` on
  x86-64) holds the current thread's `KeelCtx*` across all Keel code.
- **Lock-free bump slabs:** Threads carve 1 MiB slabs from the shared contiguous heap
  reservation with a single atomic `fetch_add` on the global heap cursor (`_keel_hp_global`).
  Because every thread's allocations come from the same contiguous 14–15 GB region, 32-bit
  packed relative pointers remain valid across threads without change.
- **Lazy MT promotion (`bit 30`):** Blocks are allocated thread-local (`MT = 0`) and use
  ordinary non-atomic increments and decrements. Whenever a heap value crosses a thread boundary
  (captured by a `par`/`parMap` closure or `threadSpawn`, returned from a worker, or sent over a
  channel), the runtime calls `_keel_mark_mt`, which iteratively sets bit 30 on the block and
  its reachable non-MT children (stopping at immortal or already-MT blocks).
- **Atomic RC and reuse:** Inline `dup` and runtime `drop`/`dropReuse`/`dropFields` test
  `w & 0xC0000000` (immortal or MT): single-threaded blocks take the fast non-atomic path; MT
  blocks use atomic `fetch_add` / `fetch_sub` (`ldaddal` on AArch64, `lock xadd` on x86-64).
  Because `unique` checks `(w >> 10) == 1`, an MT block (whose bit 30 is set) never aliases an
  in-place reuse check; when an MT block's count atomically drops from 1 to 0 inside `dropReuse`,
  the thread is its sole remaining owner, so bit 30 is cleared and the block is reused in place.
- **Stats and opaque handles:** Worker and spawned threads merge their `KeelCtx` counters
  atomically into the global stats before exiting, so `KEEL_STATS=1` still proves `live=0`
  across all threads. `Task`, `Sender`, and `Receiver` are linear non-RC runtime pointers
  (`Lower.isPtr == False`) freed deterministically by `_keel_join` and `_keel_chan_recv` on
  close.

## Measured

| Program | Fresh | Recycled | In place | Live at exit |
|---|---|---|---|---|
| `examples/reuse.kl` (1M cell rebuilds) | 1,004 | 1,003,999 | 1,001,000 | 0 |
| 10M pairs in a 64 MB heap (would need 320 MB) | 2 | 19,999,999 | 0 | 0 |

The recycled blocks in `reuse.kl` are curried partial applications (`map f` builds a closure per
call); known-arity calls (M4) remove them.

## Limits and next steps

- **Done since:** reuse across branches (a token goes into an if's or a case's branches when
  each of them allocates a block its size), fusing a field's dup with the parent's drop for reuse
  (insertion sort 0.63×, `map` 0.76×), and transferring field ownership on plain drops without
  reuse (`_keel_drop_fields`, covering `case` and `LetPair` / `&mut` returns, frameless when all
  pointer fields are transferred). **Not yet:** specialized per-layout drop functions.
  These are standard Perceus refinements that remove counting work; none changes the model.
- A block may have at most 16 payload words before its last pointer (the pointer map is
  16 bits); larger blocks are rejected at compile time. Arrays have no such limit.
- Only a block's first narrow field moves into the header; the others take a word each
  (packing two `i32` fields into one word is the next step). Counts have 18 bits in MT builds
  (19 bits in single-threaded builds): a block with more than 262,143 (or 524,287) live
  references becomes immortal and leaks.
- Blocks over 2²⁵ payload words (256 MiB on 64-bit targets) are not recycled. Blocks from 65 to
  2²⁵ words are recycled via 19 power-of-two size classes (`test/memory/large-recycle.kl`).
- **Real-time code** (`notes.md` §13): a drop can free a whole structure, which takes time
  proportional to its size. Code with timing bounds should use linear values and arenas, where
  the cost is known; reference counting already has the `Alloc` effect for that reason.
