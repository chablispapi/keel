-- | Direct 64-bit ARM64 Mach-O relocatable object (@MH_OBJECT@) assembler and writer for
-- "Keel.AArch64" output (Phase 2 of the compiler speed plan).
--
-- Eliminates spawning @clang -c@ on hundreds of thousands of lines of text assembly while
-- letting the system linker (@cc -Wl,-x -Wl,-dead_strip@) perform linking and ad-hoc signing.
module Keel.MachO (assembleMachO, assembleMachOItems) where

import Data.Bits (shiftL, (.&.), (.|.))
import Data.ByteString qualified as B
import Data.ByteString.Builder qualified as BB
import Data.ByteString.Lazy qualified as BL
import Data.Char (isDigit, isHexDigit, isOctDigit, isSpace, ord)
import Data.Int (Int32, Int64)
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Word (Word32, Word64, Word8)
import Keel.AArch64.Encode (AInst (..), AsmItem (..), Encoded (..), RelocKind (..), encodeAInst, encodeInst)
import Keel.AArch64.Encode qualified as E
import Keel.Par (parMapChunks)
import Numeric (readHex, readOct)

data Sec = SecText | SecData | SecBss
  deriving (Eq, Ord, Show)

data TextItem
  = TInst !AInst
  | TRaw !String

data DataItem
  = DBytes !B.ByteString
  | DWord64 !Word64
  | DWord32 !Word32
  | DZero !Int
  | DQuadSym !String !Int64
  | DLongDiffDiv8 !String !String

data ParseSt = ParseSt
  { psSec :: !Sec
  , psTextOff :: !Int
  , psDataOff :: !Int
  , psBssOff :: !Int
  , psText :: ![(Int, TextItem)] -- reversed
  , psData :: ![(Int, DataItem)] -- reversed
  , psSyms :: !(M.Map String (Sec, Int))
  , psGlobl :: !(S.Set String)
  }

-- | Assemble canonical AArch64 Mach-O assembly lines into a 64-bit ARM64 Mach-O @.o@ file.
assembleMachO :: [String] -> Either String B.ByteString
assembleMachO = assembleMachOItems . map ARaw

-- | Assemble typed 'AsmItem's directly into a 64-bit ARM64 Mach-O @.o@ file without
-- formatting or parsing hot instructions and data blocks.
assembleMachOItems :: [AsmItem] -> Either String B.ByteString
assembleMachOItems items = do
  st <- foldM' stepItem initSt items
  let textItems = reverse (psText st)
      dataItems = reverse (psData st)
      syms = psSyms st
      globl = psGlobl st
      textLen = psTextOff st
      dataLen = psDataOff st
      bssLen = psBssOff st
      resolveText s = case M.lookup s syms of
        Just (SecText, off) -> Just off
        _ -> Nothing

  -- Pass 2a: encode all __text instructions in parallel.
  let encOne (pc, ti) =
        let res = case ti of
              TInst i -> encodeAInst resolveText pc i
              TRaw txt -> encodeInst resolveText pc txt
         in case res of
              Left e -> Left e
              Right (Encoded w mRel) -> Right (w, fmap (\(k, s) -> (pc, k, s)) mRel)
      forceEnc (Left e) = length e `seq` ()
      forceEnc (Right (w, mRel)) = w `seq` case mRel of Nothing -> (); Just (o, _, s) -> o `seq` length s `seq` ()
  encoded <- sequence (parMapChunks forceEnc encOne textItems)
  let textWords = map fst encoded
      textRelocs0 = [r | (_, Just r) <- encoded]

  -- Pass 2b: encode __data items and collect __data relocations.
  (dataBuilder, dataRelocs0) <- encodeData syms dataItems

  -- Collect every symbol referenced by any relocation, plus defined globals.
  let refSyms = S.fromList ([s | (_, _, s) <- textRelocs0] ++ [s | (_, s) <- dataRelocs0])
      localDefs = [s | s <- S.toList refSyms, M.member s syms, S.notMember s globl]
      extDefs = [s | s <- S.toList globl, M.member s syms]
      undefs = [s | s <- S.toList refSyms, not (M.member s syms)]
      allSyms = localDefs ++ extDefs ++ undefs
      symIndex = M.fromList (zip allSyms [0 :: Word32 ..])
      idxOf s = M.findWithDefault (error ("missing symbol index: " ++ s)) s symIndex

  -- Mach-O section virtual addresses (contiguous, 8-byte aligned).
  let textVm = 0 :: Word64
      dataVm = align8W (fromIntegral textLen)
      bssVm = align8W (dataVm + fromIntegral dataLen)
      secVm SecText = textVm
      secVm SecData = dataVm
      secVm SecBss = bssVm
      secNum SecText = 1 :: Word8
      secNum SecData = 2
      secNum SecBss = 3

  -- Build string table (starts with "\0", local 'L...' names prefixed with 'l' like clang's ltmp).
  let mangleLocal s = case s of
        'L' : _ -> 'l' : s
        _ -> s
      symStr s
        | S.member s globl || not (M.member s syms) = s
        | otherwise = mangleLocal s
      (strOffsets, strTabBuilder, strTabRawLen) = buildStrTab (map symStr allSyms)
      strPad = (4 - (strTabRawLen `mod` 4)) `mod` 4
      strTabSize = strTabRawLen + strPad

  -- Build nlist_64 entries.
  let mkNlist (s, strOff) =
        let (nType, nSect, nVal) = case M.lookup s syms of
              Just (sec, off) ->
                let ty = if S.member s globl then 0x0f :: Word8 else 0x0e
                 in (ty, secNum sec, secVm sec + fromIntegral off)
              Nothing -> (0x01 :: Word8, 0 :: Word8, 0 :: Word64)
         in BB.word32LE (fromIntegral strOff)
              <> BB.word8 nType
              <> BB.word8 nSect
              <> BB.word16LE 0
              <> BB.word64LE nVal
      symTabBuilder = mconcat (zipWith (curry mkNlist) allSyms strOffsets)

  -- Mach-O relocation entries (8 bytes each).
  let mkTextRel (off, kind, s) =
        let (pcrel, rlen, rtype) = case kind of
              RelBranch26 -> (1 :: Word32, 2 :: Word32, 2 :: Word32)
              RelPage21 -> (1, 2, 3)
              RelPageOff12 -> (0, 2, 4)
            info = (idxOf s .&. 0x00ffffff) .|. shiftL pcrel 24 .|. shiftL rlen 25 .|. shiftL 1 27 .|. shiftL rtype 28
         in BB.int32LE (fromIntegral off) <> BB.word32LE info
      mkDataRel (off, s) =
        let info = (idxOf s .&. 0x00ffffff) .|. shiftL 3 25 .|. shiftL 1 27
         in BB.int32LE (fromIntegral off) <> BB.word32LE info
      -- Mach-O relocations are conventionally emitted in reverse address order (not required by ld64, but matches clang).
      textRelBuilder = mconcat (map mkTextRel (reverse textRelocs0))
      dataRelBuilder = mconcat (map mkDataRel (reverse dataRelocs0))

  -- File layout calculation.
  let headerSize = 32 :: Int
      segCmdSize = 72 + 3 * 80 -- 312
      buildVerSize = 24
      symtabCmdSize = 24
      dysymtabCmdSize = 80
      sizeofCmds = segCmdSize + buildVerSize + symtabCmdSize + dysymtabCmdSize -- 440
      textFileOff = headerSize + sizeofCmds -- 472 (8-byte aligned!)
      textPad = align8 textLen - textLen
      dataFileOff = textFileOff + textLen + textPad
      dataPad = align4 dataLen - dataLen
      textRelOff = dataFileOff + dataLen + dataPad
      nTextRel = length textRelocs0
      dataRelOff = textRelOff + 8 * nTextRel
      nDataRel = length dataRelocs0
      symOff = dataRelOff + 8 * nDataRel
      nSyms = length allSyms
      strOff = symOff + 16 * nSyms
      segFileSize = (dataFileOff - textFileOff) + dataLen
      segVmSize = bssVm + fromIntegral bssLen

  -- Emit header + load commands + sections + relocs + symtab + strtab.
  let machHeader =
        BB.word32LE 0xfeedfacf -- MH_MAGIC_64
          <> BB.word32LE 0x0100000c -- CPU_TYPE_ARM64
          <> BB.word32LE 0 -- CPU_SUBTYPE_ARM64_ALL
          <> BB.word32LE 1 -- MH_OBJECT
          <> BB.word32LE 4 -- ncmds
          <> BB.word32LE (fromIntegral sizeofCmds)
          <> BB.word32LE 0 -- flags
          <> BB.word32LE 0 -- reserved

      segCmd =
        BB.word32LE 0x19 -- LC_SEGMENT_64
          <> BB.word32LE (fromIntegral segCmdSize)
          <> fixedStr16 "" -- unnamed segment for MH_OBJECT
          <> BB.word64LE 0 -- vmaddr
          <> BB.word64LE segVmSize -- vmsize
          <> BB.word64LE (fromIntegral textFileOff) -- fileoff
          <> BB.word64LE (fromIntegral segFileSize) -- filesize
          <> BB.word32LE 7 -- maxprot (rwx)
          <> BB.word32LE 7 -- initprot (rwx)
          <> BB.word32LE 3 -- nsects
          <> BB.word32LE 0 -- flags
          -- Section 1: __TEXT,__text
          <> section64 "__text" "__TEXT" textVm (fromIntegral textLen) (fromIntegral textFileOff) 2 (if nTextRel == 0 then 0 else fromIntegral textRelOff) (fromIntegral nTextRel) 0x80000400
          -- Section 2: __DATA,__data
          <> section64 "__data" "__DATA" dataVm (fromIntegral dataLen) (fromIntegral dataFileOff) 3 (if nDataRel == 0 then 0 else fromIntegral dataRelOff) (fromIntegral nDataRel) 0x00000000
          -- Section 3: __DATA,__bss
          <> section64 "__bss" "__DATA" bssVm (fromIntegral bssLen) 0 3 0 0 0x00000001

      buildVerCmd =
        BB.word32LE 0x32 -- LC_BUILD_VERSION
          <> BB.word32LE 24
          <> BB.word32LE 1 -- PLATFORM_MACOS
          <> BB.word32LE 0x000e0000 -- minos 14.0.0
          <> BB.word32LE 0x000e0000 -- sdk 14.0.0
          <> BB.word32LE 0 -- ntools

      symtabCmd =
        BB.word32LE 0x02 -- LC_SYMTAB
          <> BB.word32LE 24
          <> BB.word32LE (fromIntegral symOff)
          <> BB.word32LE (fromIntegral nSyms)
          <> BB.word32LE (fromIntegral strOff)
          <> BB.word32LE (fromIntegral strTabSize)

      nLocal = length localDefs
      nExtDef = length extDefs
      nUndef = length undefs
      dysymtabCmd =
        BB.word32LE 0x0b -- LC_DYSYMTAB
          <> BB.word32LE 80
          <> BB.word32LE 0 -- ilocalsym
          <> BB.word32LE (fromIntegral nLocal)
          <> BB.word32LE (fromIntegral nLocal) -- iextdefsym
          <> BB.word32LE (fromIntegral nExtDef)
          <> BB.word32LE (fromIntegral (nLocal + nExtDef)) -- iundefsym
          <> BB.word32LE (fromIntegral nUndef)
          <> mconcat (replicate 12 (BB.word32LE 0))

      textBytes = mconcat (map BB.word32LE textWords)
      outBuilder =
        machHeader
          <> segCmd
          <> buildVerCmd
          <> symtabCmd
          <> dysymtabCmd
          <> textBytes
          <> zeroBytes textPad
          <> dataBuilder
          <> zeroBytes dataPad
          <> textRelBuilder
          <> dataRelBuilder
          <> symTabBuilder
          <> strTabBuilder
          <> zeroBytes strPad

  Right (BL.toStrict (BB.toLazyByteString outBuilder))

initSt :: ParseSt
initSt = ParseSt SecText 0 0 0 [] [] M.empty S.empty

-- Pass 1: step typed items / parse raw lines and compute section offsets ----------------------

stepItem :: ParseSt -> AsmItem -> Either String ParseSt
stepItem st item = case item of
  AInst i ->
    let off = psTextOff st
     in Right st {psTextOff = off + 4, psText = (off, TInst i) : psText st}
  ALabel lbl -> Right (defineLabel st lbl)
  ALabelComment lbl _ -> Right (defineLabel st lbl)
  ASec E.SecText -> Right st {psSec = SecText}
  ASec E.SecData -> Right st {psSec = SecData}
  ASec E.SecCstring -> Right st {psSec = SecData}
  AAlign p -> alignSec st p
  AQuad w -> Right (addData st (DWord64 w) 8)
  AQuadComment w _ -> Right (addData st (DWord64 w) 8)
  AQuadSym sym o -> Right (addData st (DQuadSym sym o) 8)
  ALongDiffDiv8 a b -> Right (addData st (DLongDiffDiv8 a b) 4)
  AWord32 w -> Right (addData st (DWord32 w) 4)
  ARaw raw -> parseLine st raw

alignSec :: ParseSt -> Int -> Either String ParseSt
alignSec st p =
  let al = shiftL 1 p :: Int
   in case psSec st of
        SecText ->
          let off = psTextOff st
              pad = (al - (off `mod` al)) `mod` al
           in if pad == 0
                then Right st
                else
                  if pad `mod` 4 == 0
                    then
                      let nops = [(off + 4 * i, TInst (AMov True 31 31)) | i <- [0 .. pad `div` 4 - 1]]
                       in Right st {psTextOff = off + pad, psText = reverse nops ++ psText st}
                    else Left ("unaligned text pad: .p2align " ++ show p)
        SecData ->
          let off = psDataOff st
              pad = (al - (off `mod` al)) `mod` al
           in Right (if pad == 0 then st else st {psDataOff = off + pad, psData = (off, DZero pad) : psData st})
        SecBss ->
          let off = psBssOff st
              pad = (al - (off `mod` al)) `mod` al
           in Right st {psBssOff = off + pad}

parseLine :: ParseSt -> String -> Either String ParseSt
parseLine st raw =
  let cleaned = trim (stripComment raw)
   in if null cleaned
        then Right st
        else case splitLabel cleaned of
          Just (lbl, rest) ->
            let st1 = defineLabel st lbl
             in if null rest then Right st1 else parseDirectiveOrInst st1 rest
          Nothing -> parseDirectiveOrInst st cleaned

defineLabel :: ParseSt -> String -> ParseSt
defineLabel st lbl =
  let off = case psSec st of
        SecText -> psTextOff st
        SecData -> psDataOff st
        SecBss -> psBssOff st
   in st {psSyms = M.insert lbl (psSec st, off) (psSyms st)}

parseDirectiveOrInst :: ParseSt -> String -> Either String ParseSt
parseDirectiveOrInst st s
  | ".section" `isPrefixOf` s =
      let rest = trim (drop 8 s)
       in if "__TEXT,__text" `isPrefixOf` rest
            then Right st {psSec = SecText}
            else
              if "__DATA" `isPrefixOf` rest || "__TEXT,__cstring" `isPrefixOf` rest
                then Right st {psSec = SecData}
                else Left ("unknown section: " ++ s)
  | ".globl" `isPrefixOf` s =
      let sym = trim (drop 6 s)
       in Right st {psGlobl = S.insert sym (psGlobl st)}
  | ".p2align" `isPrefixOf` s = do
      p <- parseIntSimple (trim (drop 8 s))
      alignSec st (fromIntegral p)
  | ".zerofill" `isPrefixOf` s =
      let args = map trim (splitComma (trim (drop 9 s)))
       in case args of
            ["__DATA", "__bss", sym, szStr, alStr] -> do
              sz <- fromIntegral <$> parseIntSimple szStr
              alPow <- fromIntegral <$> parseIntSimple alStr
              let al = shiftL 1 alPow :: Int
                  off0 = psBssOff st
                  off = off0 + ((al - (off0 `mod` al)) `mod` al)
              Right st {psBssOff = off + sz, psSyms = M.insert sym (SecBss, off) (psSyms st)}
            _ -> Left ("bad .zerofill: " ++ s)
  | ".zero" `isPrefixOf` s = do
      n <- fromIntegral <$> parseIntSimple (trim (drop 5 s))
      Right (addData st (DZero n) n)
  | ".asciz" `isPrefixOf` s = do
      bs <- parseAsciz (trim (drop 6 s))
      let bs0 = B.snoc bs 0
      Right (addData st (DBytes bs0) (B.length bs0))
  | ".byte" `isPrefixOf` s = do
      vs <- mapM (parseIntSimple . trim) (splitComma (trim (drop 5 s)))
      let bs = B.pack (map fromIntegral vs)
      Right (addData st (DBytes bs) (B.length bs))
  | ".short" `isPrefixOf` s || ".hword" `isPrefixOf` s = do
      vs <- mapM (parseIntSimple . trim) (splitComma (trim (drop 6 s)))
      let bs = BL.toStrict (BB.toLazyByteString (mconcat [BB.word16LE (fromIntegral v) | v <- vs]))
      Right (addData st (DBytes bs) (B.length bs))
  | ".long" `isPrefixOf` s || ".word" `isPrefixOf` s =
      let arg = trim (drop 5 s)
       in case parseDiffDiv8 arg of
            Just (a, b) -> Right (addData st (DLongDiffDiv8 a b) 4)
            Nothing -> do
              v <- parseIntSimple arg
              let bs = BL.toStrict (BB.toLazyByteString (BB.word32LE (fromIntegral v)))
              Right (addData st (DBytes bs) 4)
  | ".quad" `isPrefixOf` s =
      foldM' parseOneQuad st (map trim (splitComma (trim (drop 5 s))))
  | ".file" `isPrefixOf` s || ".loc" `isPrefixOf` s =
      Right st
  | otherwise =
      case psSec st of
        SecText ->
          let off = psTextOff st
           in Right st {psTextOff = off + 4, psText = (off, TRaw s) : psText st}
        _ -> Left ("instruction outside __text: " ++ s)

parseOneQuad :: ParseSt -> String -> Either String ParseSt
parseOneQuad st arg = case parseIntSimple arg of
  Right v ->
    let bs = BL.toStrict (BB.toLazyByteString (BB.word64LE (fromIntegral v)))
     in Right (addData st (DBytes bs) 8)
  Left _ -> case break (== '+') arg of
    (sym, '+' : offStr) -> do
      o <- parseIntSimple (trim offStr)
      Right (addData st (DQuadSym (trim sym) o) 8)
    _ -> Right (addData st (DQuadSym arg 0) 8)

addData :: ParseSt -> DataItem -> Int -> ParseSt
addData st item len =
  let off = psDataOff st
   in st {psDataOff = off + len, psData = (off, item) : psData st}

-- Pass 2b: encode __data items ----------------------------------------------------------------

encodeData :: M.Map String (Sec, Int) -> [(Int, DataItem)] -> Either String (BB.Builder, [(Int, String)])
encodeData syms = go mempty []
  where
    go b rels [] = Right (b, reverse rels)
    go b rels ((off, item) : rest) = case item of
      DBytes bs -> go (b <> BB.byteString bs) rels rest
      DWord64 w -> go (b <> BB.word64LE w) rels rest
      DWord32 w -> go (b <> BB.word32LE w) rels rest
      DZero n -> go (b <> zeroBytes n) rels rest
      DQuadSym sym addend -> go (b <> BB.int64LE addend) ((off, sym) : rels) rest
      DLongDiffDiv8 a bSym -> case (M.lookup a syms, M.lookup bSym syms) of
        (Just (SecData, oa), Just (SecData, ob)) ->
          let diff = fromIntegral ((oa - ob) `div` 8) :: Int32
           in go (b <> BB.int32LE diff) rels rest
        _ -> Left ("unresolved .long diff: (" ++ a ++ " - " ++ bSym ++ ")/8")

-- Mach-O binary helpers -----------------------------------------------------------------------

section64 :: String -> String -> Word64 -> Word64 -> Word32 -> Word32 -> Word32 -> Word32 -> Word32 -> BB.Builder
section64 sect seg addr size off align reloff nreloc flags =
  fixedStr16 sect
    <> fixedStr16 seg
    <> BB.word64LE addr
    <> BB.word64LE size
    <> BB.word32LE off
    <> BB.word32LE align
    <> BB.word32LE reloff
    <> BB.word32LE nreloc
    <> BB.word32LE flags
    <> BB.word32LE 0
    <> BB.word32LE 0
    <> BB.word32LE 0

fixedStr16 :: String -> BB.Builder
fixedStr16 s =
  let bs = B.pack (take 16 (map (fromIntegral . ord) s ++ repeat 0))
   in BB.byteString bs

zeroBytes :: Int -> BB.Builder
zeroBytes n
  | n <= 0 = mempty
  | otherwise = BB.byteString (B.replicate n 0)

buildStrTab :: [String] -> ([Int], BB.Builder, Int)
buildStrTab = go 1 (BB.word8 0) []
  where
    go off b offs [] = (reverse offs, b, off)
    go off b offs (s : ss) =
      let bs = B.pack (map (fromIntegral . ord) s)
          b' = b <> BB.byteString bs <> BB.word8 0
       in go (off + B.length bs + 1) b' (off : offs) ss

align4 :: Int -> Int
align4 n = (n + 3) .&. (-4)

align8 :: Int -> Int
align8 n = (n + 7) .&. (-8)

align8W :: Word64 -> Word64
align8W n = (n + 7) .&. complement7
  where
    complement7 = 0xfffffffffffffff8

-- Parsing helpers -----------------------------------------------------------------------------

foldM' :: (a -> b -> Either e a) -> a -> [b] -> Either e a
foldM' _ !acc [] = Right acc
foldM' f !acc (x : xs) = case f acc x of
  Left e -> Left e
  Right !acc' -> foldM' f acc' xs

trim :: String -> String
trim = dropWhile isSpace . reverse . dropWhile isSpace . reverse

-- | Strip @//@ comments outside double-quoted string literals.
stripComment :: String -> String
stripComment = go False
  where
    go _ [] = []
    go False ('/' : '/' : _) = []
    go False ('"' : cs) = '"' : go True cs
    go True ('\\' : c : cs) = '\\' : c : go True cs
    go True ('"' : cs) = '"' : go False cs
    go inQ (c : cs) = c : go inQ cs

-- | Split @label: rest@ if the line begins with a label (outside quotes).
splitLabel :: String -> Maybe (String, String)
splitLabel s = case span isLabelChar s of
  (lbl@(_ : _), ':' : rest) -> Just (lbl, trim rest)
  _ -> Nothing
  where
    isLabelChar c = not (isSpace c) && c /= ':' && c /= '"' && c /= ','

splitComma :: String -> [String]
splitComma [] = []
splitComma s = case break (== ',') s of
  (a, ',' : b) -> a : splitComma b
  (a, _) -> [a]

parseIntSimple :: String -> Either String Int64
parseIntSimple ('-' : rest) = negate <$> parseIntSimple rest
parseIntSimple ('0' : 'x' : hs)
  | not (null hs), all isHexDigit hs, (v, "") : _ <- readHex hs = Right v
parseIntSimple ds | not (null ds), all isDigit ds = Right (read ds)
parseIntSimple s = Left ("bad integer literal: " ++ s)

-- | Match @(L_ks_11 - L_ks_12)/8@.
parseDiffDiv8 :: String -> Maybe (String, String)
parseDiffDiv8 s = case s of
  '(' : rest -> case break (== ')') rest of
    (inner, ") / 8") -> splitSub inner
    (inner, ")/8") -> splitSub inner
    _ -> Nothing
  _ -> Nothing
  where
    splitSub inner = case break (== '-') inner of
      (a, '-' : b) -> Just (trim a, trim b)
      _ -> Nothing

parseAsciz :: String -> Either String B.ByteString
parseAsciz s = case s of
  '"' : rest -> go [] rest
  _ -> Left ("bad .asciz: " ++ s)
  where
    go acc ['"'] = Right (B.pack (reverse acc))
    go acc ('\\' : c : cs) = case c of
      'n' -> go (10 : acc) cs
      't' -> go (9 : acc) cs
      'r' -> go (13 : acc) cs
      '\\' -> go (92 : acc) cs
      '"' -> go (34 : acc) cs
      o1 | isOctDigit o1 ->
        let (ds, rest') = span isOctDigit (o1 : cs)
            (oct, extra) = splitAt 3 ds
            val = case readOct oct of (v, _) : _ -> v :: Int; [] -> 0
         in go (fromIntegral val : acc) (extra ++ rest')
      _ -> go (fromIntegral (ord c) : acc) cs
    go acc (c : cs) = go (fromIntegral (ord c) : acc) cs
    go _ [] = Left ("unterminated .asciz: " ++ s)
