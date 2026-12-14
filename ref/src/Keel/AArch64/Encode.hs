-- | Direct AArch64 (ARMv8) 32-bit instruction encoder for the instruction subset emitted by
-- "Keel.AArch64" (Phase 2 of the compiler speed plan).
module Keel.AArch64.Encode (RelocKind (..), Encoded (..), encodeInst) where

import Data.Bits (Bits (..), complement, popCount, shiftL, shiftR, (.&.), (.|.))
import Data.Char (isDigit, isHexDigit, isSpace)
import Data.Int (Int64)
import Data.Word (Word32, Word64)
import Numeric (readHex)

-- | Relocation kinds needed by the Mach-O ARM64 object writer.
data RelocKind
  = RelBranch26 -- ^ ARM64_RELOC_BRANCH26 (b / bl to external symbol)
  | RelPage21 -- ^ ARM64_RELOC_PAGE21 (adrp xD, sym@PAGE)
  | RelPageOff12 -- ^ ARM64_RELOC_PAGEOFF12 (add xD, xN, sym@PAGEOFF)
  deriving (Eq, Show)

-- | One encoded 32-bit instruction, optionally carrying a relocation or unresolved branch.
data Encoded = Encoded
  { encWord :: !Word32
  , encReloc :: !(Maybe (RelocKind, String))
  }
  deriving (Eq, Show)

plain :: Word32 -> Either String Encoded
plain w = Right (Encoded w Nothing)

withRel :: Word32 -> RelocKind -> String -> Either String Encoded
withRel w k s = Right (Encoded w (Just (k, s)))

-- | Encode one AArch64 assembly instruction line (comments stripped, trimmed).
-- @resolveSym@ looks up local __text labels, returning their byte offset in __text.
-- @pc@ is this instruction's byte offset in __text.
encodeInst :: (String -> Maybe Int) -> Int -> String -> Either String Encoded
encodeInst resolveSym pc line =
  case splitMnemonic line of
    Nothing -> Left ("empty instruction: " ++ line)
    Just (mn, rest) ->
      let ops = splitOps rest
       in case mn of
            "ret" -> plain 0xd65f03c0
            "br" -> case ops of
              [r] -> do rn <- regX r; plain (0xd61f0000 .|. shiftL rn 5)
              _ -> bad
            "blr" -> case ops of
              [r] -> do rn <- regX r; plain (0xd63f0000 .|. shiftL rn 5)
              _ -> bad
            "b" -> encodeB False ops
            "bl" -> encodeB True ops
            'b' : '.' : cc -> encodeBCond cc ops
            "cbz" -> encodeCbz False ops
            "cbnz" -> encodeCbz True ops
            "tbz" -> encodeTbz False ops
            "tbnz" -> encodeTbz True ops
            "adrp" -> case ops of
              [d, tgt] -> do
                rd <- regX d
                sym <- stripSuffix "@PAGE" tgt
                withRel (0x90000000 .|. rd) RelPage21 sym
              _ -> bad
            "mov" -> encodeMov ops
            "movz" -> encodeMoveWide 2 ops
            "movn" -> encodeMoveWide 0 ops
            "movk" -> encodeMoveWide 3 ops
            "add" -> encodeAddSub False False ops
            "adds" -> encodeAddSub False True ops
            "sub" -> encodeAddSub True False ops
            "subs" -> encodeAddSub True True ops
            "cmp" -> encodeCmp True ops
            "cmn" -> encodeCmp False ops
            "and" -> encodeLogic 0 ops
            "orr" -> encodeLogic 1 ops
            "eor" -> encodeLogic 2 ops
            "tst" -> encodeTst ops
            "lsl" -> encodeShift (0 :: Int) ops
            "lsr" -> encodeShift (1 :: Int) ops
            "asr" -> encodeShift (2 :: Int) ops
            "sxtb" -> encodeSxt (7 :: Word32) ops
            "sxth" -> encodeSxt (15 :: Word32) ops
            "sxtw" -> encodeSxt (31 :: Word32) ops
            "mul" -> case ops of
              [d, n, m] -> do
                (sf, rd) <- regG d
                (_, rn) <- regG n
                (_, rm) <- regG m
                plain (sfBit sf .|. 0x1b007c00 .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
              _ -> bad
            "msub" -> case ops of
              [d, n, m, a] -> do
                (sf, rd) <- regG d
                (_, rn) <- regG n
                (_, rm) <- regG m
                (_, ra) <- regG a
                plain (sfBit sf .|. 0x1b008000 .|. shiftL rm 16 .|. shiftL ra 10 .|. shiftL rn 5 .|. rd)
              _ -> bad
            "smulh" -> case ops of
              [d, n, m] -> do
                rd <- regX d; rn <- regX n; rm <- regX m
                plain (0x9b407c00 .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
              _ -> bad
            "umulh" -> case ops of
              [d, n, m] -> do
                rd <- regX d; rn <- regX n; rm <- regX m
                plain (0x9bc07c00 .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
              _ -> bad
            "udiv" -> encodeDiv False ops
            "sdiv" -> encodeDiv True ops
            "rbit" -> encodeUnary1 0x5ac00000 ops
            "rev16" -> encodeUnary1 0x5ac00400 ops
            "rev" -> case ops of
              [d, n] -> do
                (sf, rd) <- regG d
                (_, rn) <- regG n
                plain (if sf then 0xdac00c00 .|. shiftL rn 5 .|. rd else 0x5ac00800 .|. shiftL rn 5 .|. rd)
              _ -> bad
            "clz" -> encodeUnary1 0x5ac01000 ops
            "csel" -> encodeCondSel 0 0 ops
            "csinv" -> encodeCondSel 1 0 ops
            "cset" -> case ops of
              [d, cc] -> do
                (sf, rd) <- regG d
                c <- condCode cc
                let cInv = c `xor` 1
                plain (sfBit sf .|. 0x1a9f07e0 .|. shiftL cInv 12 .|. rd)
              _ -> bad
            "ldr" -> encodeLdSt 1 ops
            "str" -> encodeLdSt 0 ops
            "ldur" -> encodeLdStUnscaled 1 ops
            "stur" -> encodeLdStUnscaled 0 ops
            "ldrb" -> encodeLdStSize 0 1 ops
            "strb" -> encodeLdStSize 0 0 ops
            "ldrsb" -> encodeLdStSigned 0 ops
            "ldrh" -> encodeLdStSize 1 1 ops
            "strh" -> encodeLdStSize 1 0 ops
            "ldrsh" -> encodeLdStSigned 1 ops
            "ldrsw" -> encodeLdrsw ops
            "ldp" -> encodePair True ops
            "stp" -> encodePair False ops
            "ldaxr" -> case ops of
              [t, mem] -> do
                (sf, rt) <- regG t
                (rn, off) <- parseMemSimple mem
                if off /= 0 then bad else plain ((if sf then 0xc85ffc00 else 0x885ffc00) .|. shiftL rn 5 .|. rt)
              _ -> bad
            "stlxr" -> case ops of
              [s, t, mem] -> do
                rs <- regW s
                (sf, rt) <- regG t
                (rn, off) <- parseMemSimple mem
                if off /= 0 then bad else plain ((if sf then 0xc800fc00 else 0x8800fc00) .|. shiftL rs 16 .|. shiftL rn 5 .|. rt)
              _ -> bad
            "fmov" -> encodeFmov ops
            "fadd" -> encodeFpBin 0x1e602800 ops
            "fsub" -> encodeFpBin 0x1e603800 ops
            "fmul" -> encodeFpBin 0x1e600800 ops
            "fdiv" -> encodeFpBin 0x1e601800 ops
            "fsqrt" -> case ops of
              [d, n] -> do rd <- regD d; rn <- regD n; plain (0x1e61c000 .|. shiftL rn 5 .|. rd)
              _ -> bad
            "fcmp" -> case ops of
              [n, m] -> do rn <- regD n; rm <- regD m; plain (0x1e602000 .|. shiftL rm 16 .|. shiftL rn 5)
              _ -> bad
            "scvtf" -> encodeCvtToFp 0x1e620000 ops
            "ucvtf" -> encodeCvtToFp 0x1e630000 ops
            "fcvtzs" -> encodeCvtFromFp 0x1e780000 ops
            "fcvtzu" -> encodeCvtFromFp 0x1e790000 ops
            "movi" -> case ops of
              [vd, imm] | imm == "#0" -> do
                rd <- regV2d vd
                plain (0x6f00e400 .|. rd)
              _ -> bad
            "dup" -> case ops of
              [vd, xn] -> do
                rd <- regV2d vd
                rn <- regX xn
                plain (0x4e080c00 .|. shiftL rn 5 .|. rd)
              _ -> bad
            "sxtl" -> encodeNeonXtl 0x0f20a400 False ops
            "sxtl2" -> encodeNeonXtl 0x4f20a400 True ops
            "uxtl" -> encodeNeonXtl 0x2f20a400 False ops
            "uxtl2" -> encodeNeonXtl 0x6f20a400 True ops
            _ -> bad
  where
    bad = Left ("unsupported AArch64 instruction: " ++ line)

    encodeB isBl ops = case ops of
      [sym] ->
        let base = if isBl then 0x94000000 else 0x14000000
         in case resolveSym sym of
              Just target ->
                let disp = (target - pc) `shiftR` 2
                 in if disp < -0x2000000 || disp >= 0x2000000
                      then Left ("branch26 out of range: " ++ line)
                      else plain (base .|. (fromIntegral disp .&. 0x03ffffff))
              Nothing -> withRel base RelBranch26 sym
      _ -> bad

    encodeBCond cc ops = case ops of
      [sym] -> do
        c <- condCode cc
        target <- maybe (Left ("unresolved local branch target: " ++ sym)) Right (resolveSym sym)
        let disp = (target - pc) `shiftR` 2
        if disp < -0x40000 || disp >= 0x40000
          then Left ("b.cond out of range: " ++ line)
          else plain (0x54000000 .|. shiftL (fromIntegral disp .&. 0x7ffff) 5 .|. c)
      _ -> bad

    encodeCbz isNz ops = case ops of
      [t, sym] -> do
        (sf, rt) <- regG t
        target <- maybe (Left ("unresolved cbz target: " ++ sym)) Right (resolveSym sym)
        let disp = (target - pc) `shiftR` 2
        if disp < -0x40000 || disp >= 0x40000
          then Left ("cbz out of range: " ++ line)
          else plain (sfBit sf .|. (if isNz then 0x35000000 else 0x34000000) .|. shiftL (fromIntegral disp .&. 0x7ffff) 5 .|. rt)
      _ -> bad

    encodeTbz isNz ops = case ops of
      [t, bitStr, sym] -> do
        (_, rt) <- regG t
        b <- parseImm bitStr
        target <- maybe (Left ("unresolved tbz target: " ++ sym)) Right (resolveSym sym)
        let disp = (target - pc) `shiftR` 2
            b5 = fromIntegral ((b `shiftR` 5) .&. 1) :: Word32
            b40 = fromIntegral (b .&. 0x1f) :: Word32
        if disp < -0x2000 || disp >= 0x2000
          then Left ("tbz out of range: " ++ line)
          else plain (shiftL b5 31 .|. (if isNz then 0x37000000 else 0x36000000) .|. shiftL b40 19 .|. shiftL (fromIntegral disp .&. 0x3fff) 5 .|. rt)
      _ -> bad

    encodeMov ops = case ops of
      [d, s]
        | d == "sp" || s == "sp" -> do
            (sf, rd) <- regGSp d
            (_, rn) <- regGSp s
            plain (sfBit sf .|. 0x11000000 .|. shiftL rn 5 .|. rd)
        | '#' : _ <- s -> do
            (sf, rd) <- regG d
            v <- parseImm s
            encodeMovImm sf rd v
        | Just (vn, lane) <- parseVDLane s -> do
            rd <- regX d
            let imm5 = if lane == 0 then 0x08 else 0x18 :: Word32
            plain (0x4e003c00 .|. shiftL imm5 16 .|. shiftL vn 5 .|. rd)
        | otherwise -> do
            (sf, rd) <- regG d
            (_, rm) <- regG s
            plain (sfBit sf .|. 0x2a0003e0 .|. shiftL rm 16 .|. rd)
      _ -> bad

    encodeMovImm sf rd v =
      let w :: Word64
          w = if sf then fromIntegral v else fromIntegral v .&. 0xffffffff
          wNot = if sf then complement w else complement w .&. 0xffffffff
          tryShift sh
            | (w .&. complement (shiftL 0xffff sh)) == 0 = Just (2 :: Word32, fromIntegral (shiftR w sh) :: Word32, fromIntegral (sh `div` 16) :: Word32)
            | (wNot .&. complement (shiftL 0xffff sh)) == 0 = Just (0 :: Word32, fromIntegral (shiftR wNot sh) :: Word32, fromIntegral (sh `div` 16) :: Word32)
            | otherwise = Nothing
          shifts = if sf then [0, 16, 32, 48] else [0, 16]
       in case [r | sh <- shifts, Just r <- [tryShift sh]] of
            (opc, imm16, hw) : _ ->
              plain (sfBit sf .|. shiftL opc 29 .|. 0x12800000 .|. shiftL hw 21 .|. shiftL imm16 5 .|. rd)
            [] -> case encodeLogicalImm sf w of
              Just (nBit, immr, imms) ->
                plain (sfBit sf .|. 0x320003e0 .|. shiftL nBit 22 .|. shiftL immr 16 .|. shiftL imms 10 .|. rd)
              Nothing -> Left ("mov immediate cannot be encoded in one instruction: " ++ line)

    encodeMoveWide opc ops = case ops of
      [d, immStr] -> do
        (sf, rd) <- regG d
        v <- parseImm immStr
        plain (sfBit sf .|. shiftL opc 29 .|. 0x12800000 .|. shiftL (fromIntegral v .&. 0xffff) 5 .|. rd)
      [d, immStr, shStr] -> do
        (sf, rd) <- regG d
        v <- parseImm immStr
        sh <- parseLsl shStr
        plain (sfBit sf .|. shiftL opc 29 .|. 0x12800000 .|. shiftL (fromIntegral (sh `div` 16)) 21 .|. shiftL (fromIntegral v .&. 0xffff) 5 .|. rd)
      _ -> bad

    encodeAddSub isSub isS ops = case ops of
      -- NEON vector add/sub: add vD.2d, vN.2d, vM.2d
      [d, n, m] | not isS, ".2d" `hasSuffix` d -> do
        rd <- regV2d d; rn <- regV2d n; rm <- regV2d m
        plain ((if isSub then 0x6ee08400 else 0x4ee08400) .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
      [d, n, tgt] | not isSub, not isS, "@PAGEOFF" `hasSuffix` tgt -> do
        rd <- regXSp d
        rn <- regXSp n
        sym <- stripSuffix "@PAGEOFF" tgt
        withRel (0x91000000 .|. shiftL rn 5 .|. rd) RelPageOff12 sym
      [d, n, immStr] | '#' : _ <- immStr -> do
        (sf, rd) <- regGSp d
        (_, rn) <- regGSp n
        v <- parseImm immStr
        encodeAddSubImm sf isSub isS rd rn v 0
      [d, n, immStr, shStr] | '#' : _ <- immStr -> do
        (sf, rd) <- regGSp d
        (_, rn) <- regGSp n
        v <- parseImm immStr
        sh <- parseLsl shStr
        if sh == 12 then encodeAddSubImm sf isSub isS rd rn v 1 else bad
      [d, n, m] -> do
        (sf, rd) <- regGSp d
        (_, rn) <- regGSp n
        (_, rm) <- regG m
        if d == "sp" || n == "sp"
          then -- extended register form (UXTX #0) when SP is involved
            plain (sfBit sf .|. opBit isSub .|. sBit isS .|. 0x0b206000 .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
          else
            plain (sfBit sf .|. opBit isSub .|. sBit isS .|. 0x0b000000 .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
      [d, n, m, shStr] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        (_, rm) <- regG m
        (shCode, amt) <- parseShiftOp shStr
        plain (sfBit sf .|. opBit isSub .|. sBit isS .|. 0x0b000000 .|. shiftL shCode 22 .|. shiftL rm 16 .|. shiftL amt 10 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeAddSubImm sf isSub isS rd rn v sh
      | v >= 0 && v < 4096 =
          plain (sfBit sf .|. opBit isSub .|. sBit isS .|. 0x11000000 .|. shiftL sh 22 .|. shiftL (fromIntegral v) 10 .|. shiftL rn 5 .|. rd)
      | v < 0 && (-v) < 4096 && sh == 0 =
          plain (sfBit sf .|. opBit (not isSub) .|. sBit isS .|. 0x11000000 .|. shiftL (fromIntegral (-v)) 10 .|. shiftL rn 5 .|. rd)
      | otherwise = Left ("add/sub immediate out of range: " ++ line)

    encodeCmp isSub ops = case ops of
      [n, immStr] | '#' : _ <- immStr -> do
        (sf, rn) <- regGSp n
        v <- parseImm immStr
        encodeAddSubImm sf isSub True 31 rn v 0
      [n, m] -> do
        (sf, rn) <- regGSp n
        (_, rm) <- regG m
        if n == "sp"
          then plain (sfBit sf .|. opBit isSub .|. sBit True .|. 0x0b206000 .|. shiftL rm 16 .|. shiftL rn 5 .|. 31)
          else plain (sfBit sf .|. opBit isSub .|. sBit True .|. 0x0b000000 .|. shiftL rm 16 .|. shiftL rn 5 .|. 31)
      [n, m, shStr] -> do
        (sf, rn) <- regG n
        (_, rm) <- regG m
        (shCode, amt) <- parseShiftOp shStr
        plain (sfBit sf .|. opBit isSub .|. sBit True .|. 0x0b000000 .|. shiftL shCode 22 .|. shiftL rm 16 .|. shiftL amt 10 .|. shiftL rn 5 .|. 31)
      _ -> bad

    encodeLogic opc ops = case ops of
      -- NEON 16b bitwise: and/orr/eor vD.16b, vN.16b, vM.16b
      [d, n, m] | ".16b" `hasSuffix` d -> do
        rd <- regV16b d; rn <- regV16b n; rm <- regV16b m
        let base = case opc of
              0 -> 0x4e201c00
              1 -> 0x4ea01c00
              _ -> 0x6e201c00
        plain (base .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
      [d, n, immStr] | '#' : _ <- immStr -> do
        (sf, rd) <- regGSp d
        (_, rn) <- regG n
        v <- parseImm immStr
        let w = if sf then fromIntegral v else fromIntegral v .&. 0xffffffff
        case encodeLogicalImm sf w of
          Just (nBit, immr, imms) ->
            plain (sfBit sf .|. shiftL opc 29 .|. 0x12000000 .|. shiftL nBit 22 .|. shiftL immr 16 .|. shiftL imms 10 .|. shiftL rn 5 .|. rd)
          Nothing -> Left ("logical immediate unencodable: " ++ line)
      [d, n, m] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        (_, rm) <- regG m
        plain (sfBit sf .|. shiftL opc 29 .|. 0x0a000000 .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
      [d, n, m, shStr] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        (_, rm) <- regG m
        (shCode, amt) <- parseShiftOp shStr
        plain (sfBit sf .|. shiftL opc 29 .|. 0x0a000000 .|. shiftL shCode 22 .|. shiftL rm 16 .|. shiftL amt 10 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeTst ops = case ops of
      [n, immStr] | '#' : _ <- immStr -> do
        (sf, rn) <- regG n
        v <- parseImm immStr
        let w = if sf then fromIntegral v else fromIntegral v .&. 0xffffffff
        case encodeLogicalImm sf w of
          Just (nBit, immr, imms) ->
            plain (sfBit sf .|. 0x7200001f .|. shiftL nBit 22 .|. shiftL immr 16 .|. shiftL imms 10 .|. shiftL rn 5)
          Nothing -> Left ("tst immediate unencodable: " ++ line)
      [n, m] -> do
        (sf, rn) <- regG n
        (_, rm) <- regG m
        plain (sfBit sf .|. 0x6a00001f .|. shiftL rm 16 .|. shiftL rn 5)
      _ -> bad

    encodeShift kind ops = case ops of
      [d, n, immStr] | '#' : _ <- immStr -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        k <- parseImm immStr
        let w = if sf then 64 else 32
            nBit = if sf then 1 else 0 :: Word32
            (opc, immr, imms) = case kind of
              0 -> (2 :: Word32, fromIntegral ((w - k) `mod` w), fromIntegral (w - 1 - k)) -- lsl -> ubfm
              1 -> (2, fromIntegral k, fromIntegral (w - 1)) -- lsr -> ubfm
              _ -> (0, fromIntegral k, fromIntegral (w - 1)) -- asr -> sbfm
        plain (sfBit sf .|. shiftL opc 29 .|. 0x13000000 .|. shiftL nBit 22 .|. shiftL immr 16 .|. shiftL imms 10 .|. shiftL rn 5 .|. rd)
      [d, n, m] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        (_, rm) <- regG m
        plain (sfBit sf .|. 0x1ac02000 .|. shiftL rm 16 .|. shiftL (fromIntegral kind) 10 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeSxt imms ops = case ops of
      [d, n] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        let nBit = if sf then 1 else 0 :: Word32
        plain (sfBit sf .|. 0x13000000 .|. shiftL nBit 22 .|. shiftL imms 10 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeDiv sgn ops = case ops of
      [d, n, m] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        (_, rm) <- regG m
        plain (sfBit sf .|. 0x1ac00800 .|. (if sgn then 0x400 else 0) .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeUnary1 base ops = case ops of
      [d, n] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        plain (sfBit sf .|. base .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeCondSel op o2 ops = case ops of
      [d, n, m, cc] -> do
        (sf, rd) <- regG d
        (_, rn) <- regG n
        (_, rm) <- regG m
        c <- condCode cc
        plain (sfBit sf .|. shiftL op 30 .|. 0x1a800000 .|. shiftL rm 16 .|. shiftL c 12 .|. shiftL o2 10 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeLdSt opc ops = case ops of
      [t, mem] -> do
        (sf, rt) <- regG t
        let sz = if sf then 3 else 2
        encodeMemAccess sz opc rt mem
      _ -> bad

    encodeLdStUnscaled opc ops = case ops of
      [t, mem] -> do
        (sf, rt) <- regG t
        let sz = (if sf then 3 else 2) :: Int
        (rn, off) <- parseMemSimple mem
        encodeUnscaled sz opc rt rn off
      _ -> bad

    encodeLdStSize sz opc ops = case ops of
      [t, mem] -> do
        (_, rt) <- regG t
        encodeMemAccess sz opc rt mem
      _ -> bad

    encodeLdStSigned sz ops = case ops of
      [t, mem] -> do
        (sf, rt) <- regG t
        let opc = if sf then 2 else 3
        encodeMemAccess sz opc rt mem
      _ -> bad

    encodeLdrsw ops = case ops of
      [t, mem] -> do
        rt <- regX t
        encodeMemAccess 2 2 rt mem
      _ -> bad

    encodeMemAccess sz opc rt mem = case parseMem mem of
      Left e -> Left (e ++ " in " ++ line)
      Right (MemPageOff rn sym) ->
        withRel (shiftL (fromIntegral sz) 30 .|. 0x39000000 .|. shiftL opc 22 .|. shiftL rn 5 .|. rt) RelPageOff12 sym
      Right (MemImm rn off) ->
        let scale = shiftL 1 sz :: Int64
         in if off >= 0 && (off `mod` scale) == 0 && (off `div` scale) < 4096
              then
                let imm12 = fromIntegral (off `div` scale) :: Word32
                 in plain (shiftL (fromIntegral sz) 30 .|. 0x39000000 .|. shiftL opc 22 .|. shiftL imm12 10 .|. shiftL rn 5 .|. rt)
              else encodeUnscaled sz opc rt rn off
      Right (MemReg rn rm scaled) ->
        let sFlag = if scaled then 1 else 0 :: Word32
         in plain (shiftL (fromIntegral sz) 30 .|. 0x38206800 .|. shiftL opc 22 .|. shiftL rm 16 .|. shiftL sFlag 12 .|. shiftL rn 5 .|. rt)

    encodeUnscaled sz opc rt rn off
      | off >= -256 && off < 256 =
          plain (shiftL (fromIntegral sz) 30 .|. 0x38000000 .|. shiftL opc 22 .|. shiftL (fromIntegral off .&. 0x1ff) 12 .|. shiftL rn 5 .|. rt)
      | otherwise = Left ("unscaled offset out of range: " ++ line)

    encodePair isLoad ops = case ops of
      [t1, t2, mem] -> encodePairWith isLoad t1 t2 mem Nothing
      [t1, t2, mem, postImm] -> encodePairWith isLoad t1 t2 mem (Just postImm)
      _ -> bad

    encodePairWith isLoad t1 t2 mem mPost = do
      (isQ, rt1, rt2) <- case (regQ t1, regQ t2) of
        (Right q1, Right q2) -> Right (True, q1, q2)
        _ -> do r1 <- regX t1; r2 <- regX t2; Right (False, r1, r2)
      let scale = if isQ then 16 else 8 :: Int64
          vBit = if isQ then 0x04000000 else 0 :: Word32
          lBit = if isLoad then 0x00400000 else 0 :: Word32
      (mode, rn, off) <- case mPost of
        Just postStr -> do
          (r, o) <- parseMemSimple mem
          if o /= 0 then bad else do po <- parseImm postStr; Right (0x00800000 :: Word32, r, po)
        Nothing ->
          if "!" `hasSuffix` mem
            then do
              inner <- stripSuffix "!" mem
              (r, o) <- parseMemSimple inner
              Right (0x01800000, r, o)
            else do
              (r, o) <- parseMemSimple mem
              Right (0x01000000, r, o)
      if off `mod` scale /= 0 || off `div` scale < -64 || off `div` scale >= 64
        then Left ("ldp/stp offset out of range: " ++ line)
        else
          let imm7 = fromIntegral (off `div` scale) .&. 0x7f :: Word32
           in plain (0xa8000000 .|. vBit .|. mode .|. lBit .|. shiftL imm7 15 .|. shiftL rt2 10 .|. shiftL rn 5 .|. rt1)

    encodeFmov ops = case ops of
      [d, n]
        | Right rd <- regD d, Right rn <- regX n -> plain (0x9e670000 .|. shiftL rn 5 .|. rd)
        | Right rd <- regX d, Right rn <- regD n -> plain (0x9e660000 .|. shiftL rn 5 .|. rd)
        | Right rd <- regD d, Right rn <- regD n -> plain (0x1e604000 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeFpBin base ops = case ops of
      [d, n, m] -> do rd <- regD d; rn <- regD n; rm <- regD m; plain (base .|. shiftL rm 16 .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeCvtToFp base ops = case ops of
      [d, n] -> do rd <- regD d; (sf, rn) <- regG n; plain (sfBit sf .|. base .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeCvtFromFp base ops = case ops of
      [d, n] -> do (sf, rd) <- regG d; rn <- regD n; plain (sfBit sf .|. base .|. shiftL rn 5 .|. rd)
      _ -> bad

    encodeNeonXtl base isHigh ops = case ops of
      [vd, vn] -> do
        rd <- regV2d vd
        rn <- if isHigh then regV4s vn else regV2s vn
        plain (base .|. shiftL rn 5 .|. rd)
      _ -> bad

-- Helpers -------------------------------------------------------------------------------------

sfBit :: Bool -> Word32
sfBit sf = if sf then 0x80000000 else 0

opBit :: Bool -> Word32
opBit isSub = if isSub then 0x40000000 else 0

sBit :: Bool -> Word32
sBit isS = if isS then 0x20000000 else 0

splitMnemonic :: String -> Maybe (String, String)
splitMnemonic s =
  let s' = dropWhile isSpace s
   in if null s'
        then Nothing
        else
          let (mn, rest) = break isSpace s'
           in Just (mn, dropWhile isSpace rest)

-- | Split comma-separated operands while keeping @[...]@ bracketed expressions together.
splitOps :: String -> [String]
splitOps s = filter (not . null) (go (0 :: Int) "" s)
  where
    go _ acc [] = [trim (reverse acc)]
    go d acc (c : cs)
      | c == '[' = go (d + 1) (c : acc) cs
      | c == ']' = go (max 0 (d - 1)) (c : acc) cs
      | c == ',' && d == 0 = trim (reverse acc) : go 0 "" cs
      | otherwise = go d (c : acc) cs

trim :: String -> String
trim = dropWhile isSpace . reverse . dropWhile isSpace . reverse

hasSuffix :: String -> String -> Bool
hasSuffix suf s = length s >= length suf && drop (length s - length suf) s == suf

stripSuffix :: String -> String -> Either String String
stripSuffix suf s
  | hasSuffix suf s = Right (take (length s - length suf) s)
  | otherwise = Left ("expected suffix " ++ suf ++ " in " ++ s)

-- | General-purpose register (x0..x30/xzr, w0..w30/wzr); returns (is64, regNum).
regG :: String -> Either String (Bool, Word32)
regG "xzr" = Right (True, 31)
regG "wzr" = Right (False, 31)
regG ('x' : ds) | Just n <- parseRegNum ds, n <= 30 = Right (True, n)
regG ('w' : ds) | Just n <- parseRegNum ds, n <= 30 = Right (False, n)
regG r = Left ("bad gp register: " ++ r)

regGSp :: String -> Either String (Bool, Word32)
regGSp "sp" = Right (True, 31)
regGSp "wsp" = Right (False, 31)
regGSp r = regG r

regX :: String -> Either String Word32
regX "xzr" = Right 31
regX ('x' : ds) | Just n <- parseRegNum ds, n <= 30 = Right n
regX r = Left ("bad x register: " ++ r)

regXSp :: String -> Either String Word32
regXSp "sp" = Right 31
regXSp r = regX r

regW :: String -> Either String Word32
regW "wzr" = Right 31
regW ('w' : ds) | Just n <- parseRegNum ds, n <= 30 = Right n
regW r = Left ("bad w register: " ++ r)

regD :: String -> Either String Word32
regD ('d' : ds) | Just n <- parseRegNum ds, n <= 31 = Right n
regD r = Left ("bad d register: " ++ r)

regQ :: String -> Either String Word32
regQ ('q' : ds) | Just n <- parseRegNum ds, n <= 31 = Right n
regQ r = Left ("bad q register: " ++ r)

regV2d, regV16b, regV2s, regV4s :: String -> Either String Word32
regV2d s = stripSuffix ".2d" s >>= regV
regV16b s = stripSuffix ".16b" s >>= regV
regV2s s = stripSuffix ".2s" s >>= regV
regV4s s = stripSuffix ".4s" s >>= regV

regV :: String -> Either String Word32
regV ('v' : ds) | Just n <- parseRegNum ds, n <= 31 = Right n
regV r = Left ("bad v register: " ++ r)

parseVDLane :: String -> Maybe (Word32, Int)
parseVDLane s = case break (== '.') s of
  ('v' : ds, ".d[0]") | Just n <- parseRegNum ds, n <= 31 -> Just (n, 0)
  ('v' : ds, ".d[1]") | Just n <- parseRegNum ds, n <= 31 -> Just (n, 1)
  _ -> Nothing

parseRegNum :: String -> Maybe Word32
parseRegNum [] = Nothing
parseRegNum ds | all isDigit ds = Just (read ds)
parseRegNum _ = Nothing

parseImm :: String -> Either String Int64
parseImm ('#' : rest) = parseInt rest
parseImm s = Left ("expected immediate: " ++ s)

parseInt :: String -> Either String Int64
parseInt ('-' : rest) = negate <$> parseInt rest
parseInt ('0' : 'x' : hs)
  | not (null hs), all isHexDigit hs, (v, "") : _ <- readHex hs = Right v
parseInt ds | not (null ds), all isDigit ds = Right (read ds)
parseInt s = Left ("bad integer: " ++ s)

parseLsl :: String -> Either String Int
parseLsl s = case words s of
  ["lsl", imm] -> fromIntegral <$> parseImm imm
  _ -> Left ("expected lsl #n: " ++ s)

parseShiftOp :: String -> Either String (Word32, Word32)
parseShiftOp s = case words s of
  ["lsl", imm] -> do k <- parseImm imm; Right (0, fromIntegral k)
  ["lsr", imm] -> do k <- parseImm imm; Right (1, fromIntegral k)
  ["asr", imm] -> do k <- parseImm imm; Right (2, fromIntegral k)
  _ -> Left ("bad shift operand: " ++ s)

condCode :: String -> Either String Word32
condCode cc = case cc of
  "eq" -> Right 0x0
  "ne" -> Right 0x1
  "cs" -> Right 0x2
  "hs" -> Right 0x2
  "cc" -> Right 0x3
  "lo" -> Right 0x3
  "mi" -> Right 0x4
  "pl" -> Right 0x5
  "vs" -> Right 0x6
  "vc" -> Right 0x7
  "hi" -> Right 0x8
  "ls" -> Right 0x9
  "ge" -> Right 0xa
  "lt" -> Right 0xb
  "gt" -> Right 0xc
  "le" -> Right 0xd
  "al" -> Right 0xe
  _ -> Left ("unknown condition code: " ++ cc)

data MemOp = MemImm !Word32 !Int64 | MemReg !Word32 !Word32 !Bool | MemPageOff !Word32 !String

parseMem :: String -> Either String MemOp
parseMem s = case s of
  '[' : rest | "]" `hasSuffix` rest ->
    let inner = take (length rest - 1) rest
     in case splitOps inner of
          [base] -> do rn <- regXSp base; Right (MemImm rn 0)
          [base, offStr]
            | '#' : _ <- offStr -> do rn <- regXSp base; o <- parseImm offStr; Right (MemImm rn o)
            | "@PAGEOFF" `hasSuffix` offStr -> do rn <- regXSp base; sym <- stripSuffix "@PAGEOFF" offStr; Right (MemPageOff rn sym)
            | otherwise -> do rn <- regXSp base; rm <- regX offStr; Right (MemReg rn rm False)
          [base, idx, shStr] -> do
            rn <- regXSp base
            rm <- regX idx
            _ <- parseLsl shStr
            Right (MemReg rn rm True)
          _ -> Left ("bad memory operand: " ++ s)
  _ -> Left ("bad memory operand: " ++ s)

parseMemSimple :: String -> Either String (Word32, Int64)
parseMemSimple s = case parseMem s of
  Right (MemImm rn off) -> Right (rn, off)
  Right _ -> Left ("unexpected non-immediate memory operand: " ++ s)
  Left e -> Left e

-- | ARMv8 logical immediate encoder: returns @(N, immr, imms)@ if @val@ is a valid bitmask.
encodeLogicalImm :: Bool -> Word64 -> Maybe (Word32, Word32, Word32)
encodeLogicalImm sf val0
  | val == 0 || val == fullMask = Nothing
  | otherwise = go [2, 4, 8, 16, 32, 64]
  where
    width = if sf then 64 else 32
    fullMask = if sf then maxBound else 0xffffffff
    val = val0 .&. fullMask
    go [] = Nothing
    go (e : es)
      | e > width = Nothing
      | repeats e val = findRot e (val .&. elemMask e)
      | otherwise = go es
    elemMask e = if e == 64 then maxBound else shiftL 1 e - 1
    repeats e x
      | e == width = True
      | otherwise =
          let chunk = x .&. elemMask e
              check sh
                | sh >= width = True
                | (shiftR x sh .&. elemMask e) == chunk = check (sh + e)
                | otherwise = False
           in check e
    rotR e x r =
      let r' = r `mod` e
       in if r' == 0 then x else (shiftR x r' .|. shiftL x (e - r')) .&. elemMask e
    findRot e v =
      let ones = popCount v
          base = shiftL (1 :: Word64) ones - 1
       in case [r | r <- [0 .. e - 1], rotR e base r == v] of
            r : _ ->
              let nBit = if e == 64 then 1 else 0 :: Word32
                  immr = fromIntegral r :: Word32
                  imms = fromIntegral (((negate (2 * e)) .&. 0x3f) .|. (ones - 1)) :: Word32
               in Just (nBit, immr, imms)
            [] -> Nothing
