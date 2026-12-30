{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Fast ByteString lexer and recursive-descent parser for Keel surface syntax (@.kl@ files),
-- producing the surface program that "Keel.Infer" completes. Grammar summary (spec/surface.md
-- has the full description):
--
-- > [linear] data List a = Nil | Cons(a, List a)
-- > codata Ord a { lt : a -> a -> Bool }
-- > effect MMIO { read : i64 => i64 ; write : W => Unit }
-- > bitdata LineStatus : u8 { ready @ 0 ; thr_empty @ 5 ; parity @ 1..2 }
-- > def map : forall a b 'e. (a ->{'e} b) -> List a ->{'e, Diverge} List b =
-- >   \f xs. case xs of { Nil -> Nil | Cons(x, rest) -> Cons(f x, map f rest) }
-- > main = ...
module Keel.Parser (parseProgram, parseModule, parseModuleBS, parseLibrary) where

import Control.Monad (unless)
import Data.Bits ((.&.))
import Data.ByteString qualified as B
import Data.ByteString.Char8 qualified as BC
import Data.Char (chr)
import Data.List (nub)
import Data.Maybe (fromMaybe, mapMaybe)
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Word (Word8)
import Keel.Infer (freeVars)
import Keel.Syntax

-- | A single-file program: no imports, a @main@.
parseProgram :: FilePath -> String -> Either String Program
parseProgram path src = do
  Module imports decls main _ _ <- parseModule path src
  case (imports, main) of
    ((m, _, _) : _, _) -> Left (path ++ ": imports " ++ m ++ ": load it with keelc (the module loader)")
    (_, Nothing) -> Left (path ++ ": no main")
    ([], Just m) -> Right (Program (map snd decls) m)

-- | One source file of a multi-file program (see "Keel.Modules").
parseModule :: FilePath -> String -> Either String Module
parseModule path src = parseModuleBS path (TE.encodeUtf8 (T.pack src))

-- | Parse a UTF-8 'B.ByteString' module directly (used by "Keel.Modules" to avoid String decoding).
parseModuleBS :: FilePath -> B.ByteString -> Either String Module
parseModuleBS path bs = runP path (lexBS bs) (moduleP <* expectEof)

-- | Declarations without a @main@ (the prelude).
parseLibrary :: FilePath -> String -> Either String [Decl]
parseLibrary path src = runP path (lexBS (TE.encodeUtf8 (T.pack src))) (manyDecls <* expectEof)
  where
    manyDecls = do
      ok <- startsDecl
      if ok then (:) <$> (fst <$> decl) <*> manyDecls else pure []

-- Tokens & Lexer ----------------------------------------------------------------------------

data Kw
  = KwData | KwLinear | KwCodata | KwEffect | KwDef | KwMain | KwForall | KwLet | KwIn | KwVar
  | KwIf | KwThen | KwElse | KwCase | KwOf | KwCocase | KwHandle | KwWith | KwBox | KwUnbox
  | KwTrue | KwFalse | KwMut | KwTBox | KwUnit | KwBool | KwFree | KwLin
  | KwBitdata | KwLand | KwLor | KwLxor | KwLsl | KwLsr | KwAs | KwImport | KwPrivate | KwCell
  deriving (Eq, Show)

data Sym
  = SParenL | SParenR | SBraceL | SBraceR | SBrackL | SBrackT | SBrackR
  | SComma | SSemi | SColon | SCons | SDot | SDotDot | SBackslash | SBar
  | SEq | SEqEq | SBangEq | SLt | SLtEq | SGt | SGtEq
  | SArrow | SFatArrow | SAssign | SAmp | SAmpAmp | SBarBar | SBang | SAt
  | SPlus | SPlusWrap | SPlusSat | SPlusOpt
  | SMinus | SMinusWrap | SMinusSat | SMinusOpt
  | SStar | SStarWrap | SStarSat | SStarOpt
  | SSlash | SPercent
  | SOther !String
  deriving (Eq, Show)

data TokKind
  = TIdent !String
  | TUpper !String
  | TKw !Kw
  | TEffVar !String
  | TIntLit !Integer !(Maybe IntTy)
  | TFloatLit !Integer !Integer
  | TChar !Word8
  | TStr ![Word8]
  | TSym !Sym
  | TLexErr !String
  | TEOF
  deriving (Eq, Show)

data Tok = Tok
  { tokKind :: !TokKind
  , tokLine :: !Int
  , tokCol :: !Int
  , tokEndCol :: !Int
  }

isAlphaByte :: Word8 -> Bool
isAlphaByte w = (w >= 65 && w <= 90) || (w >= 97 && w <= 122)

isDigitByte :: Word8 -> Bool
isDigitByte w = w >= 48 && w <= 57

isHexByte :: Word8 -> Bool
isHexByte w = isDigitByte w || (w >= 65 && w <= 70) || (w >= 97 && w <= 102)

isOctByte :: Word8 -> Bool
isOctByte w = w >= 48 && w <= 55

isIdentStart :: Word8 -> Bool
isIdentStart w = isAlphaByte w || w == 95 -- '_'

isIdentCont :: Word8 -> Bool
isIdentCont w = isAlphaByte w || isDigitByte w || w == 95

isOpLetter :: Word8 -> Bool
isOpLetter w =
  w == 45 || w == 43 || w == 42 || w == 61 || w == 60 || w == 62
    || w == 38 || w == 124 || w == 58 || w == 37 || w == 63
-- "-+*=<>&|:%?"

isSpaceByte :: Word8 -> Bool
isSpaceByte w = w == 32 || w == 10 || w == 13 || w == 9 || w == 11 || w == 12

hexVal :: Word8 -> Integer
hexVal w
  | w >= 97 = fromIntegral (w - 87)
  | w >= 65 = fromIntegral (w - 55)
  | otherwise = fromIntegral (w - 48)

{-# INLINE lookupKw #-}
lookupKw :: B.ByteString -> Maybe Kw
lookupKw s = case B.length s of
  2 -> case s of
    "in" -> Just KwIn
    "if" -> Just KwIf
    "of" -> Just KwOf
    "as" -> Just KwAs
    _ -> Nothing
  3 -> case s of
    "def" -> Just KwDef
    "let" -> Just KwLet
    "var" -> Just KwVar
    "mut" -> Just KwMut
    "box" -> Just KwBox
    "Box" -> Just KwTBox
    "Lin" -> Just KwLin
    "lor" -> Just KwLor
    "lsl" -> Just KwLsl
    "lsr" -> Just KwLsr
    _ -> Nothing
  4 -> case s of
    "data" -> Just KwData
    "main" -> Just KwMain
    "then" -> Just KwThen
    "else" -> Just KwElse
    "case" -> Just KwCase
    "with" -> Just KwWith
    "true" -> Just KwTrue
    "Unit" -> Just KwUnit
    "Bool" -> Just KwBool
    "Free" -> Just KwFree
    "land" -> Just KwLand
    "lxor" -> Just KwLxor
    "cell" -> Just KwCell
    _ -> Nothing
  5 -> case s of
    "unbox" -> Just KwUnbox
    "false" -> Just KwFalse
    _ -> Nothing
  6 -> case s of
    "linear" -> Just KwLinear
    "codata" -> Just KwCodata
    "effect" -> Just KwEffect
    "forall" -> Just KwForall
    "cocase" -> Just KwCocase
    "handle" -> Just KwHandle
    "import" -> Just KwImport
    _ -> Nothing
  7 -> case s of
    "bitdata" -> Just KwBitdata
    "private" -> Just KwPrivate
    _ -> Nothing
  _ -> Nothing

{-# INLINE lookupIntTyBS #-}
lookupIntTyBS :: B.ByteString -> Maybe IntTy
lookupIntTyBS s = case s of
  "i8" -> Just i8
  "i16" -> Just i16
  "i32" -> Just i32
  "i64" -> Just i64
  "u8" -> Just u8
  "u16" -> Just u16
  "u32" -> Just u32
  "u64" -> Just u64
  "usize" -> Just usize
  _ -> Nothing

{-# INLINE lookupIntTy #-}
lookupIntTy :: String -> Maybe IntTy
lookupIntTy s = case s of
  "i8" -> Just i8
  "i16" -> Just i16
  "i32" -> Just i32
  "i64" -> Just i64
  "u8" -> Just u8
  "u16" -> Just u16
  "u32" -> Just u32
  "u64" -> Just u64
  "usize" -> Just usize
  _ -> Nothing

{-# INLINE classifyOp #-}
classifyOp :: B.ByteString -> Sym
classifyOp s = case s of
  ":" -> SColon
  "::" -> SCons
  "=" -> SEq
  "|" -> SBar
  "&" -> SAmp
  "+" -> SPlus
  "-" -> SMinus
  "*" -> SStar
  "%" -> SPercent
  "<" -> SLt
  ">" -> SGt
  "==" -> SEqEq
  "<=" -> SLtEq
  ">=" -> SGtEq
  "->" -> SArrow
  "=>" -> SFatArrow
  ":=" -> SAssign
  "&&" -> SAmpAmp
  "||" -> SBarBar
  "+%" -> SPlusWrap
  "+|" -> SPlusSat
  "+?" -> SPlusOpt
  "-%" -> SMinusWrap
  "-|" -> SMinusSat
  "-?" -> SMinusOpt
  "*%" -> SStarWrap
  "*|" -> SStarSat
  "*?" -> SStarOpt
  _ -> SOther (BC.unpack s)

lexBS :: B.ByteString -> [Tok]
lexBS bs = tightBrackets (go 0 1 1)
  where
    !len = B.length bs
    {-# INLINE at #-}
    at !i = B.index bs i

    go !i !line !col
      | i >= len = [Tok TEOF line col col]
      | otherwise =
          let !c = at i
           in if isSpaceByte c
                then skipSpace i line col
                else if c == 45 && i + 1 < len && at (i + 1) == 45 -- "--"
                  then skipLineComment (i + 2) line (col + 2)
                else if c == 123 && i + 1 < len && at (i + 1) == 45 -- "{-"
                  then skipBlockComment 1 (i + 2) line (col + 2)
                else lexTok i line col c

    skipSpace !i !line !col
      | i >= len = [Tok TEOF line col col]
      | otherwise =
          let !c = at i
           in if c == 10
                then skipSpace (i + 1) (line + 1) 1
                else if c == 9
                  then skipSpace (i + 1) line (col + 8 - ((col - 1) `mod` 8))
                else if isSpaceByte c
                  then skipSpace (i + 1) line (col + 1)
                else go i line col

    skipLineComment !i !line !col
      | i >= len = [Tok TEOF line col col]
      | at i == 10 = go (i + 1) (line + 1) 1
      | otherwise =
          let !c = at i
              !col' = if (c .&. 0xc0) /= 0x80 then col + 1 else col
           in skipLineComment (i + 1) line col'

    skipBlockComment :: Int -> Int -> Int -> Int -> [Tok]
    skipBlockComment !depth !i !line !col
      | i >= len = [Tok (TLexErr "unterminated block comment") line col col]
      | at i == 10 = skipBlockComment depth (i + 1) (line + 1) 1
      | at i == 123 && i + 1 < len && at (i + 1) == 45 =
          skipBlockComment (depth + 1) (i + 2) line (col + 2)
      | at i == 45 && i + 1 < len && at (i + 1) == 125 =
          if depth == 1
            then go (i + 2) line (col + 2)
            else skipBlockComment (depth - 1) (i + 2) line (col + 2)
      | otherwise =
          let !c = at i
              !col' = if (c .&. 0xc0) /= 0x80 then col + 1 else col
           in skipBlockComment depth (i + 1) line col'

    lexTok !i !line !col !c
      -- Delimiters (single char, never combined with opLetter)
      | c == 40 = Tok (TSym SParenL) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 41 = Tok (TSym SParenR) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 123 = Tok (TSym SBraceL) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 125 = Tok (TSym SBraceR) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 91 = Tok (TSym SBrackL) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 93 = Tok (TSym SBrackR) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 44 = Tok (TSym SComma) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 59 = Tok (TSym SSemi) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 92 = Tok (TSym SBackslash) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 64 = Tok (TSym SAt) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 47 = -- '/'
          if i + 1 < len && isOpLetter (at (i + 1))
            then lexOp i line col
            else Tok (TSym SSlash) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 46 = -- '.' or '..'
          if i + 1 < len && at (i + 1) == 46
            then
              if i + 2 < len && isOpLetter (at (i + 2))
                then lexOp i line col
                else Tok (TSym SDotDot) line col (col + 2) : go (i + 2) line (col + 2)
            else
              if i + 1 < len && isOpLetter (at (i + 1))
                then lexOp i line col
                else Tok (TSym SDot) line col (col + 1) : go (i + 1) line (col + 1)
      | c == 33 = -- '!' or '!='
          if i + 1 < len && at (i + 1) == 61 && not (i + 2 < len && isOpLetter (at (i + 2)))
            then Tok (TSym SBangEq) line col (col + 2) : go (i + 2) line (col + 2)
            else
              if i + 1 < len && isOpLetter (at (i + 1))
                then lexOp i line col
                else Tok (TSym SBang) line col (col + 1) : go (i + 1) line (col + 1)
      | isIdentStart c = lexIdent i line col
      | isDigitByte c = lexNumber i line col
      | c == 34 = lexString (i + 1) line col (col + 1) [] -- '"'
      | c == 39 = lexQuote i line col -- '\''
      | isOpLetter c = lexOp i line col
      | otherwise = [Tok (TLexErr ("unexpected character " ++ show (chr (fromIntegral c)))) line col (col + 1)]

    lexIdent !i0 !line !col =
      let !i1 = scanIdent (i0 + 1)
          !seg = B.take (i1 - i0) (B.drop i0 bs)
          !ec = col + (i1 - i0)
          !kind = case lookupKw seg of
            Just kw -> TKw kw
            Nothing ->
              let !s = BC.unpack seg
               in if at i0 >= 65 && at i0 <= 90 then TUpper s else TIdent s
       in Tok kind line col ec : go i1 line ec

    scanIdent !i
      | i < len && isIdentCont (at i) = scanIdent (i + 1)
      | otherwise = i

    lexOp !i0 !line !col =
      let !i1 = scanOp (i0 + 1)
          !seg = B.take (i1 - i0) (B.drop i0 bs)
          !ec = col + (i1 - i0)
       in Tok (TSym (classifyOp seg)) line col ec : go i1 line ec

    scanOp !i
      | i < len && isOpLetter (at i) = scanOp (i + 1)
      | otherwise = i

    -- Either a character literal 'a' / '\n' or an effect variable 'e.
    lexQuote !i0 !line !col
      | i0 + 1 >= len = [Tok (TLexErr "unterminated character literal") line col (col + 1)]
      | at (i0 + 1) == 92 = lexCharLit (i0 + 1) line col -- '\...'
      | i0 + 2 < len && at (i0 + 2) == 39 && at (i0 + 1) /= 39 && at (i0 + 1) /= 10 =
          let !ch = at (i0 + 1)
           in if ch < 128
                then Tok (TChar ch) line col (col + 3) : go (i0 + 3) line (col + 3)
                else [Tok (TLexErr "a character literal must be ASCII; use a string") line col (col + 3)]
      | isIdentCont (at (i0 + 1)) =
          let !i1 = scanIdent (i0 + 1)
              !s = BC.unpack (B.take (i1 - i0) (B.drop i0 bs))
              !ec = col + (i1 - i0)
           in Tok (TEffVar s) line col ec : go i1 line ec
      | otherwise = [Tok (TLexErr "bad character or effect variable") line col (col + 1)]

    lexCharLit !i !line !col0 =
      case parseEscape i of
        Left msg -> [Tok (TLexErr msg) line col0 (col0 + 1)]
        Right (cp, i1)
          | i1 < len && at i1 == 39 ->
              if cp < 128
                then
                  let !ec = col0 + (i1 - i) + 2
                   in Tok (TChar (fromIntegral cp)) line col0 ec : go (i1 + 1) line ec
                else [Tok (TLexErr "a character literal must be ASCII; use a string") line col0 (col0 + 1)]
          | otherwise -> [Tok (TLexErr "unterminated character literal") line col0 (col0 + 1)]

    lexString !i !line !col0 !col !acc
      | i >= len = [Tok (TLexErr "unterminated string literal") line col0 col]
      | otherwise =
          let !c = at i
           in if c == 34 -- '"'
                then Tok (TStr (reverse acc)) line col0 (col + 1) : go (i + 1) line (col + 1)
                else if c == 10
                  then [Tok (TLexErr "newline in string literal") line col (col + 1)]
                else if c == 92 -- '\\'
                  then
                    if i + 1 < len && at (i + 1) == 38 -- '\&' empty escape
                      then lexString (i + 2) line col0 (col + 2) acc
                    else if i + 1 < len && isSpaceByte (at (i + 1)) -- string gap \ ... \
                      then skipStrGap (i + 1) line col0 (col + 1) acc
                    else case parseEscape i of
                      Left msg -> [Tok (TLexErr msg) line col (col + 1)]
                      Right (cp, i1) ->
                        let !bsUtf8 = utf8Bytes cp
                         in lexString i1 line col0 (col + (i1 - i)) (reverse bsUtf8 ++ acc)
                else
                  let !col' = if (c .&. 0xc0) /= 0x80 then col + 1 else col
                   in lexString (i + 1) line col0 col' (c : acc)

    skipStrGap !i !line !col0 !col !acc
      | i >= len = [Tok (TLexErr "unterminated string gap") line col0 col]
      | at i == 92 = lexString (i + 1) line col0 (col + 1) acc
      | at i == 10 = skipStrGap (i + 1) (line + 1) col0 1 acc
      | isSpaceByte (at i) = skipStrGap (i + 1) line col0 (col + 1) acc
      | otherwise = [Tok (TLexErr "bad character in string gap") line col (col + 1)]

    -- Parse a Haskell escape sequence starting at '\\' (index i). Returns (codepoint, nextIndex).
    parseEscape !i
      | i + 1 >= len = Left "unterminated escape"
      | otherwise = case at (i + 1) of
          110 -> Right (10, i + 2) -- \n
          114 -> Right (13, i + 2) -- \r
          116 -> Right (9, i + 2) -- \t
          92 -> Right (92, i + 2) -- \\
          34 -> Right (34, i + 2) -- \"
          39 -> Right (39, i + 2) -- \'
          97 -> Right (7, i + 2) -- \a
          98 -> Right (8, i + 2) -- \b
          102 -> Right (12, i + 2) -- \f
          118 -> Right (11, i + 2) -- \v
          120 -> scanEscNum 16 isHexByte (i + 2) -- \x...
          111 -> scanEscNum 8 isOctByte (i + 2) -- \o...
          c | isDigitByte c -> scanEscNum 10 isDigitByte (i + 1) -- \123
          _ -> Left "unknown escape sequence"

    scanEscNum :: Int -> (Word8 -> Bool) -> Int -> Either String (Int, Int)
    scanEscNum !base !predB !i0 = goN i0 0 (0 :: Int)
      where
        goN !i !acc !cnt
          | i < len && predB (at i) = goN (i + 1) (acc * base + fromIntegral (hexVal (at i))) (cnt + 1)
          | cnt > 0 = Right (acc, i)
          | otherwise = Left "empty numeric escape"

    utf8Bytes :: Int -> [Word8]
    utf8Bytes n
      | n < 0x80 = [fromIntegral n]
      | n < 0x800 = [fromIntegral (0xC0 + n `div` 64), fromIntegral (0x80 + n `mod` 64)]
      | n < 0x10000 =
          [ fromIntegral (0xE0 + n `div` 4096)
          , fromIntegral (0x80 + (n `div` 64) `mod` 64)
          , fromIntegral (0x80 + n `mod` 64)
          ]
      | otherwise =
          [ fromIntegral (0xF0 + n `div` 262144)
          , fromIntegral (0x80 + (n `div` 4096) `mod` 64)
          , fromIntegral (0x80 + (n `div` 64) `mod` 64)
          , fromIntegral (0x80 + n `mod` 64)
          ]

    lexNumber !i0 !line !col =
      if at i0 == 48 && i0 + 1 < len && at (i0 + 1) == 120 && i0 + 2 < len && isHexByte (at (i0 + 2))
        then
          let !(val, _, i1) = scanDigits 16 isHexByte (i0 + 2) 0 0
           in finishInt i0 i1 val line col
        else
          let !(val, _, i1) = scanDigits 10 isDigitByte i0 0 0
              !hasFrac = i1 + 1 < len && at i1 == 46 && isDigitByte (at (i1 + 1))
              !(fracVal, fracDigits, i2) =
                if hasFrac
                  then scanDigits 10 isDigitByte (i1 + 1) 0 0
                  else (0, 0, i1)
              !(hasExp, expVal, i3) = scanExp i2
           in if hasFrac || hasExp
                then
                  if i3 < len && isAlphaNumByte (at i3)
                    then [Tok (TLexErr "unexpected character after float literal") line (col + (i3 - i0)) (col + (i3 - i0) + 1)]
                    else
                      let !m = val * (10 ^ fracDigits) + fracVal
                          !e = expVal - fromIntegral fracDigits
                          !ec = col + (i3 - i0)
                       in Tok (TFloatLit m e) line col ec : go i3 line ec
                else finishInt i0 i1 val line col

    scanExp !i
      | i < len && (at i == 101 || at i == 69) =
          let !(neg, j) =
                if i + 1 < len && at (i + 1) == 45
                  then (True, i + 2)
                  else if i + 1 < len && at (i + 1) == 43
                    then (False, i + 2)
                    else (False, i + 1)
           in if j < len && isDigitByte (at j)
                then
                  let !(ev, _, k) = scanDigits 10 isDigitByte j 0 0
                   in (True, if neg then negate ev else ev, k)
                else (False, 0, i)
      | otherwise = (False, 0, i)

    finishInt !i0 !i1 !val !line !col =
      if i1 < len && isAlphaByte (at i1)
        then
          let !i2 = scanAlphaNum i1
              !suf = B.take (i2 - i1) (B.drop i1 bs)
              !ec = col + (i2 - i0)
           in case lookupIntTyBS suf of
                Just it -> Tok (TIntLit val (Just it)) line col ec : go i2 line ec
                Nothing -> [Tok (TLexErr ("unexpected suffix " ++ BC.unpack suf)) line (col + (i1 - i0)) ec]
        else
          let !ec = col + (i1 - i0)
           in Tok (TIntLit val Nothing) line col ec : go i1 line ec

    isAlphaNumByte !w = isAlphaByte w || isDigitByte w

    scanAlphaNum !i
      | i < len && isAlphaNumByte (at i) = scanAlphaNum (i + 1)
      | otherwise = i

    scanDigits :: Integer -> (Word8 -> Bool) -> Int -> Integer -> Int -> (Integer, Int, Int)
    scanDigits !base !predB !i !acc !cnt
      | i < len && predB (at i) = scanDigits base predB (i + 1) (acc * base + hexVal (at i)) (cnt + 1)
      | i + 1 < len && at i == 95 && predB (at (i + 1)) = scanDigits base predB (i + 1) acc cnt
      | otherwise = (acc, cnt, i)

-- Parser Monad ------------------------------------------------------------------------------

newtype P a = P {unP :: FilePath -> [Tok] -> Either String (a, [Tok])}

instance Functor P where
  {-# INLINE fmap #-}
  fmap f (P p) = P $ \fp ts -> case p fp ts of
    Left e -> Left e
    Right (a, ts') -> Right (f a, ts')

instance Applicative P where
  {-# INLINE pure #-}
  pure a = P $ \_ ts -> Right (a, ts)
  {-# INLINE (<*>) #-}
  P pf <*> P pa = P $ \fp ts -> case pf fp ts of
    Left e -> Left e
    Right (f, ts1) -> case pa fp ts1 of
      Left e -> Left e
      Right (a, ts2) -> Right (f a, ts2)

instance Monad P where
  {-# INLINE (>>=) #-}
  P pa >>= f = P $ \fp ts -> case pa fp ts of
    Left e -> Left e
    Right (a, ts1) -> unP (f a) fp ts1

runP :: FilePath -> [Tok] -> P a -> Either String a
runP fp ts (P p) = fst <$> p fp ts

{-# INLINE failAt #-}
failAt :: String -> P a
failAt msg = P $ \fp ts -> case ts of
  Tok (TLexErr lm) l c _ : _ -> Left (fp ++ ":" ++ show l ++ ":" ++ show c ++ ": parse error: " ++ lm)
  Tok _ l c _ : _ -> Left (fp ++ ":" ++ show l ++ ":" ++ show c ++ ": parse error: " ++ msg)
  [] -> Left (fp ++ ":1:1: parse error: " ++ msg)

{-# INLINE peek #-}
peek :: P Tok
peek = P $ \_ ts -> case ts of
  t : _ -> Right (t, ts)
  [] -> Right (Tok TEOF 1 1 1, [])

{-# INLINE peek2 #-}
peek2 :: P (Tok, Tok)
peek2 = P $ \_ ts -> case ts of
  t1 : t2 : _ -> Right ((t1, t2), ts)
  [t1] -> Right ((t1, Tok TEOF (tokLine t1) (tokEndCol t1) (tokEndCol t1)), ts)
  [] -> Right ((Tok TEOF 1 1 1, Tok TEOF 1 1 1), [])

{-# INLINE peek3 #-}
peek3 :: P (Tok, Tok, Tok)
peek3 = P $ \_ ts -> case ts of
  t1 : t2 : t3 : _ -> Right ((t1, t2, t3), ts)
  [t1, t2] -> Right ((t1, t2, Tok TEOF (tokLine t2) (tokEndCol t2) (tokEndCol t2)), ts)
  [t1] -> let e = Tok TEOF (tokLine t1) (tokEndCol t1) (tokEndCol t1) in Right ((t1, e, e), ts)
  [] -> let e = Tok TEOF 1 1 1 in Right ((e, e, e), [])

{-# INLINE advance #-}
advance :: P Tok
advance = P $ \fp ts -> case ts of
  Tok (TLexErr lm) l c _ : _ -> Left (fp ++ ":" ++ show l ++ ":" ++ show c ++ ": parse error: " ++ lm)
  t : rest -> Right (t, rest)
  [] -> Left (fp ++ ":1:1: parse error: unexpected end of input")

{-# INLINE getPos #-}
getPos :: P Pos
getPos = P $ \fp ts -> case ts of
  Tok _ l c _ : _ -> Right ((fp, l, c), ts)
  [] -> Right ((fp, 1, 1), [])

{-# INLINE expectEof #-}
expectEof :: P ()
expectEof = do
  t <- peek
  case tokKind t of
    TEOF -> pure ()
    TLexErr lm -> failAt lm
    _ -> failAt ("unexpected " ++ showTok (tokKind t))

{-# INLINE expectKw #-}
expectKw :: Kw -> P ()
expectKw kw = do
  t <- peek
  case tokKind t of
    TKw k | k == kw -> () <$ advance
    _ -> failAt ("expecting keyword " ++ show kw)

{-# INLINE expectSym #-}
expectSym :: Sym -> P ()
expectSym sym = do
  t <- peek
  case tokKind t of
    TSym s | s == sym -> () <$ advance
    _ -> failAt ("expecting " ++ showSym sym)

{-# INLINE optSym #-}
optSym :: Sym -> P Bool
optSym sym = do
  t <- peek
  case tokKind t of
    TSym s | s == sym -> True <$ advance
    _ -> pure False

{-# INLINE optKw #-}
optKw :: Kw -> P Bool
optKw kw = do
  t <- peek
  case tokKind t of
    TKw k | k == kw -> True <$ advance
    _ -> pure False

{-# INLINE lower #-}
lower :: P String
lower = do
  t <- peek
  case tokKind t of
    TIdent s -> s <$ advance
    _ -> failAt "expecting lowercase identifier"

{-# INLINE upper #-}
upper :: P String
upper = do
  t <- peek
  case tokKind t of
    TUpper s -> s <$ advance
    _ -> failAt "expecting uppercase identifier"

parens, braces, brackets :: P a -> P a
parens p = expectSym SParenL *> p <* expectSym SParenR
braces p = expectSym SBraceL *> p <* expectSym SBraceR
brackets p = (optSym SBrackT >>= \tight -> unless tight (expectSym SBrackL)) *> p <* expectSym SBrackR

sepBy1 :: P a -> Sym -> P [a]
sepBy1 p sep = do
  x <- p
  xs <- go
  pure (x : xs)
  where
    go = do
      ok <- optSym sep
      if ok then (:) <$> p <*> go else pure []

sepBy :: P a -> Sym -> Sym -> P [a]
sepBy p sep close = do
  t <- peek
  if tokKind t == TSym close
    then pure []
    else sepBy1 p sep

-- | A declaration's fields, each followed by @,@ or @;@ (optional after the last).
declFields :: P a -> P [a]
declFields p = braces go
  where
    go = do
      t <- peek
      if tokKind t == TSym SBraceR
        then pure []
        else do
          x <- p
          comma <- optSym SComma
          ok <- if comma then pure True else optSym SSemi
          if ok then (x :) <$> go else pure [x]

showTok :: TokKind -> String
showTok (TIdent s) = show s
showTok (TUpper s) = show s
showTok (TKw k) = show k
showTok (TEffVar s) = s
showTok (TIntLit n _) = show n
showTok (TFloatLit _ _) = "float"
showTok (TChar c) = show (chr (fromIntegral c))
showTok (TStr _) = "string"
showTok (TSym s) = showSym s
showTok (TLexErr s) = s
showTok TEOF = "end of input"

showSym :: Sym -> String
showSym SParenL = "("
showSym SParenR = ")"
showSym SBraceL = "{"
showSym SBraceR = "}"
showSym SBrackL = "["
showSym SBrackT = "["
showSym SBrackR = "]"
showSym SComma = ","
showSym SSemi = ";"
showSym SColon = ":"
showSym SCons = "::"
showSym SDot = "."
showSym SDotDot = ".."
showSym SBackslash = "\\"
showSym SBar = "|"
showSym SEq = "="
showSym SEqEq = "=="
showSym SBangEq = "!="
showSym SLt = "<"
showSym SLtEq = "<="
showSym SGt = ">"
showSym SGtEq = ">="
showSym SArrow = "->"
showSym SFatArrow = "=>"
showSym SAssign = ":="
showSym SAmp = "&"
showSym SAmpAmp = "&&"
showSym SBarBar = "||"
showSym SBang = "!"
showSym SAt = "@"
showSym SPlus = "+"
showSym SPlusWrap = "+%"
showSym SPlusSat = "+|"
showSym SPlusOpt = "+?"
showSym SMinus = "-"
showSym SMinusWrap = "-%"
showSym SMinusSat = "-|"
showSym SMinusOpt = "-?"
showSym SStar = "*"
showSym SStarWrap = "*%"
showSym SStarSat = "*|"
showSym SStarOpt = "*?"
showSym SSlash = "/"
showSym SPercent = "%"
showSym (SOther s) = s

-- | A hole for inference.
hole :: Ty
hole = TMeta (-1)

isTight :: Tok -> Tok -> Bool
isTight t1 t2 = tokLine t1 == tokLine t2 && tokEndCol t1 == tokCol t2

-- | A @[@ right after a name starts type arguments (@f[i64]@, 'SBrackT'); any other starts a
-- list, so @f [1, 2]@ passes one.
tightBrackets :: [Tok] -> [Tok]
tightBrackets (a : b : ts)
  | TSym SBrackL <- tokKind b, isName (tokKind a), isTight a b = a : tightBrackets (b {tokKind = TSym SBrackT} : ts)
  | otherwise = a : tightBrackets (b : ts)
  where
    isName k = case k of TIdent _ -> True; TUpper _ -> True; _ -> False
tightBrackets ts = ts

-- | Does the current token stream begin with a qualified or unqualified Upper name?
startsQualUpper :: P Bool
startsQualUpper = do
  (t1, t2, t3) <- peek3
  pure $ case (tokKind t1, tokKind t2, tokKind t3) of
    (TUpper _, _, _) -> True
    (TIdent _, TSym SDot, TUpper _) -> True
    _ -> False

qualUpper :: P String
qualUpper = fst <$> conName

-- | A constructor/type/effect name (maybe qualified: @uart.Status@), and whether the next token
-- follows with no space.
conName :: P (String, Bool)
conName = do
  (t1, t2, t3) <- peek3
  case (tokKind t1, tokKind t2, tokKind t3) of
    (TUpper n, _, _) -> do
      t <- advance
      nxt <- peek
      pure (n, isTight t nxt)
    (TIdent q, TSym SDot, TUpper n) -> do
      _ <- advance
      _ <- advance
      t <- advance
      nxt <- peek
      pure (q ++ "." ++ n, isTight t nxt)
    _ -> failAt "expecting uppercase name"

-- Declarations ------------------------------------------------------------------------------

startsDecl :: P Bool
startsDecl = do
  t <- peek
  pure $ case tokKind t of
    TKw KwPrivate -> True
    TKw KwData -> True
    TKw KwLinear -> True
    TKw KwCodata -> True
    TKw KwEffect -> True
    TKw KwBitdata -> True
    TKw KwCell -> True
    TKw KwDef -> True
    TIdent "queue" -> True
    TIdent "task" -> True
    TIdent "type" -> True
    TIdent "record" -> True
    _ -> False

moduleP :: P Module
moduleP = do
  imports <- manyImports
  decls <- manyModDecls
  hasMain <- optKw KwMain
  main <- if hasMain then expectSym SEq >> Just <$> expr else pure Nothing
  pure (Module imports [(p, d) | Left (p, (d, _)) <- decls] main (concat [ss | Left (_, (_, ss)) <- decls]) [t | Right t <- decls])
  where
    manyImports = do
      t <- peek
      case tokKind t of
        TKw KwImport -> do
          pos <- getPos
          _ <- advance
          name <- sepBy1 lower SDot
          hasAs <- optKw KwAs
          q <- if hasAs then lower else pure (last name)
          rest <- manyImports
          pure ((foldr1 (\a b -> a ++ "." ++ b) name, q, pos) : rest)
        _ -> pure []
    manyModDecls = do
      ok <- startsDecl
      (t1, t2) <- peek2
      case (tokKind t1, tokKind t2) of
        -- test "name" = e
        (TIdent "test", TStr name) -> do
          pos <- getPos
          _ <- advance >> advance
          expectSym SEq
          e <- expr
          (Right (T.unpack (TE.decodeUtf8Lenient (B.pack name)), pos, e) :) <$> manyModDecls
        _ | ok -> do
          priv <- optKw KwPrivate
          d <- decl
          (Left (priv, d) :) <$> manyModDecls
        _ -> pure []

decl :: P (Decl, [(String, Pos)])
decl = do
  t <- peek
  case tokKind t of
    TKw KwLinear -> do
      (_, t2) <- peek2
      case tokKind t2 of
        TIdent "record" -> advance >> recordDecl True
        _ -> dataDecl
    TKw KwData -> dataDecl
    TIdent "record" -> recordDecl False
    TKw KwCodata -> codataDecl
    TKw KwEffect -> effectDecl
    TKw KwBitdata -> bitdataDecl
    TKw KwCell -> cellDecl
    TIdent "queue" -> queueDecl
    TIdent "task" -> taskDecl
    TIdent "type" -> rangeDecl
    TKw KwDef -> defDecl
    _ -> failAt ("expecting declaration, got " ++ showTok (tokKind t))
  where
    site p = do
      pos <- getPos
      n <- p
      pure (n, (n, pos))
    intTy = do
      n <- lower
      case lookupIntTy n of
        Just it -> pure it
        Nothing -> failAt ("expecting integer type, got " ++ n)
    natural = do
      t <- peek
      case tokKind t of
        TIntLit v _ -> v <$ advance
        _ -> failAt "expected a number"
    intBound = do
      neg <- optSym SMinus
      v <- natural
      pure (if neg then negate v else v)
    bitdataDecl = do
      expectKw KwBitdata
      (name, s) <- site upper
      expectSym SColon
      it <- intTy
      fs <- declFields bitField
      pure (Bitdata name it fs, [s])
    bitField = do
      f <- lower
      expectSym SAt
      lo <- fromInteger <$> natural
      hasRange <- optSym SDotDot
      hi <- if hasRange then fromInteger <$> natural else pure lo
      pure (f, lo, hi - lo + 1)
    cellDecl = do
      expectKw KwCell
      (name, s) <- site lower
      expectSym SColon
      t <- peek
      (it, len) <- case tokKind t of
        TSym SBrackL -> brackets ((,) <$> intTy <* expectSym SSemi <*> (Just <$> natural))
        _ -> (,Nothing) <$> intTy
      hasInit <- optSym SEq
      v <- if hasInit then natural else pure 0
      pure (Cell name it len v, [s])
    queueDecl = do
      _ <- advance -- "queue"
      (name, s) <- site lower
      expectSym SColon
      (d, n) <- brackets ((,) <$> qualUpper <* expectSym SSemi <*> natural)
      pure (Queue name d n, [s])
    -- task t priority 2 on irq 10
    taskDecl = do
      _ <- advance -- "task"
      (name, s) <- site lower
      mapM_ word ["priority"]
      p <- natural
      mapM_ word ["on", "irq"]
      m <- natural
      pure (Task name p m, [s])
    word w = do
      t <- peek
      case tokKind t of
        TIdent x | x == w -> () <$ advance
        k -> failAt ("expecting " ++ w ++ ", got " ++ showTok k)
    rangeDecl = do
      _ <- advance -- "type"
      (name, s) <- site upper
      expectSym SEq
      it <- intTy
      expectKw KwIn
      lo <- intBound
      expectSym SDotDot
      hi <- intBound
      pure (RangeType name it lo hi, [s])
    dataDecl = do
      lin <- optKw KwLinear
      expectKw KwData
      (name, s) <- site upper
      ps <- manyLower
      expectSym SEq
      cs <- sepBy1 ctor SBar
      pure (Data lin name ps [c | (c, _) <- cs], s : map snd cs)
    recordDecl lin = do
      _ <- advance -- "record"
      (name, s) <- site upper
      ps <- manyLower
      fs <- declFields ((,) <$> lower <* expectSym SColon <*> ty)
      pure (Record lin name ps fs, [s])
    manyLower = do
      t <- peek
      case tokKind t of
        TIdent s -> (s :) <$> (advance >> manyLower)
        _ -> pure []
    ctor = do
      (c, s) <- site upper
      t <- peek
      fs <- case tokKind t of
        TSym SParenL -> parens (sepBy ty SComma SParenR)
        _ -> pure []
      pure ((c, fs), s)
    codataDecl = do
      expectKw KwCodata
      (name, s) <- site upper
      ps <- manyLower
      os <- declFields ((,) <$> site lower <* expectSym SColon <*> ty)
      pure (Codata name ps [(o, t) | ((o, _), t) <- os], s : [o | ((_, o), _) <- os])
    effectDecl = do
      expectKw KwEffect
      (name, s) <- site upper
      ops <- declFields ((,,) <$> site lower <* expectSym SColon <*> ty <* expectSym SFatArrow <*> ty)
      pure (Effect name [(o, a, b) | ((o, _), a, b) <- ops], s : [o | ((_, o), _, _) <- ops])
    defDecl = do
      expectKw KwDef
      (name, s) <- site lower
      expectSym SColon
      t <- ty
      expectSym SEq
      e <- expr
      pure (Def name t e, [s])

-- Patterns ----------------------------------------------------------------------------------

data Pat = PVar String | PCon String [Pat] | PPair Pat Pat

patternP :: P Pat
patternP = do
  p <- patternAtom
  more <- optSym SCons
  if more then (\q -> PCon "Cons" [p, q]) <$> patternP else pure p

patternAtom :: P Pat
patternAtom = do
  isQU <- startsQualUpper
  if isQU
    then do
      (c, tight) <- conName
      t <- peek
      case tokKind t of
        TSym SParenL
          | tight -> PCon c <$> parens (sepBy patternP SComma SParenR)
          | otherwise -> failAt ("write " ++ c ++ "(…) with no space: a constructor's fields follow its name")
        _ -> pure (PCon c [])
    else do
      t <- peek
      case tokKind t of
        TIdent x -> PVar x <$ advance
        TSym SParenL -> parens rest
        TSym SBrackL -> foldr (\a b -> PCon "Cons" [a, b]) (PCon "Nil" []) <$> brackets (sepBy patternP SComma SBrackR)
        _ -> failAt "expecting pattern"
  where
    rest = do
      p <- patternP
      hasComma <- optSym SComma
      if hasComma then PPair p <$> rest else pure p

-- | Nested patterns to the core's flat cases (Wadler's match, one column at a time). All the
-- rows stay together: a column with constructors becomes one case, and each constructor's branch
-- gets, in order, the rows that name it and the rows with a variable there. Splitting the rows
-- into runs instead would copy what follows a run into each of its branches, doubling the code
-- with every run.
--
-- The first argument is the pattern of the constructor being matched, for the error when every
-- row that is left has a guard.
match :: String -> [String] -> [([Pat], Arm)] -> P Term
match inside [] rows = case rows of
  (_, (Nothing, e)) : _ -> pure e
  (_, (Just g, e)) : rest@(_ : _) -> If g e <$> match inside [] rest
  _ : _
    | null inside -> failAt "the last alternatives all have guards, and those can be false; add _ -> …"
    | otherwise -> failAt (takeWhile (/= '(') inside ++ " is only matched with a guard; add " ++ inside ++ " -> …")
  [] -> failAt "empty case"
match inside (u : us) rows
  | null rows = failAt "empty case"
  | null cons && null pairs = match inside us (concatMap (row (const Nothing) 0) rows)
  | null cons =
      let (a, b) = (u ++ "_0", u ++ "_1")
          pair p = case p of PPair q r -> Just [q, r]; _ -> Nothing
       in LetPair a b (Var u) <$> match inside (a : b : us) (concatMap (row pair 2) rows)
  | otherwise = do
      alts <- mapM alt (nub (map fst cons))
      rest <- if null vars then pure [] else (\e -> [("_", [], e)]) <$> match inside (u : us) vars
      pure (Case (Var u) (alts ++ rest))
  where
    cons = [(c, length qs) | (PCon c qs : _, _) <- rows]
    pairs = [() | (PPair _ _ : _, _) <- rows]
    vars = [r | r@(PVar _ : _, _) <- rows]
    alt c
      | any (/= n) [m | (c', m) <- cons, c' == c] = failAt (c ++ ": patterns with different numbers of fields")
      | otherwise = (c,fields,) <$> match (if n == 0 then c else c ++ "(…)") (fields ++ us) (concatMap (row fieldsOf n) rows)
      where
        n = fromMaybe 0 (lookup c cons)
        fields = [u ++ "_" ++ show j | j <- [0 .. n - 1]]
        fieldsOf p = case p of PCon c' qs | c' == c -> Just qs; _ -> Nothing
    -- A row without its first pattern: the patterns of the parts it takes apart, n wildcards
    -- for a variable, or no row if it can't match.
    row parts n r = case r of
      (PVar x : ps, arm) -> [(replicate n (PVar "_") ++ ps, bindArm x u arm)]
      (p : ps, e) | Just qs <- parts p -> [(qs ++ ps, e)]
      _ -> []

-- | An alternative's guard, if any, and its body.
type Arm = (Maybe Term, Term)

-- | Bind a pattern's name to the variable that holds its value. A guard gets only the names it
-- uses: a linear value bound there and not used would be dropped.
bindArm :: String -> String -> Arm -> Arm
bindArm "_" _ arm = arm
bindArm x u (g, e) = (inGuard <$> g, Let x (Var u) e)
  where
    inGuard t = if x `S.member` freeVars t then Let x (Var u) t else t

-- Types -------------------------------------------------------------------------------------

ty :: P Ty
ty = do
  t <- peek
  case tokKind t of
    TKw KwForall -> do
      _ <- advance
      bs <- many1Binder
      expectSym SDot
      TForall [v | Left v <- bs] [e | Right e <- bs] <$> ty
    _ -> arrowTy
  where
    many1Binder = (:) <$> binder <*> manyBinders
    manyBinders = do
      t <- peek
      case tokKind t of
        TEffVar _ -> (:) <$> binder <*> manyBinders
        TIdent _ -> (:) <$> binder <*> manyBinders
        TSym SParenL -> (:) <$> binder <*> manyBinders
        _ -> pure []
    binder = do
      t <- peek
      case tokKind t of
        TEffVar e -> Right e <$ advance
        TIdent v -> Left (v, Lin) <$ advance
        TSym SParenL -> parens $ do
          v <- lower
          expectSym SColon
          k <- do
            kt <- peek
            case tokKind kt of
              TKw KwFree -> Free <$ advance
              TKw KwLin -> Lin <$ advance
              _ -> failAt "expecting Free or Lin"
          pure (Left (v, k))
        _ -> failAt "expecting type or effect binder"

arrowTy :: P Ty
arrowTy = do
  p <- paramTy
  (t1, t2) <- peek2
  case (tokKind t1, tokKind t2) of
    (TSym SArrow, _) -> do
      _ <- advance
      e <- optEffRow
      TFun p e <$> arrowTy
    (TSym SMinus, TIdent "o") | isTight t1 t2 -> do
      _ <- advance
      _ <- advance
      e <- optEffRow
      TLFun p e <$> arrowTy
    _ -> pure p
  where
    optEffRow = do
      t <- peek
      case tokKind t of
        TSym SBraceL -> S.fromList <$> braces (sepBy effItem SComma SBraceR)
        _ -> pure S.empty
    effItem = do
      t <- peek
      case tokKind t of
        TEffVar e -> e <$ advance
        TSym SBang -> advance >> ('!' :) <$> qualUpper
        _ -> qualUpper

paramTy :: P Ty
paramTy = do
  hasAmp <- optSym SAmp
  if hasAmp
    then do
      hasMut <- optKw KwMut
      if hasMut then TMut <$> appTy else TRef <$> appTy
    else appTy

appTy :: P Ty
appTy = do
  t <- peek
  case tokKind t of
    TKw KwTBox -> advance >> TBox <$> atomTy
    _ -> do
      isQU <- startsQualUpper
      if isQU
        then TData <$> qualUpper <*> manyAtomTy
        else atomTy
  where
    manyAtomTy = do
      ok <- startsAtomTy
      if ok then (:) <$> atomTy <*> manyAtomTy else pure []

startsAtomTy :: P Bool
startsAtomTy = do
  t <- peek
  pure $ case tokKind t of
    TKw KwBool -> True
    TKw KwUnit -> True
    TUpper _ -> True
    TIdent _ -> True
    TSym SParenL -> True
    _ -> False

atomTy :: P Ty
atomTy = do
  t <- peek
  case tokKind t of
    TKw KwBool -> TBool <$ advance
    TKw KwUnit -> TUnit <$ advance
    TSym SParenL -> parens tuple
    _ -> do
      isQU <- startsQualUpper
      if isQU
        then (`TData` []) <$> qualUpper
        else case tokKind t of
          TIdent n -> named n <$ advance
          _ -> failAt ("expecting type, got " ++ showTok (tokKind t))
  where
    tuple = do
      a <- ty
      hasComma <- optSym SComma
      if hasComma then TPair a <$> tuple else pure a
    named "f64" = TFloat
    named n = maybe (TVar n) TInt (lookupIntTy n)

-- Expressions -------------------------------------------------------------------------------

-- | Sequencing binds loosest: @a; b; c@.
expr :: P Term
expr = foldr1 Seq <$> sepBy1 opExpr SSemi

located :: P Term -> P Term
located p = do
  pos <- getPos
  At pos <$> p

opExpr :: P Term
opExpr = located $ do
  (t1, t2) <- peek2
  case (tokKind t1, tokKind t2) of
    (TSym SBackslash, _) -> lambda
    (TKw KwLet, _) -> letE
    (TKw KwVar, _) -> varE
    (TKw KwIf, _) -> ifE
    (TKw KwHandle, _) -> handleE
    (TIdent x, TSym SAssign) -> advance >> advance >> Assign x <$> opExpr
    (TIdent "lock", TIdent c) -> advance >> advance >> expectKw KwIn >> Lock c <$> expr
    _ -> orE
  where
    lambda = do
      _ <- advance -- '\'
      ps <- many1Param
      expectSym SDot
      body <- expr
      pure (foldr (\(x, t) b -> Lam x t b) body ps)
    many1Param = (:) <$> param <*> manyParams
    manyParams = do
      t <- peek
      case tokKind t of
        TIdent _ -> (:) <$> param <*> manyParams
        TSym SAmp -> (:) <$> param <*> manyParams
        TSym SParenL -> (:) <$> param <*> manyParams
        _ -> pure []
    param = do
      t <- peek
      case tokKind t of
        TIdent x -> (x, hole) <$ advance
        TSym SAmp -> do
          _ <- advance
          (x, mk) <- refName
          pure (x, mk hole)
        TSym SParenL -> parens $ do
          hasAmp <- optSym SAmp
          (x, mk) <- if hasAmp then refName else (,id) <$> lower
          expectSym SColon
          tp <- ty
          pure (x, mk tp)
        _ -> failAt "expecting lambda parameter"
    refName = do
      hasMut <- optKw KwMut
      if hasMut then (,TMut) <$> lower else (,TRef) <$> lower
    letE = do
      _ <- advance -- "let"
      p <- patternP
      expectSym SEq
      e <- expr
      expectKw KwIn
      body <- expr
      case p of
        PVar x -> pure (Let x e body)
        _ | Just t <- letTuple p e body -> pure t
          -- The name tells Keel.Check that a constructor missing here is a let's.
          | otherwise -> Let "let%" e <$> match "" ["let%"] [([p], (Nothing, body))]
    -- let (a, b, c) = e: right-nested pairs, matching tuple expressions and types.
    letTuple (PPair (PVar x) (PVar y)) e b = Just (LetPair x y e b)
    letTuple (PPair (PVar x) q) e b = LetPair x "tup%" e <$> letTuple q (Var "tup%") b
    letTuple _ _ _ = Nothing
    varE = do
      _ <- advance -- "var"
      x <- lower
      expectSym SEq
      e <- expr
      expectKw KwIn
      LetVar x e <$> expr
    ifE = do
      _ <- advance -- "if"
      c <- expr
      expectKw KwThen
      a <- opExpr
      hasElse <- optKw KwElse
      If c a <$> if hasElse then opExpr else pure UnitLit
    handleE = do
      _ <- advance -- "handle"
      e <- expr
      expectKw KwWith
      l <- qualUpper
      Handle l e <$> braces (sepBy1 ((,,) <$> lower <*> lower <* expectSym SArrow <*> expr) SBar)

orE :: P Term
orE = do
  a <- andE
  hasOr <- optSym SBarBar
  if hasOr then If a (BoolLit True) <$> orE else pure a

andE :: P Term
andE = do
  a <- cmpE
  hasAnd <- optSym SAmpAmp
  if hasAnd then If a <$> andE <*> pure (BoolLit False) else pure a

cmpE :: P Term
cmpE = do
  a <- consE
  t <- peek
  case tokKind t of
    TSym SEqEq -> advance >> Prim Eq a <$> consE
    TSym SBangEq -> advance >> (\b -> notE (Prim Eq a b)) <$> consE
    TSym SLtEq -> advance >> (\b -> notE (swapped a b)) <$> consE
    TSym SGtEq -> advance >> (\b -> notE (Prim Lt a b)) <$> consE
    TSym SLt -> advance >> Prim Lt a <$> consE
    TSym SGt -> advance >> swapped a <$> consE
    _ -> pure a
  where
    notE c = If c (BoolLit False) (BoolLit True)
    swapped x y
      | plain x && plain y = Prim Lt y x
      | otherwise = Let "l%" x (Let "r%" y (Prim Lt (Var "r%") (Var "l%")))
    plain e = case stripAt e of Var _ -> True; IntLit _ _ -> True; NumLit _ _ -> True; FloatLit _ _ -> True; _ -> False

-- | @x :: xs@ is @Cons(x, xs)@, to the right.
consE :: P Term
consE = do
  a <- addE
  more <- optSym SCons
  if more then (\b -> Con "Cons" [] [a, b]) <$> consE else pure a

addE :: P Term
addE = mulE >>= go
  where
    go !acc = do
      t <- peek
      case tokKind t of
        TSym SPlus -> advance >> mulE >>= go . Prim (Arith Checked Add) acc
        TSym SPlusWrap -> advance >> mulE >>= go . Prim (Arith Wrap Add) acc
        TSym SPlusSat -> advance >> mulE >>= go . Prim (Arith Saturate Add) acc
        TSym SPlusOpt -> advance >> mulE >>= go . Prim (Arith Optional Add) acc
        TSym SMinus -> advance >> mulE >>= go . Prim (Arith Checked Sub) acc
        TSym SMinusWrap -> advance >> mulE >>= go . Prim (Arith Wrap Sub) acc
        TSym SMinusSat -> advance >> mulE >>= go . Prim (Arith Saturate Sub) acc
        TSym SMinusOpt -> advance >> mulE >>= go . Prim (Arith Optional Sub) acc
        _ -> pure acc

mulE :: P Term
mulE = convE >>= go
  where
    go !acc = do
      t <- peek
      case tokKind t of
        TSym SStar -> advance >> convE >>= go . Prim (Arith Checked Mul) acc
        TSym SStarWrap -> advance >> convE >>= go . Prim (Arith Wrap Mul) acc
        TSym SStarSat -> advance >> convE >>= go . Prim (Arith Saturate Mul) acc
        TSym SStarOpt -> advance >> convE >>= go . Prim (Arith Optional Mul) acc
        TSym SSlash -> advance >> convE >>= go . Prim (Arith Checked Div) acc
        TSym SPercent -> advance >> convE >>= go . Prim (Arith Checked Rem) acc
        TKw KwLand -> advance >> convE >>= go . Prim (Bits And) acc
        TKw KwLor -> advance >> convE >>= go . Prim (Bits Or) acc
        TKw KwLxor -> advance >> convE >>= go . Prim (Bits Xor) acc
        TKw KwLsl -> advance >> convE >>= go . Prim (Bits Shl) acc
        TKw KwLsr -> advance >> convE >>= go . Prim (Bits Shr) acc
        _ -> pure acc

convE :: P Term
convE = appE >>= go
  where
    go !acc = do
      hasAs <- optKw KwAs
      if hasAs
        then convTarget acc >>= go
        else pure acc
    convTarget acc = do
      isQU <- startsQualUpper
      if isQU
        then (`ConvertRange` acc) <$> qualUpper
        else do
          n <- lower
          if n == "f64"
            then pure (FloatPrim FOfInt [acc])
            else case lookupIntTy n of
              Just it -> pure (Convert it acc)
              Nothing -> failAt ("unexpected conversion target " ++ n)

appE :: P Term
appE = located $ do
  (t1, t2) <- peek2
  h <- case (tokKind t1, tokKind t2) of
    (TKw KwBox, _) -> advance >> Box <$> postfix
    (TKw KwUnbox, _) -> advance >> Unbox <$> postfix
    (TSym SMinus, TIntLit v suf) -> advance >> advance >> pure (maybe (NumLit Nothing (negate v)) (`IntLit` negate v) suf)
    (TSym SMinus, TFloatLit m e) -> advance >> advance >> pure (FloatLit (negate m) e)
    _ -> postfix
  argsLoop h
  where
    argsLoop !acc = do
      (t1, t2) <- peek2
      case (tokKind t1, tokKind t2) of
        (TSym SAmp, _) -> borrow >>= argsLoop . App acc
        (TSym SParenL, TSym SAmp) -> parens borrow >>= argsLoop . App acc
        _ -> do
          ok <- startsAtom
          if ok then postfix >>= argsLoop . App acc else pure acc
    borrow = do
      expectSym SAmp
      hasMut <- optKw KwMut
      if hasMut then BorrowMut <$> lower else Borrow <$> lower

postfix :: P Term
postfix = atom >>= go
  where
    go !acc = do
      (t1, t2) <- peek2
      case (tokKind t1, tokKind t2) of
        (TSym SDot, TIdent o) -> advance >> advance >> go (Proj acc o)
        -- e { f = v, … }: record update (an expression is never followed by "{ name" otherwise).
        (TSym SBraceL, TIdent _) -> do
          fs <- braces (sepBy ((,) <$> lower <* expectSym SEq <*> expr) SComma SBraceR)
          go (BitsLit recordUpdate (("%rec", acc) : fs))
        (TSym SBrackT, _) -> do
          ts <- brackets (sepBy ty SComma SBrackR)
          let acc' = case acc of
                Var f -> TyApp f ts []
                Proj (Var q) f -> TyApp (q ++ "." ++ f) ts []
                Con c [] as -> Con c ts as
                _ -> acc
          go acc'
        _ -> pure acc

startsAtom :: P Bool
startsAtom = do
  t <- peek
  pure $ case tokKind t of
    TStr _ -> True
    TChar _ -> True
    TIntLit _ _ -> True
    TFloatLit _ _ -> True
    TKw KwTrue -> True
    TKw KwFalse -> True
    TSym SParenL -> True
    TSym SBrackL -> True
    TKw KwCase -> True
    TKw KwCocase -> True
    TUpper _ -> True
    -- A declaration word at the start of a line begins the next declaration.
    TIdent x -> not (tokCol t == 1 && x `elem` ["task", "queue", "type", "record", "test"])
    _ -> False

atom :: P Term
atom = do
  t <- peek
  case tokKind t of
    TStr bs -> ArrayLit (TInt u8) [IntLit u8 (fromIntegral b) | b <- bs] <$ advance
    TChar c -> IntLit u8 (fromIntegral c) <$ advance
    TIntLit v suf -> maybe (NumLit Nothing v) (`IntLit` v) suf <$ advance
    TFloatLit m e -> FloatLit m e <$ advance
    TKw KwTrue -> BoolLit True <$ advance
    TKw KwFalse -> BoolLit False <$ advance
    TSym SParenL -> do
      _ <- advance
      isUnit <- optSym SParenR
      if isUnit then pure UnitLit else tuple <* expectSym SParenR
    TSym SBrackL -> foldr (\a b -> Con "Cons" [] [a, b]) (Con "Nil" [] []) <$> brackets (sepBy expr SComma SBrackR)
    TKw KwCase -> caseE
    TKw KwCocase -> cocaseE
    _ -> do
      isQU <- startsQualUpper
      if isQU
        then constructor
        else case tokKind t of
          TIdent x -> Var x <$ advance
          _ -> failAt ("expecting expression, got " ++ showTok (tokKind t))
  where
    tuple = do
      e <- expr
      hasComma <- optSym SComma
      if hasComma then Pair e <$> tuple else pure e

    constructor = do
      (c, tight) <- conName
      t <- peek
      case tokKind t of
        TSym SBraceL ->
          BitsLit c <$> braces (sepBy ((,) <$> lower <* expectSym SEq <*> expr) SComma SBraceR)
        _ -> do
          (ts, tight') <-
            if tokKind t == TSym SBrackT
              then do
                _ <- advance -- '['
                tys <- sepBy ty SComma SBrackR
                rbr <- peek
                case tokKind rbr of
                  TSym SBrackR -> do
                    _ <- advance
                    nxt <- peek
                    pure (tys, isTight rbr nxt)
                  _ -> failAt "expecting ]"
              else pure ([], tight)
          t' <- peek
          args <-
            if tight' && tokKind t' == TSym SParenL
              then parens (sepBy expr SComma SParenR)
              else pure []
          pure (Con c ts args)

    caseE = do
      _ <- advance -- "case"
      e <- expr
      expectKw KwOf
      -- Validate before consuming '}' so error positions point at '}'.
      braces $ do
        alts <- sepBy1 alt SBar
        let guarded = or [True | (_, (Just _, _)) <- alts]
            lits = or [True | (Left _, _) <- alts]
            names = [x | (Right (PVar x), _) <- alts]
        case (mapM flat alts, mapM flat (init alts), last alts) of
          (Just flats, _, _) -> pure (Case e flats)
          (_, Just flats@(_ : _), (Right (PVar x), (Nothing, d))) -> pure (defaultCase e flats x d)
          _ | lits || (not guarded && length (mapMaybe flat alts) + length names == length alts) -> literalCase e alts
            | otherwise -> Let "m%" e <$> match "" ["m%"] [([p], arm) | (Right p, arm) <- alts]

    -- p -> e, or p if g -> e.
    alt = do
      p <- litOrPattern
      hasGuard <- optKw KwIf
      g <- if hasGuard then Just <$> orE else pure Nothing
      expectSym SArrow
      b <- expr
      pure (p, (g, b))

    flat (Right (PCon c ps), (Nothing, b)) | Just xs <- mapM (\q -> case q of PVar x -> Just x; _ -> Nothing) ps = Just (c, xs, b)
    flat _ = Nothing

    litOrPattern = do
      (t1, t2) <- peek2
      case (tokKind t1, tokKind t2) of
        (TChar c, _) -> Left (IntLit u8 (fromIntegral c)) <$ advance
        (TIntLit v suf, _) -> Left (maybe (NumLit Nothing v) (`IntLit` v) suf) <$ advance
        (TFloatLit m e, _) -> Left (FloatLit m e) <$ advance
        (TSym SMinus, TIntLit v suf) -> advance >> advance >> pure (Left (maybe (NumLit Nothing (negate v)) (`IntLit` negate v) suf))
        (TSym SMinus, TFloatLit m e) -> advance >> advance >> pure (Left (FloatLit (negate m) e))
        _ -> Right <$> patternP

    defaultCase e alts "_" d = Case e (alts ++ [("_", [], d)])
    defaultCase e alts x d = Let "case%" e (Case (Var "case%") (alts ++ [("_", [], Let x (Var "case%") d)]))

    -- Literals, and names with guards, as an if chain that ends in a name.
    literalCase e alts = case reverse alts of
      (Right (PVar x), (Nothing, d)) : rest
        | Just tests <- mapM test (reverse rest) ->
            pure (Let "case%" e (foldr (\(c, b) r -> If c b r) (snd (bindArm x "case%" (Nothing, d))) tests))
      _ -> failAt "a case on literals has literal alternatives ('a' -> e, 42 -> e), then one last alternative x -> e or _ -> e"

    test (Left l, (g, b)) = Just (maybe id (\g' c -> If c g' (BoolLit False)) g (Prim Eq (Var "case%") l), b)
    test (Right (PVar x), arm) | (Just g, b) <- bindArm x "case%" arm = Just (g, b)
    test _ = Nothing

    cocaseE = do
      _ <- advance -- "cocase"
      d <- qualUpper
      t <- peek
      ts <- case tokKind t of
        TSym b | b `elem` [SBrackL, SBrackT] -> brackets (sepBy ty SComma SBrackR)
        _ -> pure []
      Cocase d ts <$> braces (sepBy1 ((,) <$> lower <* expectSym SArrow <*> expr) SBar)
