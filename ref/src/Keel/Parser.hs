-- | Parser for Keel surface syntax (@.kl@ files), producing the surface program that
-- "Keel.Infer" completes. Grammar summary (spec/surface.md has the full description):
--
-- > [linear] data List a = Nil | Cons(a, Box (List a))
-- > codata Ord a { lt : a -> a -> Bool }
-- > effect MMIO { read : i64 => i64 ; write : W => Unit }
-- > bitdata LineStatus : u8 { ready @ 0 ; thr_empty @ 5 ; parity @ 1..2 }
-- > def map : forall a b 'e. (a ->{'e} b) -> List a ->{'e, Diverge} List b =
-- >   \f xs. case xs of { Nil -> Nil | Cons(x, rest) -> Cons(f x, box (map f (unbox rest))) }
-- > main = ...
module Keel.Parser (parseProgram, parseModule, parseLibrary) where

import Control.Monad (when)
import Data.Char (isUpper)
import Data.Maybe (fromMaybe)
import Data.Functor (($>))
import Data.Set qualified as S
import Keel.Syntax
import Text.Parsec hiding (lower, upper)
import Text.Parsec.Error (errorMessages, showErrorMessages)
import Text.Parsec.String (Parser)
import Text.Parsec.Token qualified as Tok

-- | A single-file program: no imports, a @main@.
parseProgram :: FilePath -> String -> Either String Program
parseProgram path src = do
  Module imports decls main _ <- parseModule path src
  case (imports, main) of
    ((m, _, _) : _, _) -> Left (path ++ ": imports " ++ m ++ ": load it with keelc (the module loader)")
    (_, Nothing) -> Left (path ++ ": no main")
    ([], Just m) -> Right (Program (map snd decls) m)

-- | One source file of a multi-file program (see "Keel.Modules").
parseModule :: FilePath -> String -> Either String Module
parseModule path src = either (Left . parseError) Right (parse (whiteSpace *> moduleP <* eof) path src)

-- | Declarations without a @main@ (the prelude).
parseLibrary :: FilePath -> String -> Either String [Decl]
parseLibrary path src = either (Left . parseError) Right (parse (whiteSpace *> many (fst <$> decl) <* eof) path src)

-- | @file:line:col: parse error@ and parsec's messages, like the loader's other errors.
parseError :: ParseError -> String
parseError e =
  sourceName p ++ ":" ++ show (sourceLine p) ++ ":" ++ show (sourceColumn p) ++ ": parse error"
    ++ showErrorMessages "or" "unknown parse error" "expecting" "unexpected" "end of input" (errorMessages e)
  where
    p = errorPos e

-- Lexer -------------------------------------------------------------------------------------

lexer :: Tok.TokenParser ()
lexer =
  Tok.makeTokenParser
    Tok.LanguageDef
      { Tok.commentStart = "{-"
      , Tok.commentEnd = "-}"
      , Tok.commentLine = "--"
      , Tok.nestedComments = True
      , Tok.identStart = letter <|> char '_'
      , Tok.identLetter = alphaNum <|> char '_'
      , Tok.opStart = oneOf "-+*=<&|:;.,\\%?>"
      , Tok.opLetter = oneOf "-+*=<>&|:%?"
      , Tok.reservedNames =
          [ "data", "linear", "codata", "effect", "def", "main", "forall", "let", "in", "var"
          , "if", "then", "else", "case", "of", "cocase", "handle", "with", "box", "unbox"
          , "true", "false", "mut", "Box", "Unit", "Bool", "Free", "Lin"
          , "bitdata", "land", "lor", "lxor", "lsl", "lsr", "as", "import", "private", "cell"
          ]
      , Tok.reservedOpNames = []
      , Tok.caseSensitive = True
      }

whiteSpace :: Parser ()
whiteSpace = Tok.whiteSpace lexer

reserved, op :: String -> Parser ()
reserved = Tok.reserved lexer
op name = Tok.lexeme lexer (try (string name >> notFollowedBy (oneOf "-+*=<>&|:%?")))

ident :: Parser String
ident = Tok.identifier lexer

-- | Names starting with a capital: types, constructors, effect labels.
upper :: Parser String
upper = try (do n <- ident; if capitalized n then pure n else unexpected ("lowercase name " ++ n))

lower :: Parser String
lower = try (do n <- ident; if capitalized n then unexpected ("capitalized name " ++ n) else pure n)

capitalized :: String -> Bool
capitalized (c : _) = isUpper c
capitalized [] = False

effVar :: Parser String
effVar = Tok.lexeme lexer (try (char '\'' >> ('\'' :) <$> many1 (alphaNum <|> char '_')))

parens, braces, brackets :: Parser a -> Parser a
parens = Tok.parens lexer
braces = Tok.braces lexer
brackets = Tok.brackets lexer

comma, semi :: Parser ()
comma = () <$ Tok.comma lexer
semi = () <$ Tok.semi lexer

-- | A hole for inference.
hole :: Ty
hole = TMeta (-1)

intTypes :: [(String, IntTy)]
intTypes = [("i8", i8), ("i16", i16), ("i32", i32), ("i64", i64), ("u8", u8), ("u16", u16), ("u32", u32), ("u64", u64), ("usize", usize)]

-- | @42@ (width inferred), @250u8@, @0x1000_0000@. Underscores separate digits. A negative
-- literal is @-@ before a number at the start of an operand (see 'appE'), so @n -1@ still
-- means @n - 1@.
number :: Parser Term
number = Tok.lexeme lexer $ try (floating <|> integer)
  where
    hex = try (string "0x") >> digitsIn 16 hexDigit
    decimal = digitsIn 10 digit
    digitsIn base d = fst <$> digitsCount base d
    -- The value and how many digits.
    digitsCount base d = do
      ds <- (:) <$> d <*> many (d <|> (char '_' >> d))
      pure (foldl (\acc c -> acc * base + toInteger (digitValue c)) 0 ds, toInteger (length ds))
    digitValue c
      | c >= 'a' = fromEnum c - fromEnum 'a' + 10
      | c >= 'A' = fromEnum c - fromEnum 'A' + 10
      | otherwise = fromEnum c - fromEnum '0'
    -- @1.5@, @2.0@, @1e-30@: a fraction, an exponent or both; f64.
    floating = try $ do
      (n, _) <- digitsCount 10 digit
      frac <- optionMaybe (try (char '.' >> digitsCount 10 digit))
      ex <- optionMaybe (try (oneOf "eE" >> (option id (char '-' $> negate <|> char '+' $> id) <*> decimal)))
      when (frac == Nothing && ex == Nothing) (fail "not a float")
      notFollowedBy alphaNum
      let (f, k) = fromMaybe (0, 0) frac
      pure (FloatLit (n * 10 ^ k + f) (fromMaybe 0 ex - k))
    integer = do
      n <- hex <|> decimal
      suffix <- optionMaybe (choice [try (string s <* notFollowedBy alphaNum) $> t | (s, t) <- intTypes])
      notFollowedBy alphaNum
      pure (maybe (NumLit Nothing n) (`IntLit` n) suffix)

negative :: Term -> Term
negative (NumLit t n) = NumLit t (negate n)
negative (IntLit t n) = IntLit t (negate n)
negative (FloatLit m e) = FloatLit (negate m) e
negative e = e

-- Declarations ------------------------------------------------------------------------------

-- | @import a.b [as q]@ lines, then declarations (optionally @private@), then an optional
-- @main@. Without @as@, the module is known by its last segment (@b@).
moduleP :: Parser Module
moduleP = do
  imports <- many $ do
    pos <- getPosition
    reserved "import"
    name <- sepBy1 lower (op ".")
    q <- option (last name) (reserved "as" >> lower)
    pure (foldr1 (\a b -> a ++ "." ++ b) name, q, (sourceName pos, sourceLine pos, sourceColumn pos))
  decls <- many ((,) <$> option False (reserved "private" $> True) <*> decl)
  main <- optionMaybe (reserved "main" >> op "=" >> expr)
  pure (Module imports [(p, d) | (p, (d, _)) <- decls] main (concat [ss | (_, (_, ss)) <- decls]))

-- | A declaration, and where each name it declares is written.
decl :: Parser (Decl, [(String, Pos)])
decl = dataDecl <|> codataDecl <|> effectDecl <|> bitdataDecl <|> cellDecl <|> queueDecl <|> rangeDecl <|> defDecl
  where
    -- A declared name and its position.
    site p = do
      pos <- getPosition
      n <- p
      pure (n, (n, (sourceName pos, sourceLine pos, sourceColumn pos)))
    -- bitdata Name : u8 { field @ bit ; field @ lo..hi }
    bitdataDecl = do
      reserved "bitdata"
      (name, s) <- site upper
      op ":"
      it <- choice [reserved' t $> i | (t, i) <- intTypes]
      fs <- braces (sepEndBy bitField semi)
      pure (Bitdata name it fs, [s])
    reserved' t = try (do n <- lower; if n == t then pure () else unexpected n)
    intTy = choice [reserved' t $> i | (t, i) <- intTypes]
    -- cell name : u32 = 0, or cell name : [u8; 64] (= 0 by default)
    cellDecl = do
      reserved "cell"
      (name, s) <- site lower
      op ":"
      (it, len) <- brackets ((,) <$> intTy <* op ";" <*> (Just <$> natural)) <|> ((,Nothing) <$> intTy)
      v <- option 0 (op "=" >> natural)
      pure (Cell name it len v, [s])
    -- queue name : [Message; 16]; queue is a keyword only here (std.loop has a variable queue)
    queueDecl = do
      reserved' "queue"
      (name, s) <- site lower
      op ":"
      (d, n) <- brackets ((,) <$> qualUpper <* op ";" <*> natural)
      pure (Queue name d n, [s])
    -- type Altitude = u16 in 0 .. 50000; type is a keyword only here
    rangeDecl = do
      reserved' "type"
      (name, s) <- site upper
      op "="
      it <- intTy
      reserved "in"
      lo <- intBound
      op ".."
      hi <- intBound
      pure (RangeType name it lo hi, [s])
    intBound = option id (op "-" $> negate) <*> natural
    natural = number >>= \n -> case n of
      NumLit _ v -> pure v
      IntLit _ v -> pure v
      _ -> fail "expected a number"
    bitField = do
      f <- lower
      op "@"
      lo <- fromInteger <$> Tok.natural lexer
      hi <- option lo (op ".." >> fromInteger <$> Tok.natural lexer)
      pure (f, lo, hi - lo + 1)
    dataDecl = do
      lin <- option False (reserved "linear" $> True)
      reserved "data"
      (name, s) <- site upper
      ps <- many lower
      op "="
      cs <- sepBy1 ctor (op "|")
      pure (Data lin name ps [c | (c, _) <- cs], s : map snd cs)
    ctor = do
      (c, s) <- site upper
      fs <- option [] (parens (sepBy ty comma))
      pure ((c, fs), s)
    codataDecl = do
      reserved "codata"
      (name, s) <- site upper
      ps <- many lower
      os <- braces (sepEndBy ((,) <$> site lower <* op ":" <*> ty) semi)
      pure (Codata name ps [(o, t) | ((o, _), t) <- os], s : [o | ((_, o), _) <- os])
    effectDecl = do
      reserved "effect"
      (name, s) <- site upper
      ops <- braces (sepEndBy ((,,) <$> site lower <* op ":" <*> ty <* op "=>" <*> ty) semi)
      pure (Effect name [(o, a, b) | ((o, _), a, b) <- ops], s : [o | ((_, o), _, _) <- ops])
    defDecl = do
      reserved "def"
      (name, s) <- site lower
      op ":"
      t <- ty
      op "="
      e <- expr
      pure (Def name t e, [s])

-- | A type, constructor or effect name, maybe qualified by an import: @Status@,
-- @uart.Status@ (resolved by "Keel.Modules").
-- | Patterns: a variable (or _), a constructor with patterns for its fields, a pair.
data Pat = PVar String | PCon String [Pat] | PPair Pat Pat

pattern :: Parser Pat
pattern =
  ( do
      (c, tight) <- conName
      if tight
        then PCon c <$> option [] (parens (sepBy pattern comma))
        else do
          spaced <- option False (True <$ lookAhead (char '('))
          when spaced $ fail ("write " ++ c ++ "(…) with no space: a constructor's fields follow its name")
          pure (PCon c [])
  )
    <|> (PVar <$> lower)
    <|> parens (PPair <$> pattern <* comma <*> rest)
  where
    rest = do p <- pattern; option p (comma >> PPair p <$> rest)

-- | Nested patterns to the core's flat cases (Wadler's match, in Peyton Jones, The
-- Implementation of Functional Programming Languages, ch. 5): the first column's rows go in
-- runs of variables, constructors or pairs, and each run falls through to the next one; a
-- constructor's fields become columns, named after their path from the scrutinee. A case
-- that falls through ends in _ -> (the next run), which "Keel.Infer" drops when the case
-- lists every constructor; without a next run, the case must list them all.
match :: [String] -> [([Pat], Term)] -> Maybe Term -> Parser Term
match [] rows d = case rows of
  (_, e) : _ -> pure e
  [] -> maybe (fail "empty case") pure d
match (u : us) rows d = go (runs rows)
  where
    go [] = maybe (fail "empty case") pure d
    go [r] = step r d
    go (r : rest) = go rest >>= step r . Just
    runs = foldr (\x acc -> case acc of
      (y : ys) : more | kind x == kind y -> (x : y : ys) : more
      _ -> [x] : acc) []
    kind (p : _, _) = case p of
      PVar _ -> 0 :: Int
      PCon _ _ -> 1
      PPair _ _ -> 2
    kind ([], _) = 3
    step run d' = case run of
      (PVar _ : _, _) : _ -> match us [(ps, bind x e) | (PVar x : ps, e) <- run] d'
      (PPair _ _ : _, _) : _ ->
        let (a, b) = (u ++ "_0", u ++ "_1")
         in LetPair a b (Var u) <$> match (a : b : us) [(p : q : ps, e) | (PPair p q : ps, e) <- run] d'
      _ -> do
        let cs = foldr (\c acc -> c : filter (/= c) acc) [] [c | (PCon c _ : _, _) <- run]
        alts <- mapM (alt d') cs
        pure (Case (Var u) (alts ++ [("_", [], e) | Just e <- [d']]))
      where
        alt d'' c = do
          let rows' = [(qs, ps, e) | (PCon c' qs : ps, e) <- run, c' == c]
              n = case rows' of
                (qs, _, _) : _ -> length qs
                [] -> 0
              fields = [u ++ "_" ++ show j | j <- [0 .. n - 1]]
          if any (\(qs, _, _) -> length qs /= n) rows'
            then fail (c ++ ": patterns with different numbers of fields")
            else (c,fields,) <$> match (fields ++ us) [(qs ++ ps, e) | (qs, ps, e) <- rows'] d''
    bind "_" e = e
    bind x e = Let x (Var u) e

qualUpper :: Parser String
qualUpper = try (do q <- lower; op "."; (\n -> q ++ "." ++ n) <$> upper) <|> upper

-- | A constructor's name, and whether the next token follows it with no space: only then do
-- a ( or [ belong to it. C(x) has fields; C (x) applies C to x, as f (x) applies f.
conName :: Parser (String, Bool)
conName = do
  p0 <- getPosition
  c <- qualUpper
  (c,) <$> tightAfter p0 (length c)

-- | Whether the parser now stands right after a token of width w that started at p0.
tightAfter :: SourcePos -> Int -> Parser Bool
tightAfter p0 w = do
  p1 <- getPosition
  pure (sourceLine p1 == sourceLine p0 && sourceColumn p1 == sourceColumn p0 + w)

-- Types -----------------------------------------------------------------------------------

ty :: Parser Ty
ty = forallTy <|> arrowTy
  where
    forallTy = do
      reserved "forall"
      bs <- many1 binder
      op "."
      TForall [v | Left v <- bs] [e | Right e <- bs] <$> ty
    binder =
      (Right <$> effVar)
        <|> (Left . (,Lin) <$> lower)
        <|> parens (do v <- lower; op ":"; k <- (reserved "Free" $> Free) <|> (reserved "Lin" $> Lin); pure (Left (v, k)))

arrowTy :: Parser Ty
arrowTy = do
  p <- paramTy
  option p $ do
    arrow <- (op "->" $> TFun) <|> (op "-o" $> TLFun)
    -- !Alloc: this arrow doesn't allow Alloc, which every other arrow implies.
    e <- option S.empty (S.fromList <$> braces (sepBy (qualUpper <|> effVar <|> (op "!" >> ('!' :) <$> qualUpper)) comma))
    arrow p e <$> arrowTy

paramTy :: Parser Ty
paramTy = (op "&" >> ((reserved "mut" >> TMut <$> appTy) <|> (TRef <$> appTy))) <|> appTy

appTy :: Parser Ty
appTy =
  (reserved "Box" >> TBox <$> atomTy)
    <|> (TData <$> qualUpper <*> many atomTy)
    <|> atomTy

atomTy :: Parser Ty
atomTy =
  (reserved "Bool" $> TBool)
    <|> (reserved "Unit" $> TUnit)
    <|> ((`TData` []) <$> qualUpper)
    <|> (named <$> lower)
    <|> parens tuple
  where
    tuple = do a <- ty; option a (comma >> TPair a <$> tuple)
    named "f64" = TFloat
    named n = maybe (TVar n) TInt (lookup n intTypes)

-- Expressions -----------------------------------------------------------------------------

-- | Sequencing binds loosest: @a; b; c@.
expr :: Parser Term
expr = foldr1 Seq <$> sepBy1 opExpr (op ";")

-- | Record where a term starts, for error messages. Whole expressions and applications are
-- marked, never a call's head or an argument atom, so the shapes later passes look for
-- (@App (Var f) a@, @Con c [] [x]@) stay intact.
located :: Parser Term -> Parser Term
located p = do
  pos <- getPosition
  At (sourceName pos, sourceLine pos, sourceColumn pos) <$> p

opExpr :: Parser Term
opExpr = located (lambda <|> letE <|> varE <|> ifE <|> handleE <|> assign <|> orE)
  where
    lambda = do
      _ <- Tok.symbol lexer "\\"
      ps <- many1 param
      op "."
      body <- expr
      pure (foldr (\(x, t) b -> Lam x t b) body ps)
    param =
      ((,hole) <$> lower)
        <|> (op "&" >> refParam)
        <|> parens (do (x, mk) <- (op "&" >> refName) <|> ((,id) <$> lower); op ":"; t <- ty; pure (x, mk t))
    refParam = do
      (x, mk) <- refName
      pure (x, mk hole)
    refName = (reserved "mut" >> (,TMut) <$> lower) <|> ((,TRef) <$> lower)
    letE = do
      reserved "let"
      bind <- (Left <$> parens ((,) <$> lower <* comma <*> lower)) <|> (Right <$> lower)
      op "="
      e <- expr
      reserved "in"
      body <- expr
      pure $ case bind of
        Left (x, y) -> LetPair x y e body
        Right x -> Let x e body
    varE = do
      reserved "var"
      x <- lower
      op "="
      e <- expr
      reserved "in"
      LetVar x e <$> expr
    ifE = do
      reserved "if"
      c <- expr
      reserved "then"
      a <- expr
      reserved "else"
      If c a <$> opExpr
    handleE = do
      reserved "handle"
      e <- expr
      reserved "with"
      l <- qualUpper
      Handle l e <$> braces (sepBy1 ((,,) <$> lower <*> lower <* op "->" <*> expr) (op "|"))
    assign = try (do x <- lower; op ":="; Assign x <$> opExpr)

-- | @a || b@ and @a && b@, which only evaluate @b@ when they need it: sugar for @if@.
orE, andE :: Parser Term
orE = chainr1 andE (op "||" $> \a b -> If a (BoolLit True) b)
andE = chainr1 cmpE (op "&&" $> \a b -> If a b (BoolLit False))

-- | @==@ and @<@ are primitives; @!=@ @>@ @<=@ @>=@ are written with them. @>@ and @<=@ swap
-- their operands, so an operand that might do something is bound first, keeping evaluation
-- left to right.
cmpE :: Parser Term
cmpE = do
  a <- addE
  option a $ do
    f <-
      choice
        [ op "==" $> Prim Eq
        , op "!=" $> \x y -> notE (Prim Eq x y)
        , op "<=" $> \x y -> notE (swapped x y)
        , op ">=" $> \x y -> notE (Prim Lt x y)
        , op "<" $> Prim Lt
        , op ">" $> swapped
        ]
    f a <$> addE
  where
    notE c = If c (BoolLit False) (BoolLit True)
    swapped x y
      | plain x && plain y = Prim Lt y x
      | otherwise = Let "l%" x (Let "r%" y (Prim Lt (Var "r%") (Var "l%")))
    plain e = case stripAt e of Var _ -> True; IntLit _ _ -> True; NumLit _ _ -> True; FloatLit _ _ -> True; _ -> False

addE, mulE :: Parser Term
addE = chainl1 mulE (arithOp [("+", Add), ("-", Sub)])
mulE = chainl1 convE (arithOp [("*", Mul)] <|> divOp <|> bitOp)

-- | @/@ and @%@: checked division and remainder (no wrapping or saturating forms).
divOp :: Parser (Term -> Term -> Term)
divOp = (op "/" $> Prim (Arith Checked Div)) <|> (op "%" $> Prim (Arith Checked Rem))

-- | @e as u8@: wrapping integer conversion, binding tighter than the operators. @e as f64@
-- converts an integer to a float; @e as ι@ of a float is sorted out by inference. @e as R@
-- converts into a range type (checked unless the interval already fits).
convE :: Parser Term
convE = do
  e <- appE
  ts <- many (reserved "as" >> convTarget)
  pure (foldl (\x f -> f x) e ts)
  where
    convTarget =
      try (do n <- lower; maybe (if n == "f64" then pure (\x -> FloatPrim FOfInt [x]) else unexpected n) (pure . Convert) (lookup n intTypes))
        <|> (ConvertRange <$> qualUpper)

-- | Bitwise operators, written as words (as in OCaml) since @&@ is a borrow.
bitOp :: Parser (Term -> Term -> Term)
bitOp = choice [reserved w $> Prim (Bits b) | (w, b) <- [("land", And), ("lor", Or), ("lxor", Xor), ("lsl", Shl), ("lsr", Shr)]]

-- | @+@ checked, @+%@ wrapping, @+|@ saturating, @+?@ returning Option (same for - and *).
arithOp :: [(String, ArithOp)] -> Parser (Term -> Term -> Term)
arithOp ops =
  choice
    [ op (sym ++ suffix) $> Prim (Arith ov a)
    | (sym, a) <- ops
    , (suffix, ov) <- [("%", Wrap), ("|", Saturate), ("?", Optional), ("", Checked)]
    ]

appE :: Parser Term
appE = located $ do
  h <-
    (reserved "box" >> Box <$> postfix)
      <|> (reserved "unbox" >> Unbox <$> postfix)
      <|> try (op "-" >> negative <$> number)
      <|> postfix
  args <- many arg
  pure (foldl App h args)
  where
    arg = borrow <|> try (parens borrow) <|> postfix
    borrow = op "&" >> ((reserved "mut" >> BorrowMut <$> lower) <|> (Borrow <$> lower))

-- | An atom with projections (@e.obs@) and explicit type arguments (@f[i64]@).
postfix :: Parser Term
postfix = do
  a <- atom
  ops <- many (projection <|> typeArgs)
  pure (foldl (flip ($)) a ops)
  where
    projection = try (op "." >> lower) >>= \o -> pure (`Proj` o)
    typeArgs = do
      ts <- brackets (sepBy ty comma)
      pure $ \t -> case t of
        Var f -> TyApp f ts []
        Proj (Var q) f -> TyApp (q ++ "." ++ f) ts [] -- a qualified name (resolved by "Keel.Modules")
        Con c [] as -> Con c ts as
        _ -> t

-- | @"text"@: a @List u8@ of the string's UTF-8 bytes (Haskell-style escapes).
stringLit :: Parser Term
stringLit = do
  s <- Tok.stringLiteral lexer
  pure (foldr (\b rest -> Con "Cons" [] [IntLit u8 b, Box rest]) (Con "Nil" [] []) (concatMap utf8 s))
  where
    utf8 c
      | n < 0x80 = [n]
      | n < 0x800 = [0xC0 + n `div` 64, 0x80 + n `mod` 64]
      | n < 0x10000 = [0xE0 + n `div` 4096, 0x80 + (n `div` 64) `mod` 64, 0x80 + n `mod` 64]
      | otherwise = [0xF0 + n `div` 262144, 0x80 + (n `div` 4096) `mod` 64, 0x80 + (n `div` 64) `mod` 64, 0x80 + n `mod` 64]
      where
        n = toInteger (fromEnum c)

-- | @'a'@, @'\\n'@: an ASCII character as a @u8@ (Haskell-style escapes). Only expressions
-- have them, so @'a@ in a type is still an effect variable.
charLit :: Parser Term
charLit = do
  c <- Tok.charLiteral lexer
  if fromEnum c < 128 then pure (IntLit u8 (toInteger (fromEnum c))) else fail "a character literal must be ASCII; use a string"

atom :: Parser Term
atom =
  stringLit
    <|> charLit
    <|> number
    <|> (reserved "true" $> BoolLit True)
    <|> (reserved "false" $> BoolLit False)
    <|> try (parens (pure ()) $> UnitLit)
    <|> parens tuple
    <|> caseE
    <|> cocaseE
    <|> constructor
    <|> (Var <$> lower)
  where
    -- (a, b, c) is (a, (b, c))
    tuple = do e <- expr; option e (comma >> Pair e <$> tuple)
    -- C, C(e, …), C[t, …](e, …): the brackets and parentheses follow with no space.
    constructor = do
      (c, tight) <- conName
      bitsLit c <|> do
        (ts, tight') <-
          if tight
            then option ([], True) $ do
              ts <- Tok.symbol lexer "[" *> sepBy ty comma
              p0 <- getPosition
              _ <- Tok.symbol lexer "]"
              (ts,) <$> tightAfter p0 1
            else pure ([], False)
        Con c ts <$> (if tight' then option [] (parens (sepBy expr comma)) else pure [])
    -- Status { field = e, … }
    bitsLit c = BitsLit c <$> braces (sepBy ((,) <$> lower <* op "=" <*> expr) comma)
    caseE = do
      reserved "case"
      e <- expr
      reserved "of"
      -- (checked before the closing brace, so an error points there)
      braces (sepBy1 alt (op "|") >>= \alts -> case mapM (either flat (Just . Right)) alts of
        Just flats -> case (reverse flats, [() | Right _ <- flats]) of
          (_, []) -> pure (Case e [a | Left a <- flats])
          (Right (Left (x, d)) : rest@(Left _ : _), [_]) -> pure (defaultCase e [a | Left a <- reverse rest] x d)
          _ -> literalCase e flats
        Nothing -> nestedCase e alts)
    alt = (Left <$> patAlt) <|> (Right <$> litAlt)
    patAlt = do
      p <- try (lookAhead (qualUpper <|> (op "(" $> ""))) >> pattern
      op "->"
      b <- expr
      pure (p, b)
    -- A constructor whose fields are all variables: the core's own case alternative.
    flat (PCon c ps, b) | Just xs <- mapM (\q -> case q of PVar x -> Just x; _ -> Nothing) ps = Just (Left (c, xs, b))
    flat _ = Nothing
    -- Nested patterns, and x -> d (or _ -> d) for everything else; no literals.
    nestedCase e alts = do
      rows <- mapM (either (\(p, b) -> pure ([p], b)) row) alts
      Let "m%" e <$> match ["m%"] rows Nothing
    row (Left (x, d)) = pure ([PVar x], d)
    row (Right _) = fail "literal patterns can't be mixed with nested patterns"
    -- 'a' -> e, 42 -> e, -1 -> e; then x -> e (or _ -> e) for everything else.
    litAlt = do
      pat <- (Right <$> (charLit <|> number <|> try (op "-" >> negative <$> number))) <|> (Left <$> lower)
      op "->"
      b <- expr
      pure (either (Left . (,b)) (Right . (,b)) pat)
    -- An if chain on the scrutinee, bound once.
    -- Constructors, then _ -> d (or x -> d, x being the scrutinee): "Keel.Infer" fills in
    -- the constructors not listed.
    defaultCase e alts "_" d = Case e (alts ++ [("_", [], d)])
    defaultCase e alts x d = Let "case%" e (Case (Var "case%") (alts ++ [("_", [], Let x (Var "case%") d)]))
    literalCase e alts = case reverse alts of
      Right (Left (x, d)) : rest | Just lits <- mapM literal rest ->
        pure (Let "case%" e (foldr (\(l, b) r -> If (Prim Eq (Var "case%") l) b r) (bind x d) (reverse lits)))
      _ -> fail "a case on literals has literal alternatives ('a' -> e, 42 -> e), then one last alternative x -> e or _ -> e"
    literal (Right (Right a)) = Just a
    literal _ = Nothing
    bind "_" d = d
    bind x d = Let x (Var "case%") d
    cocaseE = do
      reserved "cocase"
      d <- qualUpper
      ts <- option [] (brackets (sepBy ty comma))
      Cocase d ts <$> braces (sepBy1 ((,) <$> lower <* op "->" <*> expr) (op "|"))
