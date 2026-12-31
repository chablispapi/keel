-- | Abstract syntax of Keel Core, stages 1–4 (spec/core.md §1.1, §2.1, §3.1, §4.1).
--
-- Constructors marked /surface/ belong to λK₃ only: "Keel.Elab" removes them before type
-- checking and evaluation, which work on the core.
module Keel.Syntax where

import Data.List (elemIndex, intercalate)
import Data.Maybe (fromMaybe)
import Data.Map.Strict qualified as M
import Data.Set (Set)
import Data.Set qualified as S

-- | Fixed-width integer types.
data IntTy = IntTy {signed :: Bool, bits :: Int}
  deriving (Eq, Ord, Show)

i8, i16, i32, i64, u8, u16, u32, u64, usize :: IntTy
i8 = IntTy True 8
i16 = IntTy True 16
i32 = IntTy True 32
i64 = IntTy True 64
u8 = IntTy False 8
u16 = IntTy False 16
u32 = IntTy False 32
u64 = IntTy False 64

-- | @usize@: as wide as an address on the target, 32 or 64 bits. Until 'resolveWord' gives it
-- the target's width it has width 0, so it is a type of its own (mixing it with u32 or u64 is
-- an error on every target), and its literals must fit 64 bits.
usize = IntTy False 0

-- | Smallest and largest value of an integer type.
intRange :: IntTy -> (Integer, Integer)
intRange (IntTy sgn 0) = intRange (IntTy sgn 64)
intRange (IntTy sgn n)
  | sgn = (-(2 ^ (n - 1)), 2 ^ (n - 1) - 1)
  | otherwise = (0, 2 ^ n - 1)

-- | An effect is a set of labels. Effect variables (ρ) are labels starting with @'@; they are
-- bound by ∀ and replaced by effect sets on instantiation (§4.1).
type Eff = Set String

isEffVar :: String -> Bool
isEffVar ('\'' : _) = True
isEffVar _ = False

data Ty
  = TUnit
  | TBool
  | TInt IntTy
  | TFloat           -- ^ f64, IEEE 754 double
  | TFun Ty Eff Ty   -- ^ τ →ε σ, free closure
  | TLFun Ty Eff Ty  -- ^ τ ⊸ε σ, linear closure
  | TData String [Ty] -- ^ data or codata type applied to type arguments
  | TVar String
  | TBox Ty
  | TPair Ty Ty      -- ^ τ ⊗ σ
  | TForall [(String, Kind)] [String] Ty -- ^ ∀ types and effect variables; only at the top of a def's type
  | TRef Ty          -- ^ &τ, surface: only as a parameter type
  | TMut Ty          -- ^ &mut τ, surface: only as a parameter type
  | TMeta Int        -- ^ inference variable, front end only ("Keel.Infer"); -1 is an unfilled hole
  deriving (Eq, Show)

data Kind = Free | Lin
  deriving (Eq, Show)

data Overflow = Checked | Wrap | Saturate | Optional -- ^ Optional: @+?@ returns Option
  deriving (Eq, Show)

-- | Division truncates toward zero; @Rem@ has the sign of the dividend. Only the checked forms
-- exist: dividing by zero, and @min / -1@, panic.
data ArithOp = Add | Sub | Mul | Div | Rem
  deriving (Eq, Show)

-- | Bitwise operations: never overflow; shifts are logical for unsigned types and
-- arithmetic for signed ones, and a left shift wraps to the width.
data BitOp = And | Or | Xor | Shl | Shr
  deriving (Eq, Show)

data Prim = Arith Overflow ArithOp | Bits BitOp | Eq | Lt
  deriving (Eq, Show)

-- | Operations on f64 besides 'Prim' (whose checked @+ - * /@, @==@ and @<@ also take f64,
-- with IEEE semantics and no panics). 'FOfInt' is @e as f64@ from any integer type, rounding
-- to nearest; 'FToInt' is @e as ι@ from f64, truncating and saturating, NaN giving 0. The
-- libm functions call the C library: hosted targets only. 'FGe' is @a >= b@ (and @b <= a@),
-- false when either is NaN: the parser writes those as @not (a < b)@, which "Keel.Infer"
-- turns into 'FGe' at f64.
data FloatOp = FOfInt | FToInt IntTy | FSqrt | FToBits | FFromBits | FLibm String | FGe
  deriving (Eq, Show)

-- | A float literal's value, correctly rounded.
floatValue :: Integer -> Integer -> Double
floatValue m e = fromRational (if e >= 0 then fromInteger (m * 10 ^ e) else fromInteger m / fromInteger (10 ^ negate e))

-- | The names float operations are written with, applied to all their arguments; "std.float"
-- wraps them as ordinary functions.
floatOps :: [(String, FloatOp)]
floatOps =
  [("floatSqrt", FSqrt), ("floatToBits", FToBits), ("floatFromBits", FFromBits)]
    ++ [("float" ++ n, FLibm f) | (n, f) <- [("Exp", "exp"), ("Log", "log"), ("Sin", "sin"), ("Cos", "cos"), ("Pow", "pow"), ("Floor", "floor")]]

-- | A float operation's argument types and result type (all pure). 'FOfInt' takes any integer:
-- the checker sees to it.
floatOpType :: FloatOp -> ([Ty], Ty)
floatOpType op = case op of
  FOfInt -> ([TInt i64], TFloat)
  FToInt i -> ([TFloat], TInt i)
  FToBits -> ([TFloat], TInt u64)
  FFromBits -> ([TInt u64], TFloat)
  FLibm "pow" -> ([TFloat, TFloat], TFloat)
  FGe -> ([TFloat, TFloat], TBool)
  _ -> ([TFloat], TFloat)

-- | Operations on the built-in @Array a@ (M5): a growable array of one-word elements, updated
-- in place when the array is not shared and copied when it is (spec/memory.md).
-- AArena is not an array operation but is built in the same way: @arena (\u. e)@ evaluates e
-- and frees everything e allocated at once (spec/memory.md, "Arenas"). ACompare compares two
-- Array u8 in byte order: -1, 0 or 1 (std.bytes makes it an Ordering).
data ArrayOp
  = AEmpty | ANew | ALength | AGet | ASet | APush | APop | AArena | ACompare
  | APar | AParMap
  | AThreadSpawn | AThreadJoin | AChanNew | AChanSend | AChanClose | AChanRecv
  deriving (Eq, Show)

-- | The names array operations are written with, applied to all their arguments
-- (@arrayGet xs 3@, or just @arrayEmpty@); "std.array" wraps them as ordinary functions.
arrayOps :: [(String, ArrayOp)]
arrayOps =
  [ ("arrayEmpty", AEmpty)
  , ("arrayNew", ANew)
  , ("arrayLength", ALength)
  , ("arrayGet", AGet)
  , ("arraySet", ASet)
  , ("arrayPush", APush)
  , ("arrayPop", APop)
  , ("arena", AArena)
  , ("arrayCompare", ACompare)
  , ("par", APar)
  , ("parMap", AParMap)
  , ("threadSpawn", AThreadSpawn)
  , ("threadJoin", AThreadJoin)
  , ("chanNew", AChanNew)
  , ("chanSend", AChanSend)
  , ("chanClose", AChanClose)
  , ("chanRecv", AChanRecv)
  ]

-- | An array operation's argument types, result type and effects, for element type @a@
-- (which must be Free: the elements are copied in and out).
arrayOpType :: ArrayOp -> Ty -> ([Ty], Ty, Eff)
arrayOpType op a = case op of
  AEmpty -> ([], arr, S.empty)
  ANew -> ([TInt i64, a], arr, panic)
  ALength -> ([arr], TInt i64, S.empty)
  AGet -> ([arr, TInt i64], a, panic)
  ASet -> ([arr, TInt i64, a], arr, panic)
  APush -> ([arr, a], arr, S.empty)
  APop -> ([arr], arr, panic)
  AArena -> ([TFun TUnit S.empty a], a, S.empty) -- only its arity and result: typed as f ()
  ACompare -> ([arr, arr], TInt i64, S.empty) -- a is u8 ("Keel.Infer")
  APar -> ([TFun TUnit S.empty a, TFun TUnit S.empty a], a, S.empty) -- arity 2; a is TPair t1 t2
  AParMap -> case a of
    TPair t1 t2 -> ([TFun t1 S.empty t2, TData "Array" [t1]], TData "Array" [t2], S.empty)
    _ -> ([TFun a S.empty a, arr], arr, S.empty)
  AThreadSpawn -> ([TLFun TUnit S.empty a], TData "Task" [a], S.singleton threadE)
  AThreadJoin -> ([TData "Task" [a]], a, S.singleton threadE)
  AChanNew -> ([TUnit], TPair (TData "Sender" [a]) (TData "Receiver" [a]), S.singleton threadE)
  AChanSend -> ([TData "Sender" [a], a], TData "Sender" [a], S.singleton threadE)
  AChanClose -> ([TData "Sender" [a]], TUnit, S.singleton threadE)
  AChanRecv -> ([TData "Receiver" [a]], TData "Option" [TPair a (TData "Receiver" [a])], S.singleton threadE)
  where
    arr = TData "Array" [a]
    panic = S.singleton panicE

data Term
  = Var String
  | UnitLit
  | IntLit IntTy Integer
  | NumLit (Maybe Ty) Integer -- ^ literal whose width is inferred, front end only
  | Convert IntTy Term        -- ^ e as ι: wrapping conversion between integer types
  | ConvertRange String Term  -- ^ e as R: checked conversion to a range type, front end only
  | FloatLit Integer Integer  -- ^ m·10^e, as written: @1.50@ is 150·10^-2
  | FloatPrim FloatOp [Term]  -- ^ a float operation applied to all its arguments
  | BoolLit Bool
  | Prim Prim Term Term
  | ArrayPrim ArrayOp Ty [Term] -- ^ an array operation at an element type, applied to all its arguments
  | ArrayLit Ty [Term]          -- ^ constant array literal, produced by Opt.foldConstants
  | If Term Term Term
  | Lam String Ty Term   -- ^ λ(x:τ). e
  | LLam String Ty Term  -- ^ λ°(x:τ). e
  | App Term Term
  | Let String Term Term
  | Con String [Ty] [Term]                  -- ^ C[τ̄](e, …)
  | Case Term [(String, [String], Term)]
  | Box Term
  | Unbox Term
  | Perform String Term                     -- ^ op(e)
  | Handle String Term [(String, String, Term)] -- ^ handle e with l { op x → e; … }
  | Pair Term Term                          -- ^ (e, e)
  | LetPair String String Term Term         -- ^ let (x, y) = e in e
  | TyApp String [Ty] [Eff]                 -- ^ f[τ̄; ε̄], instantiate a polymorphic def
  | Cocase String [Ty] [(String, Term)]     -- ^ cocase D[τ̄] { obs → e; … }
  | Proj Term String                        -- ^ e.obs
  | Assign String Term                      -- ^ x := e, surface
  | Seq Term Term                           -- ^ e; e, surface
  | LetVar String Term Term                 -- ^ var x = e in e, surface
  | Borrow String                           -- ^ &x, surface: only as a function argument
  | BorrowMut String                        -- ^ &mut x, surface: only as a function argument
  | BitsLit String [(String, Term)]         -- ^ Status { field = e, … }, bitdata value, front end only
  | Lock String Term                        -- ^ lock c in e, surface
  | At Pos Term                             -- ^ source position of the term; stripped before optimization
  deriving (Eq, Show)

-- | A source position: file, line and column.
type Pos = (FilePath, Int, Int)

-- | A parsed source file: its imports (module name, the qualifier it is known by, and where),
-- its declarations (with a @private@ flag), and its @main@ if it has one.
-- | One source file. 'modSites' is where each declared name (type, constructor, operation,
-- definition) is written, for the language server's go-to-definition. 'modTests' are its
-- @test@ declarations: name, where, body.
data Module = Module {modImports :: [(String, String, Pos)], modDecls :: [(Bool, Decl)], modMain :: Maybe Term, modSites :: [(String, Pos)], modTests :: [(String, Pos, Term)]}

-- | Remove source positions.
stripAt :: Term -> Term
stripAt (At _ e) = stripAt e
stripAt tm = descend stripAt tm

-- | Immediate subterms.
children :: Term -> [Term]
children tm = case tm of
  Prim _ a b -> [a, b]
  ArrayPrim _ _ as -> as
  ArrayLit _ as -> as
  FloatPrim _ as -> as
  If c a b -> [c, a, b]
  Lam _ _ b -> [b]
  LLam _ _ b -> [b]
  App f a -> [f, a]
  Let _ e b -> [e, b]
  Con _ _ as -> as
  Case e alts -> e : [b | (_, _, b) <- alts]
  Box e -> [e]
  Unbox e -> [e]
  Perform _ e -> [e]
  Handle _ e cs -> e : [b | (_, _, b) <- cs]
  Pair a b -> [a, b]
  LetPair _ _ e b -> [e, b]
  Cocase _ _ bs -> map snd bs
  Proj e _ -> [e]
  Convert _ e -> [e]
  ConvertRange _ e -> [e]
  Assign _ e -> [e]
  Seq a b -> [a, b]
  Lock _ e -> [e]
  LetVar _ e b -> [e, b]
  At _ e -> [e]
  _ -> []

-- | Apply a function to every immediate subterm.
descend :: (Term -> Term) -> Term -> Term
descend f tm = case tm of
  Prim op a b -> Prim op (f a) (f b)
  ArrayPrim op t as -> ArrayPrim op t (map f as)
  ArrayLit t as -> ArrayLit t (map f as)
  FloatPrim op as -> FloatPrim op (map f as)
  If c a b -> If (f c) (f a) (f b)
  Lam x t b -> Lam x t (f b)
  LLam x t b -> LLam x t (f b)
  App g a -> App (f g) (f a)
  Let x e b -> Let x (f e) (f b)
  Con c ts as -> Con c ts (map f as)
  Case e alts -> Case (f e) [(c, xs, f b) | (c, xs, b) <- alts]
  Box e -> Box (f e)
  Unbox e -> Unbox (f e)
  Perform op e -> Perform op (f e)
  Handle l e cs -> Handle l (f e) [(op, x, f b) | (op, x, b) <- cs]
  Pair a b -> Pair (f a) (f b)
  LetPair x y e b -> LetPair x y (f e) (f b)
  Cocase d ts bs -> Cocase d ts [(o, f b) | (o, b) <- bs]
  Proj e o -> Proj (f e) o
  Convert t e -> Convert t (f e)
  ConvertRange r e -> ConvertRange r (f e)
  Assign x e -> Assign x (f e)
  Seq a b -> Seq (f a) (f b)
  Lock c e -> Lock c (f e)
  LetVar x e b -> LetVar x (f e) (f b)
  At p e -> At p (f e)
  _ -> tm

-- | Monadic 'descend': rewrite every immediate subterm, left to right.
descendM :: (Monad m) => (Term -> m Term) -> Term -> m Term
descendM f tm = case tm of
  Prim op a b -> Prim op <$> f a <*> f b
  ArrayPrim op t as -> ArrayPrim op t <$> mapM f as
  ArrayLit t as -> ArrayLit t <$> mapM f as
  FloatPrim op as -> FloatPrim op <$> mapM f as
  If c a b -> If <$> f c <*> f a <*> f b
  Lam x t b -> Lam x t <$> f b
  LLam x t b -> LLam x t <$> f b
  App g a -> App <$> f g <*> f a
  Let x e b -> Let x <$> f e <*> f b
  Con c ts as -> Con c ts <$> mapM f as
  Case e alts -> Case <$> f e <*> mapM (\(c, xs, b) -> (c,xs,) <$> f b) alts
  Box e -> Box <$> f e
  Unbox e -> Unbox <$> f e
  Perform op e -> Perform op <$> f e
  Handle l e cs -> Handle l <$> f e <*> mapM (\(op, x, b) -> (op,x,) <$> f b) cs
  Pair a b -> Pair <$> f a <*> f b
  LetPair x y e b -> LetPair x y <$> f e <*> f b
  Cocase d ts bs -> Cocase d ts <$> mapM (\(o, b) -> (o,) <$> f b) bs
  Proj e o -> (`Proj` o) <$> f e
  Convert t e -> Convert t <$> f e
  ConvertRange r e -> ConvertRange r <$> f e
  Assign x e -> Assign x <$> f e
  Seq a b -> Seq <$> f a <*> f b
  Lock c e -> Lock c <$> f e
  LetVar x e b -> LetVar x <$> f e <*> f b
  At p e -> At p <$> f e
  _ -> pure tm

-- | All subterms, including the term itself.
universe :: Term -> [Term]
universe tm = tm : concatMap universe (children tm)

-- Substitution ----------------------------------------------------------------------------

type TySubst = M.Map String Ty

type EffSubst = M.Map String Eff

substEff :: EffSubst -> Eff -> Eff
substEff ev e = S.unions [M.findWithDefault (S.singleton l) l ev | l <- S.toList e]

substTy :: TySubst -> EffSubst -> Ty -> Ty
substTy tv ev t = case t of
  TVar a -> M.findWithDefault t a tv
  TFun a e b -> TFun (go a) (substEff ev e) (go b)
  TLFun a e b -> TLFun (go a) (substEff ev e) (go b)
  TData d as -> TData d (map go as)
  TBox a -> TBox (go a)
  TPair a b -> TPair (go a) (go b)
  TRef a -> TRef (go a)
  TMut a -> TMut (go a)
  TForall vs es b -> TForall vs es (substTy (foldr (M.delete . fst) tv vs) (foldr M.delete ev es) b)
  _ -> t
  where
    go = substTy tv ev

-- | Substitute in every type annotation of a term.
substTerm :: TySubst -> EffSubst -> Term -> Term
substTerm tv ev = go
  where
    st = substTy tv ev
    go tm = descend go $ case tm of
      Lam x t b -> Lam x (st t) b
      LLam x t b -> LLam x (st t) b
      Con c ts as -> Con c (map st ts) as
      ArrayPrim op t as -> ArrayPrim op (st t) as
      ArrayLit t as -> ArrayLit (st t) as
      TyApp f ts es -> TyApp f (map st ts) (map (substEff ev) es)
      Cocase d ts bs -> Cocase d (map st ts) bs
      _ -> tm

-- | Give @usize@ the target's word size, in bits, everywhere in a program: after type checking
-- and optimization, before evaluation or lowering, which then see only fixed widths.
resolveWord :: Int -> Program -> Program
resolveWord w (Program decls main) = mapTys (resolveTyWord w) (Program (map decl decls) (term main))
  where
    it i = if i == usize then IntTy False w else i
    decl d = case d of
      Def f t e -> Def f t (term e)
      Bitdata n i fs -> Bitdata n (it i) fs
      RangeType n i lo hi -> RangeType n (it i) lo hi
      Cell n i len v -> Cell n (it i) len v
      _ -> d
    term tm = descend term $ case tm of
      IntLit i n -> IntLit (it i) n
      Convert i e -> Convert (it i) e
      FloatPrim (FToInt i) as -> FloatPrim (FToInt (it i)) as
      _ -> tm

-- | Apply a type rewrite to every type written in a program: declarations and annotations.
mapTys :: (Ty -> Ty) -> Program -> Program
mapTys ty (Program decls main) = Program (map decl decls) (term main)
  where
    decl d = case d of
      Data lin n ps cs -> Data lin n ps [(c, map ty fs) | (c, fs) <- cs]
      Codata n ps os -> Codata n ps [(o, ty t) | (o, t) <- os]
      Effect l os -> Effect l [(o, ty a, ty r) | (o, a, r) <- os]
      Def f t e -> Def f (ty t) (term e)
      _ -> d
    term tm = descend term $ case tm of
      Lam x t b -> Lam x (ty t) b
      LLam x t b -> LLam x (ty t) b
      Con c ts as -> Con c (map ty ts) as
      ArrayPrim op t as -> ArrayPrim op (ty t) as
      ArrayLit t as -> ArrayLit (ty t) as
      TyApp f ts es -> TyApp f (map ty ts) es
      Cocase d ts bs -> Cocase d (map ty ts) bs
      _ -> tm

resolveTyWord :: Int -> Ty -> Ty
resolveTyWord w = everyTy $ \t -> case t of
  TInt i | i == usize -> TInt (IntTy False w)
  _ -> t

-- | Rewrite every type inside a type, innermost first.
everyTy :: (Ty -> Ty) -> Ty -> Ty
everyTy f t = f $ case t of
  TFun a e b -> TFun (go a) e (go b)
  TLFun a e b -> TLFun (go a) e (go b)
  TData d as -> TData d (map go as)
  TBox a -> TBox (go a)
  TPair a b -> TPair (go a) (go b)
  TRef a -> TRef (go a)
  TMut a -> TMut (go a)
  TForall vs es b -> TForall vs es (go b)
  _ -> t
  where
    go = everyTy f

-- Printing --------------------------------------------------------------------------------

prettyTy :: Ty -> String
prettyTy t = case t of
  TUnit -> "Unit"
  TBool -> "Bool"
  TInt (IntTy False 0) -> "usize"
  TFloat -> "f64"
  TInt (IntTy s n) -> (if s then "i" else "u") ++ show n
  TFun a e b -> paren a ++ " →" ++ prettyRow e ++ " " ++ prettyTy b
  TLFun a e b -> paren a ++ " ⊸" ++ prettyRow e ++ " " ++ prettyTy b
  TData d [] -> d
  TData d as -> d ++ "[" ++ intercalate ", " (map prettyTy as) ++ "]"
  TVar a -> a
  TBox a -> "Box " ++ paren a
  TPair a b -> paren a ++ " ⊗ " ++ paren b
  TForall vs es b -> "∀" ++ unwords (map fst vs ++ es) ++ ". " ++ prettyTy b
  TRef a -> "&" ++ paren a
  TMut a -> "&mut " ++ paren a
  TMeta n -> "?" ++ show n
  where
    paren x = case x of
      TFun {} -> "(" ++ prettyTy x ++ ")"
      TLFun {} -> "(" ++ prettyTy x ++ ")"
      TPair {} -> "(" ++ prettyTy x ++ ")"
      _ -> prettyTy x

-- | An arrow's row as the surface writes it: Alloc is implied, its absence is @!Alloc@.
prettyRow :: Eff -> String
prettyRow e = prettyEff (flipImplied recurseE (flipImplied allocE e))
  where
    flipImplied l r = if l `S.member` r then S.delete l r else S.insert ('!' : l) r

prettyEff :: Eff -> String
prettyEff e
  | S.null e = ""
  | otherwise = "{" ++ intercalate ", " (S.toList e) ++ "}"

-- Declarations ----------------------------------------------------------------------------

data Decl
  = Data Bool String [String] [(String, [Ty])] -- ^ linear?, name, type parameters, constructors
  | Codata String [String] [(String, Ty)]      -- ^ name, type parameters, observations
  | Effect String [(String, Ty, Ty)]           -- ^ label, operations with argument and result types
  | Def String Ty Term
  | Bitdata String IntTy [(String, Int, Int)] -- ^ name, underlying integer, fields (low bit, width); front end only
  | RangeType String IntTy Integer Integer -- ^ name, base integer, lo, hi; front end only
  | Cell String IntTy (Maybe Integer) Integer -- ^ name, element type, array length (Nothing: one), initial value
  | Queue String String Integer -- ^ name, message data type, capacity; front end only ("Keel.Infer" makes it cells)
  | Record Bool String [String] [(String, Ty)] -- ^ linear?, name, type parameters, fields; front end only (see 'recordData')
  | Task String Integer Integer -- ^ definition, priority, PLIC source; front end only ("Keel.Infer" makes it a 'taskDef')
  deriving (Eq, Show)

data Program = Program [Decl] Term
  deriving (Eq, Show)

-- | Built-in effect labels. @IO@ (output), @Input@, @MMIO@, @Hart@, @Files@ and @Net@ have the
-- operations in 'builtinEffects'; @Panic@ and @Diverge@ have none and cannot be handled.
-- @Shared@'s operations can't be written (inference makes them from cell accesses), so it can't
-- be handled either.
ioE, inputE, mmioE, hartE, sharedE, filesE, netE, threadE, panicE, divergeE, allocE :: String
sharedE = "Shared"
ioE = "IO"
inputE = "Input"
filesE = "Files"
netE = "Net"
threadE = "Thread"
mmioE = "MMIO"
hartE = "Hart"
panicE = "Panic"
divergeE = "Diverge"
allocE = "Alloc"

-- | §5: may use stack beyond a fixed bound (recursion). Implied on every arrow, like Alloc.
recurseE :: String
recurseE = "Recurse"

-- | A record is a data type with one constructor, named like the type, whose fields have
-- names (spec/surface.md). This adds that data type next to each 'Record', which stays for
-- inference to resolve @R { f = e, … }@, @e.f@ and @e { f = e, … }@ by field name.
recordData :: Program -> Program
recordData (Program decls main) = Program (concatMap decl decls) main
  where
    decl d = case d of
      Record lin r ps fs -> [d, Data lin r ps [(r, map snd fs)]]
      _ -> [d]

-- | Record update @e { f = v, … }@ reaches inference as this 'BitsLit' name, with @e@ as the
-- first field (named "%rec"): the parser can't tell which record @e@ is.
recordUpdate :: String
recordUpdate = "%upd"

-- | Recursive fields need no written Box (spec/surface.md): a data field whose type stores,
-- inline, a type that stores the field's own type inline (well-formedness rule 2) is put in a
-- Box. Constructor arguments for those fields are boxed, and pattern variables bound to them
-- are unboxed, so the program reads as if the field had its declared type. Fields that already
-- say Box are left alone, so explicit Box code means the same as before.
implicitBox :: Program -> Program
implicitBox (Program decls main)
  | M.null auto = Program decls main
  | otherwise = Program (map decl decls) (term main)
  where
    datas = M.fromList [(d, concatMap snd cs) | Data _ d _ cs <- builtinDataDecls ++ decls]
    inline t = case t of
      TData d as | M.member d datas -> d : concatMap inline as
      TPair a b -> inline a ++ inline b
      _ -> []
    reach d0 = go S.empty (concatMap inline (M.findWithDefault [] d0 datas))
      where
        go seen [] = seen
        go seen (d : ds)
          | d `S.member` seen = go seen ds
          | otherwise = go (S.insert d seen) (concatMap inline (M.findWithDefault [] d datas) ++ ds)
    closes d f = any (\e -> e == d || d `S.member` reach e) (inline f)
    -- constructor ↦ which fields are boxed here
    auto =
      M.fromList
        [ (c, bs)
        | Data _ d _ cs <- decls
        , (c, fs) <- cs
        , let bs = map (closes d) fs
        , or bs
        ]
    decl dc = case dc of
      Data lin d ps cs -> Data lin d ps [(c, maybe fs (\bs -> zipWith (\b f -> if b then TBox f else f) bs fs) (M.lookup c auto)) | (c, fs) <- cs]
      Def f t e -> Def f t (term e)
      _ -> dc
    term tm = descend term $ case tm of
      Con c tys args | Just bs <- M.lookup c auto, length bs == length args -> Con c tys (zipWith (\b a -> if b then Box a else a) bs args)
      Case e alts -> Case e (map alt alts)
      _ -> tm
    alt (c, xs, b) = case M.lookup c auto of
      Just bs | length bs == length xs ->
        let raw x = x ++ "%box"
            xs' = zipWith (\on x -> if on && x /= "_" then raw x else x) bs xs
            b' = foldr (\(on, x) acc -> if on && x /= "_" then Let x (Unbox (Var (raw x))) acc else acc) b (zip bs xs)
         in (c, xs', b')
      _ -> (c, xs, b)

-- | Surface rows imply Alloc (spec/surface.md): every arrow allows it unless it says @!Alloc@.
-- Keel Core has no implicit labels, so the front end turns @!Alloc@ into a row without Alloc
-- and every other arrow's row into one with it. Effect arguments (@f[τ; {ε}]@) are rows of an
-- arrow already, so they only lose a written @!Alloc@.
implicitAlloc :: Program -> Program
implicitAlloc (Program decls main) = Program (map decl decls) (term main)
  where
    noAlloc = '!' : allocE
    row e = recurseRow (if noAlloc `S.member` e then S.delete noAlloc e else S.insert allocE e)
    noRecurse = '!' : recurseE
    recurseRow e = if noRecurse `S.member` e then S.delete noRecurse e else S.insert recurseE e
    decl d = case d of
      Data lin n ps cs -> Data lin n ps [(c, map ty fs) | (c, fs) <- cs]
      Codata n ps os -> Codata n ps [(o, ty t) | (o, t) <- os]
      Effect l os -> Effect l [(o, ty a, ty r) | (o, a, r) <- os]
      Def f t e -> Def f (defTy (lamCount e) t) (term e)
      _ -> d
    lamCount tm = case tm of
      At _ x -> lamCount x
      Lam _ _ b -> 1 + lamCount b
      LLam _ _ b -> 1 + lamCount b
      _ -> 0 :: Int
    -- When a multi-parameter def's final parameter arrow says !Alloc, allow !Alloc on its
    -- earlier leading arrows too (full calls never build intermediate closures; partial calls
    -- still charge Alloc via the returned closure type).
    defTy n t = case t of
      TForall vs es b -> TForall vs es (defBody n b)
      _ -> defBody n t
    defBody n b =
      let finalNoAlloc = n > 1 && nthArrowHasNoAlloc n b
       in go 1 finalNoAlloc b
      where
        nthArrowHasNoAlloc k x = case x of
          TFun _ e r -> if k == 1 then noAlloc `S.member` e else nthArrowHasNoAlloc (k - 1) r
          TLFun _ e r -> if k == 1 then noAlloc `S.member` e else nthArrowHasNoAlloc (k - 1) r
          _ -> False
        go i allowEarly x = case x of
          TFun a e r ->
            let e' = if allowEarly && i < n && noAlloc `S.member` e then recurseRow (S.insert allocE (S.delete noAlloc e)) else row e
             in TFun (ty a) e' (go (i + 1) allowEarly r)
          TLFun a e r ->
            let e' = if allowEarly && i < n && noAlloc `S.member` e then recurseRow (S.insert allocE (S.delete noAlloc e)) else row e
             in TLFun (ty a) e' (go (i + 1) allowEarly r)
          _ -> ty x
    term tm = descend term $ case tm of
      Lam x t b -> Lam x (ty t) b
      LLam x t b -> LLam x (ty t) b
      Con c ts as -> Con c (map ty ts) as
      ArrayPrim op t as -> ArrayPrim op (ty t) as
      ArrayLit t as -> ArrayLit (ty t) as
      TyApp f ts es -> TyApp f (map ty ts) (map (S.delete noAlloc) es)
      Cocase d ts bs -> Cocase d (map ty ts) bs
      NumLit (Just t) n -> NumLit (Just (ty t)) n
      _ -> tm
    ty t = case t of
      TFun a e b -> TFun (ty a) (row e) (ty b)
      TLFun a e b -> TLFun (ty a) (row e) (ty b)
      TData d as -> TData d (map ty as)
      TBox a -> TBox (ty a)
      TPair a b -> TPair (ty a) (ty b)
      TRef a -> TRef (ty a)
      TMut a -> TMut (ty a)
      TForall vs es b -> TForall vs es (ty b)
      _ -> t

-- | Built-in effects and their operations, in operation-number order (the native runtime
-- numbers operations this way, then user operations in declaration order). Unhandled, @out@
-- prints a number and a newline, @putc@ one byte, @putBytes@ an @Array u8@'s bytes, @getc@ reads one byte of input (-1 at its
-- end), the MMIO operations access device memory and the Hart operations the processor's
-- control registers (freestanding targets only: @csrRead@ and @csrSet@ take mstatus, mie, mip
-- or mcause; @csrSet@ sets the bits given; @wfi@ sleeps until an enabled interrupt is
-- pending), and the Files
-- operations read and write files: @openFile@ takes a path's bytes and gives a handle to read
-- (-1 if it can't be opened), @readByte@ a byte (-1 at the end); @createFile@ (emptied) and
-- @appendFile@ give one to write, @writeBytes@ writes bytes (how many, or -1); @closeFile@
-- releases a handle (hosted targets only). "std.file" wraps them. The Net operations are thin socket calls on IPv4 TCP (hosted
-- targets only; elsewhere they fail): "std.loop" builds its event loop on them.
builtinEffects :: [(String, [(String, Ty, Ty)])]
builtinEffects =
  [ (ioE, [("out", TInt i64, TUnit), ("putc", TInt u8, TUnit), ("putBytes", TData "Array" [TInt u8], TUnit)])
  , (inputE, [("getc", TUnit, TInt i64)])
  , ( mmioE
    , [ ("read8", TInt usize, TInt u8)
      , ("read32", TInt usize, TInt u32)
      , ("write8", TPair (TInt usize) (TInt u8), TUnit)
      , ("write32", TPair (TInt usize) (TInt u32), TUnit)
      ]
    )
  , ( hartE
    , [ ("csrRead", TInt usize, TInt usize)
      , ("csrSet", TPair (TInt usize) (TInt usize), TUnit)
      , ("wfi", TUnit, TUnit)
      ]
    )
  , (sharedE, [("%cellLoad", TInt usize, TInt usize), ("%cellStore", TPair (TInt usize) (TInt usize), TUnit)])
  , ( filesE
    , [ ("openFile", TData "Array" [TInt u8], TInt i64)
      , ("readByte", TInt i64, TInt i64)
      , ("closeFile", TInt i64, TUnit)
      , ("createFile", TData "Array" [TInt u8], TInt i64)
      , ("appendFile", TData "Array" [TInt u8], TInt i64)
      , ("writeBytes", TPair (TInt i64) (TData "Array" [TInt u8]), TInt i64)
      , ("readAllBytes", TInt i64, TData "Array" [TInt u8])
      ]
    )
  , ( netE
    , [ ("tcpListen", TPair (TInt u32) (TInt u16), TInt i64) -- address (0: any), port (0: any free) → fd or -1
      , ("sockPort", TInt i64, TInt i64) -- a listener's port
      , ("tcpAccept", TInt i64, TInt i64) -- a waiting connection's fd, or -1
      , ("tcpConnect", TPair (TInt u32) (TInt u16), TInt i64) -- fd or -1
      , ("sockSend", TPair (TInt i64) (TPair (TData "Array" [TInt u8]) (TInt i64)), TInt i64) -- (fd, (bytes, from)): how many it took without waiting, or -1
      , ("sockRecv", TInt i64, TData "Array" [TInt u8]) -- what has arrived; empty: closed
      , ("sockClose", TInt i64, TUnit)
      , ("pollWait", TPair (TData "Array" [TInt i32]) (TInt i64), TInt i64) -- fd · 4 + 1 (read) + 2 (write), timeout in ms (-1: none) → index · 4 + readable + 2 · writable, -1 (timed out), or -2 (can't wait)
      , ("clockMs", TUnit, TInt i64) -- milliseconds, monotonic
      ]
    )
  ]

-- | The definition the RISC-V runtime calls for each interrupt, with mcause; it returns with
-- mret. Kept alive like main.
interruptDef :: String
interruptDef = "interrupt"

-- | The definition "Keel.Infer" makes for @task t priority p on irq m@: @%task:p:m:t@, a
-- λ calling t. The RISC-V runtime calls it when the PLIC raises source m. Kept alive like main.
taskDef :: String -> Integer -> Integer -> String
taskDef t p m = "%task:" ++ show p ++ ":" ++ show m ++ ":" ++ t

-- | Priority, PLIC source and task of a 'taskDef' name.
taskOf :: String -> Maybe (Integer, Integer, String)
taskOf f = case (take 6 f, break (== ':') (drop 6 f)) of
  ("%task:", (p, _ : rest)) | (m, _ : t) <- break (== ':') rest -> Just (read p, read m, t)
  _ -> Nothing

-- | Definitions the runtime calls: def interrupt and the tasks' definitions.
isHandler :: String -> Bool
isHandler f = f == interruptDef || take 6 f == "%task:"

-- | Operations whose argument is a pair of words that a call writes out, @write8(a, v)@:
-- they take it in two registers, with no heap pair, unless a handler takes the operation.
registerPairOps :: [String]
registerPairOps = ["write8", "write32", "csrSet", "%cellStore"]

-- | Cells (spec/surface.md) are word slots in one static area, in declaration order: each
-- cell's first slot, element type and array length.
cellSlots :: [Decl] -> M.Map String (Integer, IntTy, Maybe Integer)
cellSlots decls = M.fromList (zip names (zip3 (scanl (+) 0 sizes) tys lens))
  where
    cells = [(n, i, len) | Cell n i len _ <- decls]
    names = [n | (n, _, _) <- cells]
    tys = [i | (_, i, _) <- cells]
    lens = [len | (_, _, len) <- cells]
    sizes = [fromMaybe 1 len | (_, _, len) <- cells]

-- | A queue's cells (spec/surface.md, "Queues"), for a message type with at most k fields:
-- the interrupt alone writes head, lost, the tags and the fields, main alone writes tail and
-- seen, so each word has one writer and needs no lock.
queueCells :: String -> Integer -> Int -> [Decl]
queueCells q n k =
  [Cell (q ++ "%" ++ c) u32 Nothing 0 | c <- ["head", "tail", "lost", "seen"]]
    ++ Cell (q ++ "%tag") u32 (Just n) 0
    : [Cell (q ++ "%f" ++ show i) usize (Just n) 0 | i <- [0 .. k - 1]]

-- | The cell area's initial words, slot by slot.
cellInits :: [Decl] -> [Integer]
cellInits decls = concat [replicate (fromInteger (fromMaybe 1 len)) v | Cell _ _ len v <- decls]

-- | A built-in operation's number: its place in 'builtinEffects' (user operations follow).
opNumber :: String -> Int
opNumber op = fromMaybe (error ("not a built-in operation: " ++ op)) (elemIndex op [o | (_, os) <- builtinEffects, (o, _, _) <- os])

-- | The Net operations, in order: the last built-in operations (the runtimes dispatch on
-- @>= opNumber "tcpListen"@).
netOpNames :: [String]
netOpNames = [o | (l, os) <- builtinEffects, l == netE, (o, _, _) <- os]

-- | Built-in data: @data Option a = None | Some(a)@, the result of @+?@.
optionDecl :: Decl
optionDecl = Data False "Option" ["a"] [("None", []), ("Some", [TVar "a"])]

-- | The data type whose values print as @[a, b]@: the one with just the constructors that list
-- syntax builds, @Nil@ and @Cons(a, itself)@. Constructor names are unique, so there is one at most.
listData :: [Decl] -> Maybe String
listData decls = case [d | Data _ d ps cs <- decls, isList (TData d (map TVar ps)) cs] of
  d : _ -> Just d
  [] -> Nothing
  where
    isList self cs = case cs of
      [("Nil", []), ("Cons", [_, TBox t])] -> t == self
      [("Cons", [_, TBox t]), ("Nil", [])] -> t == self
      _ -> False

-- | Built-in data: @Array a@, with no constructors (see 'ArrayOp'). Declared so kinds work as
-- for any data type: an array is linear if its elements are.
arrayDecl :: Decl
arrayDecl = Data False "Array" ["a"] []

-- | Built-in linear thread task handle and channel endpoints (opaque runtime pointers).
taskDecl, senderDecl, receiverDecl :: Decl
taskDecl = Data True "Task" ["a"] []
senderDecl = Data True "Sender" ["a"] []
receiverDecl = Data True "Receiver" ["a"] []

builtinDataDecls :: [Decl]
builtinDataDecls = [optionDecl, arrayDecl, taskDecl, senderDecl, receiverDecl]
