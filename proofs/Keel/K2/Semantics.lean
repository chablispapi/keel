import Keel.K2.Typing

/-! λK₂ semantics (spec/core.md §2.5) as a fuel-indexed evaluator under a handler stack.

Evaluation produces a result and a trace of events: an operation caught by a frame of the
stack (with the trace of the clause that handled it), an `out` that no frame handles, or a
panic. A trace's top-level events are what escaped the term evaluated: operations caught by a
frame outside it, unhandled `out`s and panics. The events nested in a `caught` are the
clause's, which runs under the frames below the one that caught the operation. -/

namespace Keel.K2

variable (S) in
inductive Val : Type where
  | unit : Val
  | int  : Int → Val
  | bool : Bool → Val
  | clo  {n} : Vec Val n → Tm S (n + 1) → Val
  | con  : (d : S.Data) → (c : Idx (S.ncon d)) → Vec Val (S.arity d c) → Val
  | box  : Val → Val

variable {S : Sig}

abbrev Env (S : Sig) (n : Nat) := Vec (Val S) n

/-- A handler frame: its label, its clauses and the environment they close over. -/
structure Frame (S : Sig) where
  l   : S.Label
  m   : Nat
  cls : (o : Idx (S.nops l)) → Tm S (m + 1)
  ρ   : Env S m

/-- Innermost first. -/
abbrev Stack (S : Sig) := List (Frame S)

variable (S) in
inductive Event : Type where
  /-- Caught by the frame at `depth` (the number of frames below it); `inner` is what its
  clause did. -/
  | caught : S.Label → (depth : Nat) → (inner : List Event) → Event
  | out    : S.Label → Event
  | panic  : Event

def Event.label : Event S → S.Label
  | .caught l _ _ => l
  | .out l => l
  | .panic => S.panic

/-- The labels of the events that escaped. -/
def tops (T : List (Event S)) : List S.Label := T.map Event.label

def hasPanic : List (Event S) → Bool
  | [] => false
  | .panic :: _ => true
  | .caught _ _ inner :: t => hasPanic inner || hasPanic t
  | .out _ :: t => hasPanic t

/-- What a handler at depth `N` lets out of its body's trace: the clauses' events in place of
the operations it caught. -/
def promote (N : Nat) : List (Event S) → List (Event S)
  | [] => []
  | .caught l d inner :: t => if d = N then inner ++ promote N t else .caught l d inner :: promote N t
  | .out l :: t => .out l :: promote N t
  | .panic :: t => .panic :: promote N t

inductive Res (A : Type) where
  | timeout | stuck | panic
  | done : A → Res A

abbrev M (S : Sig) (A : Type) := List (Event S) × Res A

def ret (a : A) : M S A := ([], .done a)

def bindM : M S A → (A → M S B) → M S B
  | (t, .done a), f => (t ++ (f a).1, (f a).2)
  | (t, .timeout), _ => (t, .timeout)
  | (t, .stuck), _ => (t, .stuck)
  | (t, .panic), _ => (t, .panic)

infixl:55 " >>=ₘ " => bindM

/-- Checked arithmetic on the i64 range. -/
def inRange (r : Int) : Bool := decide (-2 ^ 63 ≤ r ∧ r < 2 ^ 63)

/-- The exact result of `⊕`, and whether checked arithmetic panics on it. -/
def opVal : Op → Int → Int → Val S
  | .add, a, b => .int (a + b)
  | .sub, a, b => .int (a - b)
  | .mul, a, b => .int (a * b)
  | .eq,  a, b => .bool (decide (a = b))
  | .lt,  a, b => .bool (decide (a < b))

def opPanics : Op → Int → Int → Bool
  | .add, a, b => !inRange (a + b)
  | .sub, a, b => !inRange (a - b)
  | .mul, a, b => !inRange (a * b)
  | .eq, _, _ | .lt, _, _ => false

def arith (o : Op) : Val S → Val S → M S (Val S)
  | .int a, .int b => if opPanics o a b then ([.panic], .panic) else ret (opVal o a b)
  | _, _ => ([], .stuck)

def unbox' : Val S → M S (Val S)
  | .box v => ret v
  | _ => ([], .stuck)

/-- The innermost frame for `l`: its clauses, their environment, and the frames below it. -/
def findFrame (l : S.Label) : Stack S
    → Option ((m : Nat) × ((o : Idx (S.nops l)) → Tm S (m + 1)) × Env S m × Stack S)
  | [] => none
  | f :: H => if h : f.l = l then some ⟨f.m, h ▸ f.cls, f.ρ, H⟩ else findFrame l H

/-- An evaluator one step down, which the helpers below call. -/
abbrev Ev (S : Sig) := ∀ {m}, Stack S → Env S m → Tm S m → M S (Val S)

def apply (ev : Ev S) (H : Stack S) : Val S → Val S → M S (Val S)
  | .clo ρ e, v => ev H (v ∷ ρ) e
  | _, _ => ([], .stuck)

def choose (ev : Ev S) (H : Stack S) (ρ : Env S n) (e₁ e₂ : Tm S n) : Val S → M S (Val S)
  | .bool true => ev H ρ e₁
  | .bool false => ev H ρ e₂
  | _ => ([], .stuck)

def matchCon (ev : Ev S) (H : Stack S) (ρ : Env S n)
    (alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)) (dflt : Br S n)
    (c : Idx (S.ncon d)) (vs : Vec (Val S) (S.arity d c)) : M S (Val S) :=
  match alts c with
  | .some b => ev H (vs.append ρ) b
  | .none => match dflt with
    | .some e₀ => ev H ρ e₀
    | .none => ([], .stuck)

def matchAlts (ev : Ev S) (H : Stack S) (ρ : Env S n) (d : S.Data)
    (alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)) (dflt : Br S n) : Val S → M S (Val S)
  | .con d' c vs => if h : d' = d then matchCon ev H ρ alts dflt (h ▸ c) (by subst h; exact vs)
                    else ([], .stuck)
  | _ => ([], .stuck)

/-- (Perform): the innermost frame for `l` catches the operation, and its clause runs under the
frames below it. With no frame, `IO` reaches the machine (`out`). -/
def doPerform (ev : Ev S) (H : Stack S) (l : S.Label) (o : Idx (S.nops l)) (v : Val S)
    : M S (Val S) :=
  match findFrame l H with
  | some ⟨_, cls, ρc, H₂⟩ => ([.caught l H₂.length (ev H₂ (v ∷ ρc) (cls o)).1],
                              (ev H₂ (v ∷ ρc) (cls o)).2)
  | none => if l = S.io then ([.out l], .done .unit) else ([], .stuck)

def evals (ev : Ev S) (H : Stack S) (ρ : Env S n) : Tms S n k → M S (Vec (Val S) k)
  | .nil => ret .nil
  | .cons e es => ev H ρ e >>=ₘ fun v => evals ev H ρ es >>=ₘ fun vs => ret (v ∷ vs)

def eval (body : Bodies S) : Nat → Stack S → Env S n → Tm S n → M S (Val S)
  | 0, _, _, _ => ([], .timeout)
  | _ + 1, _, ρ, .var i => ret (ρ.lookup i)
  | k + 1, H, _, .glob f => eval body k H .nil (body f)
  | _ + 1, _, _, .unit => ret .unit
  | _ + 1, _, _, .lit m => ret (.int m)
  | _ + 1, _, _, .tt => ret (.bool true)
  | _ + 1, _, _, .ff => ret (.bool false)
  | k + 1, H, ρ, .op o e₁ e₂ =>
      eval body k H ρ e₁ >>=ₘ fun v₁ => eval body k H ρ e₂ >>=ₘ fun v₂ => arith o v₁ v₂
  | k + 1, H, ρ, .if' e e₁ e₂ => eval body k H ρ e >>=ₘ choose (eval body k) H ρ e₁ e₂
  | _ + 1, _, ρ, .lam _ e => ret (.clo ρ e)
  | _ + 1, _, ρ, .llam _ e => ret (.clo ρ e)
  | k + 1, H, ρ, .app e₁ e₂ =>
      eval body k H ρ e₁ >>=ₘ fun f => eval body k H ρ e₂ >>=ₘ apply (eval body k) H f
  | k + 1, H, ρ, .let' e₁ e₂ => eval body k H ρ e₁ >>=ₘ fun v => eval body k H (v ∷ ρ) e₂
  | k + 1, H, ρ, .con d c es => evals (eval body k) H ρ es >>=ₘ fun vs => ret (.con d c vs)
  | k + 1, H, ρ, .case e d alts dflt =>
      eval body k H ρ e >>=ₘ matchAlts (eval body k) H ρ d alts dflt
  | k + 1, H, ρ, .box e => eval body k H ρ e >>=ₘ fun v => ret (.box v)
  | k + 1, H, ρ, .unbox e => eval body k H ρ e >>=ₘ unbox'
  | k + 1, H, ρ, .perform l o e => eval body k H ρ e >>=ₘ doPerform (eval body k) H l o
  | k + 1, H, ρ, .handle e l cls =>
      (promote H.length (eval body k (⟨l, _, cls, ρ⟩ :: H) ρ e).1,
       (eval body k (⟨l, _, cls, ρ⟩ :: H) ρ e).2)

end Keel.K2
