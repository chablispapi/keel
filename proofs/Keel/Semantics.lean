import Keel.Typing

/-! λK₁ big-step call-by-value semantics over environments (spec/core.md §1.4). -/

namespace Keel

variable (S) in
inductive Val : Type where
  | int  : Int → Val
  | bool : Bool → Val
  | clo  {n} : Vec Val n → Tm S (n + 1) → Val   -- ⟨ρ, x, e⟩, for λ and λ° alike
  | con  : (d : S.Data) → (c : Idx (S.ncon d)) → Vec Val (S.arity d c) → Val
  | box  : Val → Val

variable {S : Sig}

abbrev Env (S : Sig) (n : Nat) := Vec (Val S) n

def δ : Op → Int → Int → Val S
  | .add, a, b => .int (a + b)
  | .sub, a, b => .int (a - b)
  | .mul, a, b => .int (a * b)
  | .eq,  a, b => .bool (decide (a = b))
  | .lt,  a, b => .bool (decide (a < b))

/-! The definitions' bodies. The spec's knot ρ_Σ is unrolled: a reference to f evaluates f's
body afresh in the empty environment. Bodies are closed, so this agrees with the knot. -/

variable (body : Bodies S) in
mutual
/-- `Eval body ρ e v` is ρ ⊢ e ⇓ v. -/
inductive Eval : Env S n → Tm S n → Val S → Type where
  | var   : Eval ρ (.var i) (ρ.lookup i)
  | glob  : Eval .nil (body f) v → Eval ρ (.glob f) v
  | lit   : Eval ρ (.lit m) (.int m)
  | tt    : Eval ρ .tt (.bool true)
  | ff    : Eval ρ .ff (.bool false)
  | op    : Eval ρ e₁ (.int a) → Eval ρ e₂ (.int b) → Eval ρ (.op o e₁ e₂) (δ o a b)
  | ifT   : Eval ρ e (.bool true) → Eval ρ e₁ v → Eval ρ (.if' e e₁ e₂) v
  | ifF   : Eval ρ e (.bool false) → Eval ρ e₂ v → Eval ρ (.if' e e₁ e₂) v
  | lam   : Eval ρ (.lam τ e) (.clo ρ e)
  | llam  : Eval ρ (.llam τ e) (.clo ρ e)
  /-- function first, then argument -/
  | app   {ρ' : Env S m} : Eval ρ e₁ (.clo ρ' e) → Eval ρ e₂ v₂ → Eval (v₂ ∷ ρ') e v
          → Eval ρ (.app e₁ e₂) v
  | let'  : Eval ρ e₁ v₁ → Eval (v₁ ∷ ρ) e₂ v → Eval ρ (.let' e₁ e₂) v
  | con   {es : Tms S n (S.arity d c)} : Evals ρ es vs → Eval ρ (.con d c es) (.con d c vs)
  | case  {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
          : Eval ρ e (.con d c vs) → alts c = .some b
          → Eval (vs.append ρ) b v → Eval ρ (.case e d alts dflt) v
  | case₀ {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
          : Eval ρ e (.con d c vs) → alts c = .none
          → dflt = .some e₀ → Eval ρ e₀ v → Eval ρ (.case e d alts dflt) v
  | box   : Eval ρ e v → Eval ρ (.box e) (.box v)
  | unbox : Eval ρ e (.box v) → Eval ρ (.unbox e) v
/-- left to right -/
inductive Evals : Env S n → Tms S n k → Vec (Val S) k → Type where
  | nil  : Evals ρ .nil .nil
  | cons : Eval ρ e v → Evals ρ es vs → Evals ρ (.cons e es) (v ∷ vs)
end

/-! A fuel-indexed evaluator. It tells a stuck term (a rule's premise about a value's shape
fails) from one that ran out of fuel, which the big-step relation can't. -/

inductive Res (A : Type) where
  | timeout | stuck
  | done : A → Res A

def Res.bind : Res A → (A → Res B) → Res B
  | .timeout, _ => .timeout
  | .stuck, _ => .stuck
  | .done a, f => f a

infixl:55 " >>= " => Res.bind

def arith : Op → Val S → Val S → Res (Val S)
  | o, .int a, .int b => .done (δ o a b)
  | _, _, _ => .stuck

def unbox' : Val S → Res (Val S)
  | .box v => .done v
  | _ => .stuck

/-- An evaluator one step down, which the helpers below call. -/
abbrev Ev (S : Sig) := ∀ {m}, Env S m → Tm S m → Res (Val S)

def apply (ev : Ev S) : Val S → Val S → Res (Val S)
  | .clo ρ e, v => ev (v ∷ ρ) e
  | _, _ => .stuck

def choose (ev : Ev S) (ρ : Env S n) (e₁ e₂ : Tm S n) : Val S → Res (Val S)
  | .bool true => ev ρ e₁
  | .bool false => ev ρ e₂
  | _ => .stuck

/-- The alternative for constructor `c` of `d`. -/
def matchCon (ev : Ev S) (ρ : Env S n) (alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c))
    (dflt : Br S n) (c : Idx (S.ncon d)) (vs : Vec (Val S) (S.arity d c)) : Res (Val S) :=
  match alts c with
  | .some b => ev (vs.append ρ) b
  | .none => match dflt with
    | .some e₀ => ev ρ e₀
    | .none => .stuck

def matchAlts (ev : Ev S) (ρ : Env S n) (d : S.Data)
    (alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)) (dflt : Br S n) : Val S → Res (Val S)
  | .con d' c vs => if h : d' = d then matchCon ev ρ alts dflt (h ▸ c) (by subst h; exact vs)
                    else .stuck
  | _ => .stuck

def evals (ev : Ev S) (ρ : Env S n) : Tms S n k → Res (Vec (Val S) k)
  | .nil => .done .nil
  | .cons e es => ev ρ e >>= fun v => evals ev ρ es >>= fun vs => .done (v ∷ vs)

def eval (body : Bodies S) : Nat → Env S n → Tm S n → Res (Val S)
  | 0, _, _ => .timeout
  | _ + 1, ρ, .var i => .done (ρ.lookup i)
  | k + 1, _, .glob f => eval body k .nil (body f)
  | _ + 1, _, .lit m => .done (.int m)
  | _ + 1, _, .tt => .done (.bool true)
  | _ + 1, _, .ff => .done (.bool false)
  | k + 1, ρ, .op o e₁ e₂ =>
      eval body k ρ e₁ >>= fun v₁ => eval body k ρ e₂ >>= fun v₂ => arith o v₁ v₂
  | k + 1, ρ, .if' e e₁ e₂ => eval body k ρ e >>= choose (eval body k) ρ e₁ e₂
  | _ + 1, ρ, .lam _ e => .done (.clo ρ e)
  | _ + 1, ρ, .llam _ e => .done (.clo ρ e)
  | k + 1, ρ, .app e₁ e₂ =>
      eval body k ρ e₁ >>= fun f => eval body k ρ e₂ >>= apply (eval body k) f
  | k + 1, ρ, .let' e₁ e₂ => eval body k ρ e₁ >>= fun v => eval body k (v ∷ ρ) e₂
  | k + 1, ρ, .con d c es => evals (eval body k) ρ es >>= fun vs => .done (.con d c vs)
  | k + 1, ρ, .case e d alts dflt => eval body k ρ e >>= matchAlts (eval body k) ρ d alts dflt
  | k + 1, ρ, .box e => eval body k ρ e >>= fun v => .done (.box v)
  | k + 1, ρ, .unbox e => eval body k ρ e >>= unbox'

end Keel
