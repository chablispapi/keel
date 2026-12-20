import Keel.K2.Semantics

/-! Small λK₂ programs run by the evaluator, so that Theorems 1 and 4 are about a semantics
that does something: handlers catch operations, unhandled `out` escapes, overflow panics. -/

namespace Keel.K2.Examples

inductive L where
  | panic | io | mmio
  deriving DecidableEq

/-- `IO { out : i64 ⇒ Unit }` and `MMIO { read : i64 ⇒ i64 }`, with no data types. -/
def S : Sig where
  Data := Unit
  linear _ := false
  ncon _ := 0
  arity _ c := nomatch c
  Label := L
  fields _ c := nomatch c
  Glob := Empty
  gty g := nomatch g
  nops | .panic => 0 | .io => 1 | .mmio => 1
  opArg _ _ := .int
  opRes | .io, _ => .unit | .mmio, _ => .int | .panic, _ => .unit
  panic := .panic
  io := .io
  panic_nops := rfl
  io_unit _ := rfl

def body : Bodies S := fun g => nomatch g

def run (e : Tm S 0) : M S (Val S) := eval body 20 [] .nil e

def isInt (n : Int) : Res (Val S) → Bool
  | .done (.int m) => m == n
  | _ => false

def isUnit : Res (Val S) → Bool
  | .done .unit => true
  | _ => false

def isPanic : Res (Val S) → Bool
  | .panic => true
  | _ => false

def labels (e : Tm S 0) : List L := tops (run e).1

def read : Idx (S.nops .mmio) := .zero
def out : Idx (S.nops .io) := .zero

/-- The mock UART of §2.7, reduced to one `read`: the handler answers 1, nothing escapes. -/
def mockRead : Tm S 0 := .handle (.perform .mmio read (.lit 4)) .mmio fun _ => .lit 1

#guard isInt 1 (run mockRead).2 && labels mockRead == []

/-- `handle out(5) with IO { out x → out(x * 10) }`: the clause's `out` reaches the machine,
once. -/
def outTwice : Tm S 0 :=
  .handle (.perform .io out (.lit 5)) .io fun _ => .perform .io out (.op .mul (.var .zero) (.lit 10))

#guard isUnit (run outTwice).2 && labels outTwice == [.io]

-- An unhandled `out` escapes as itself.
#guard labels (.perform .io out (.lit 7)) == [.io]

/-- Checked overflow panics, and the panic is in the trace. -/
def overflow : Tm S 0 := .op .add (.lit (2 ^ 63 - 1)) (.lit 1)

#guard isPanic (run overflow).2 && labels overflow == [.panic]

/-- A panic inside a clause of an outer handler belongs to the clause, so it escapes the
`handle`, not the `perform` it answered. -/
def clausePanics : Tm S 0 := .handle (.perform .mmio read (.lit 0)) .mmio fun _ => .op .add (.lit (2 ^ 63 - 1)) (.lit 1)

#guard isPanic (run clausePanics).2 && labels clausePanics == [.panic]

end Keel.K2.Examples
