import Keel.Syntax
import Keel.Typing
import Keel.Semantics
import Keel.Theorems
import Keel.Layout
import Keel.Linearity

/-! The three theorems of spec/core.md §1.5. Building prints the axioms each one rests on. -/

#print axioms Keel.preservation
#print axioms Keel.noStuck
#print axioms Keel.typeSoundness
#print axioms Keel.linearity
#print axioms Keel.finiteLayout
