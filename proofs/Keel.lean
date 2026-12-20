import Keel.Syntax
import Keel.Typing
import Keel.Semantics
import Keel.Theorems
import Keel.Layout
import Keel.Linearity
import Keel.K2.Soundness
import Keel.K2.Examples

/-! The theorems of spec/core.md §1.5 (λK₁) and §2.6 (λK₂). Building prints the axioms each one
rests on. -/

#print axioms Keel.preservation
#print axioms Keel.noStuck
#print axioms Keel.typeSoundness
#print axioms Keel.linearity
#print axioms Keel.finiteLayout
#print axioms Keel.K2.typeSoundness₂
#print axioms Keel.K2.effectSoundness
