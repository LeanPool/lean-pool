/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.C109Prime31SurvivorU

/-!
C109 / C109-review-026 DRE21: same-model first chart-coordinate recovery.
This is the source Closure's prime_forces_r with the source Recovery's
r0 definition expanded. The accepted u checkpoint is imported as the
current baseline, but r recovery itself only needs the accepted survivor
numerator and the checked literal ell guard. No compatible-model existence,
lambda guard, rational-competitor premise or fitted orientation is assumed.
-/

@[expose] public section

namespace C109DRE21.Prime31Closure
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.PhysicalFirstElimination
open C109DRE20.PhysicalSecondElimination
open C109DRE21.Prime31Data C109DRE21.Prime31Rows
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Recovery, not branch rejection, is where the checked nonzero ell is inverted.
The coordinate is physicalH m 1 / physicalH m 0 in the source edge order. -/
theorem prime_forces_r (m : PhysicalTwoPort n E)
    (hc : Compatible31 PRIME31 m) : physicalR m = (1580/1701 : ℝ) := by
  have h := physicalR_eq_sourceRecoveredR PRIME31 m hc prime_nonflat
    (all_signal_guards 0) x0 q0 z0 (m.B 0 3)
    (prime_numerator_at_survivor m hc) ell0_ne
  exact h.trans r0_exact

end
end C109DRE21.Prime31Closure
