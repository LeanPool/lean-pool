/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.C109Prime31PhysicalSurvivor

/-! C109 Prime31 Survivor Row for the selected C109 scope. -/

@[expose] public section


namespace C109DRE21.Prime31Closure
open Polynomial Matrix
open C109DRE20
open CXS6106n.ObservationSeparation
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31JointPairNecessity
open C109DRE20.PhysicalJointPair
open C109DRE20.PhysicalFirstElimination
open C109DRE20.PhysicalSecondElimination
open C109DRE21.Prime31Data C109DRE21.Prime31Rows
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The joint row is necessary for an arbitrary physical survivor before u is
known. Ell is nonzero by literal fixture arithmetic; lambda is NOT assumed. -/
theorem prime_survivor_row_is_necessary (m : PhysicalTwoPort n E)
    (hc : Compatible31 PRIME31 m) : survivorF.eval (m.B 0 3) = 0 := by
  have hn := prime_numerator_at_survivor m hc
  exact physical_sourceF_recovered_zero PRIME31 m hc prime_nonflat
    (all_signal_guards 0) x0 q0 z0 (m.B 0 3) hn ell0_ne 0 3 (by decide)

end
end C109DRE21.Prime31Closure
