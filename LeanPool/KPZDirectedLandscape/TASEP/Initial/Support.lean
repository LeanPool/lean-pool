/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant3
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.NegativeMode
import Mathlib.Probability.ConditionalProbability

/-! A coordinate below its start forces a zero rectangle in the upper-right
corner of the Schütz matrix, including the corner on the diagonal. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem schutz_corner_entry_zero {N : ℕ} (t : ℝ≥0) (y x : Config N) {k a b : Fin N}
    (hk : x.val k.rev < y.val k.rev) (ha : a ≤ k) (hb : k ≤ b) :
    schutzF ((a.val : ℤ) - b.val) t (x.val a.rev - y.val b.rev) = 0 := by
  have hx := tasep_rev_spacing x ha
  have hy := tasep_rev_spacing y hb
  have hab : a.val ≤ b.val := Fin.le_iff_val_le_val.mp (ha.trans hb)
  exact schutzF_eq_zero_of_lt (by omega) (by omega) t

end KPZDirectedLandscape.TASEP
