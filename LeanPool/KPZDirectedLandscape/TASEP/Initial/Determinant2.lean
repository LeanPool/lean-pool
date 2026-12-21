/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import Mathlib.Probability.ConditionalProbability

/-! A zero factor in each permutation term forces the Schütz determinant to vanish. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem schutz_det_of_forall_perm_zero {N : ℕ} (t : ℝ≥0) (y : Config N)
    (x : Fin N → ℤ)
    (h : ∀ σ : Equiv.Perm (Fin N), ∃ j : Fin N,
      schutzF (((σ j).val : ℤ) - j.val) t (x (σ j).rev - y.val j.rev) = 0) :
    schutzDet t y x = 0 := by
  let M := Matrix.of fun i j : Fin N =>
    schutzF ((i.val : ℤ) - j.val) t (x i.rev - y.val j.rev)
  change M.det = 0
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨j, hj⟩ := h σ
  have hprod : (∏ k : Fin N, M (σ k) k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw [hprod, smul_zero]

end KPZDirectedLandscape.TASEP
