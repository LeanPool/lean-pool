/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Adapted.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport of niltests and their pointwise identities -/

@[expose] public noncomputable section
open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

theorem enlarged_budget {p : ℝ} (hp : 0 ≤ p) :
    p + (p + 3) ^ 11 ≤ (p + 12) ^ 12 := by
  have h1 : 1 ≤ p + 3 := by linarith
  have h2 : p + 3 ≤ (p + 3) ^ 11 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 11 by decide)
  calc
    _ ≤ (p + 3) ^ 11 * 2 := by linarith
    _ ≤ (p + 12) ^ 11 * (p + 12) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
        (by norm_num) (by positivity)
    _ = _ := by rw [← pow_succ]

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

namespace Control

variable (A : Control D p d) {w : σ → ℕ}

/-- Upper bound on metric distortion used to transport Lipschitz constants. -/
def factor (p : ℝ) : ℝ≥0 := ⟨exp ((p + 3) ^ 11), (exp_pos _).le⟩

/-- The orbit and the function on cosets are definitionally identical.
Only the metric changes. -/
def rebase (T : D.Niltest w) : A.model.Niltest w where
  orbit := T.orbit
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound * factor p
  norm_le := T.norm_le
  lipschitz := by
    let := A.model.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have ht : dist (T.observable x) (T.observable y) ≤
        (T.lipBound : ℝ) * @dist D.Space D.metricSpace.toDist x y := by
      let := D.metricSpace
      exact T.lipschitz.dist_le_mul x y
    rw [NNReal.coe_mul, mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (A.original_dist_le x y) T.lipBound.coe_nonneg)

theorem rebase_eval (T : D.Niltest w) (z : σ → ℤ) :
    (A.rebase T).eval z = T.eval z := rfl

theorem rebase_norm (T : D.Niltest w) :
    (A.rebase T).normBound = T.normBound := rfl

theorem rebase_complexity {T : D.Niltest w} (h : T.ComplexityLE p) :
    (A.rebase T).ComplexityLE ((p + 12) ^ 12) := by
  have hp := A.nonneg
  have he := enlarged_budget hp
  have hh : 1 ≤ exp ((p + 3) ^ 11) := Real.one_le_exp (by positivity)
  refine ⟨A.geometry.mono _ ((le_add_of_nonneg_left hp).trans he), ?_⟩
  change Real.log (2 + (T.normBound : ℝ) + (T.lipBound : ℝ) * exp ((p + 3) ^ 11)) ≤ _
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) * exp ((p + 3) ^ 11) := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) hh) _
    _ ≤ exp p * exp ((p + 3) ^ 11) :=
      mul_le_mul_of_nonneg_right (RationalFilteredNilmanifold.Niltest.observable_budget h)
        (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr he

end Control
end Chowla.Adapted
