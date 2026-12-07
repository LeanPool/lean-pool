/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLSupport
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite KL Separation
-/

@[expose] public section

namespace Agafonov.LetterDistribution
open Filter Topology
open scoped BigOperators ENNReal

/-- A pointwise logarithmic estimate that remains valid at zero empirical mass. -/
theorem two_mul_sub_sqrt_le_log {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    2*p - 2*Real.sqrt p*Real.sqrt q ≤ p * Real.log (p/q) := by
  by_cases hz : p = 0
  · simp [hz]
  · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
    have hlog : Real.log (p/q) = -2 * Real.log (Real.sqrt q / Real.sqrt p) := by
      rw [Real.log_div hz (ne_of_gt hq),
        Real.log_div (ne_of_gt hsq) (ne_of_gt hsp), Real.log_sqrt hq.le, Real.log_sqrt hp]
      ring
    have he : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
      rw [div_eq_mul_inv]
      field_simp [ne_of_gt hsp]
      nlinarith [Real.sq_sqrt hp]
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hsq hsp)) (by positivity : 0 ≤ 2*p)
    rw [hlog]
    nlinarith [he]

/-- Squared Hellinger separation is bounded by the natural-log KL sum. -/
theorem sqrt_distance_le_KL_sum {b : ℕ} (μ α : LetterDistribution b)
    (hα : α.FullSupport) :
    (∑ a, (Real.sqrt (μ.prob a) - Real.sqrt (α.prob a))^2) ≤
      ∑ a, μ.prob a * Real.log (μ.prob a / α.prob a) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => two_mul_sub_sqrt_le_log (μ.nonneg a) (hα a))
  have he : (∑ a, (Real.sqrt (μ.prob a) - Real.sqrt (α.prob a))^2) =
      ∑ a, (2*μ.prob a - 2*Real.sqrt (μ.prob a)*Real.sqrt (α.prob a)) := by
    have ht (a : Fin b) : (Real.sqrt (μ.prob a) - Real.sqrt (α.prob a))^2 =
        μ.prob a + α.prob a - 2*Real.sqrt (μ.prob a)*Real.sqrt (α.prob a) := by
      nlinarith [Real.sq_sqrt (μ.nonneg a), Real.sq_sqrt (α.nonneg a)]
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, μ.sum_eq_one, α.sum_eq_one]
    ring
  rw [he]
  exact h

theorem sqrt_coordinate_sq_le_KL {b : ℕ} (μ α : LetterDistribution b)
    (hα : α.FullSupport) (a : Fin b) :
    (Real.sqrt (μ.prob a) - Real.sqrt (α.prob a))^2 ≤
      (μ.klBits α).toReal * Real.log 2 := by
  have hfin : μ.klBits α ≠ ∞ := by
    rw [μ.klBits_of_fullSupport_right α hα]
    exact ENNReal.ofReal_ne_top
  rw [μ.klBits_finite_value α hfin, div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
  exact (Finset.single_le_sum
    (f := fun i => (Real.sqrt (μ.prob i) - Real.sqrt (α.prob i))^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ a)).trans
    (μ.sqrt_distance_le_KL_sum α hα)

/-- Vanishing finite-alphabet KL forces convergence of every coordinate.
No positivity of the approximating distributions is assumed. -/
theorem prob_tendsto_of_klBits_tendsto_zero {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (μ : ℕ → LetterDistribution b)
    (hμ : Tendsto (fun n => (μ n).klBits α) atTop (𝓝 0)) (a : Fin b) :
    Tendsto (fun n => (μ n).prob a) atTop (𝓝 (α.prob a)) := by
  have hreal : Tendsto (fun n => ((μ n).klBits α).toReal * Real.log 2)
      atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμ).mul_const (Real.log 2)
  have hs : Tendsto (fun n => (Real.sqrt ((μ n).prob a) - Real.sqrt (α.prob a))^2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => (μ n).sqrt_coordinate_sq_le_KL α hα a) hreal
  have habs : Tendsto (fun n => |Real.sqrt ((μ n).prob a) - Real.sqrt (α.prob a)|)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hs
  have hroot : Tendsto (fun n => Real.sqrt ((μ n).prob a))
      atTop (𝓝 (Real.sqrt (α.prob a))) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using habs)
  simpa only [Real.sq_sqrt (α.nonneg a), Real.sq_sqrt ((μ _).nonneg a)] using hroot.pow 2

end Agafonov.LetterDistribution
