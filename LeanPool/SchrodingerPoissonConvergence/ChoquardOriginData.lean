/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardOriginSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Continuous shooting data at a common radius -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Finset
noncomputable section

private theorem choquard_coeff_continuous (n : ℕ) :
    Continuous (fun a => (choquardOriginCoeff a n).1) ∧
    Continuous (fun a => (choquardOriginCoeff a n).2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      constructor
      · show Continuous (fun a : ℝ => (choquardOriginCoeff a 0).1)
        simp only [choquardOriginCoeff]
        change Continuous (id : ℝ → ℝ)
        exact continuous_id
      · simpa only [choquardOriginCoeff] using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    | succ n =>
      have hW : Continuous (fun a => ∑ j : Fin (n + 1),
          (choquardOriginCoeff a j).2 * (choquardOriginCoeff a (n - j.val)).1) := by
        apply continuous_finsetSum
        intro j _
        have hj := j.isLt
        exact ((ih j hj).2.mul (ih _ (by omega)).1)
      have hU : Continuous (fun a => ∑ j : Fin (n + 1),
          (choquardOriginCoeff a j).1 * (choquardOriginCoeff a (n - j.val)).1) := by
        apply continuous_finsetSum
        intro j _
        have hj := j.isLt
        exact ((ih j hj).1.mul (ih _ (by omega)).1)
      constructor
      · conv =>
          enter [1, a, 1]
          rw [choquardOriginCoeff]
        exact (hW.sub (ih n (Nat.lt_succ_self n)).1).div_const _
      · conv =>
          enter [1, a, 1]
          rw [choquardOriginCoeff]
        exact hU.div_const _

private theorem continuous_origin_series (M s : ℝ) (hM : 1 ≤ M) (hs : M * |s| < 1)
    (f : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (f n))
    (hb : ∀ n a, a ∈ Icc (-M) M → |f n a| ≤ M ^ (n + 1)) :
    ContinuousOn (fun a => ∑' n, f n a * s ^ n) (Icc (-M) M) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hsum := (summable_geometric_of_lt_one (mul_nonneg hM₀ (abs_nonneg s)) hs).mul_left M
  apply continuousOn_tsum (f := fun n a => f n a * s ^ n) (u := fun n => M * (M * |s|) ^ n)
    (fun n => ((hc n).mul continuous_const).continuousOn) hsum
  intro n a ha
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ M ^ (n + 1) * |s| ^ n := mul_le_mul_of_nonneg_right (hb n a ha) (by positivity)
    _ = _ := by rw [pow_succ, mul_pow]; ring

private theorem continuous_origin_slope (M s : ℝ) (hM : 1 ≤ M) (hs : M * |s| < 1)
    (f : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (f n))
    (hb : ∀ n a, a ∈ Icc (-M) M → |f n a| ≤ M ^ (n + 1)) :
    ContinuousOn (fun a => ∑' n : ℕ, ((n : ℝ) + 1) * f (n + 1) a * s ^ n) (Icc (-M) M) := by
  let q := M * |s|
  have hq : ‖q‖ < 1 := by
    change ‖M * |s|‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hs
  have hconst : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_norm_lt_one hq
  have hlinear : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hq)
  have hsum : Summable (fun n : ℕ => M ^ 2 * (((n : ℝ) + 1) * q ^ n)) := by
    simpa only [add_mul, one_mul] using (hlinear.add hconst).mul_left (M ^ 2)
  apply continuousOn_tsum (f := fun (n : ℕ) a => ((n : ℝ) + 1) * f (n + 1) a * s ^ n)
    (u := fun (n : ℕ) => M ^ 2 * (((n : ℝ) + 1) * q ^ n))
    (fun n => ((continuous_const.mul (hc (n + 1))).mul continuous_const).continuousOn) hsum
  intro n a ha
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hn, abs_pow]
  calc
    _ ≤ (((n : ℝ) + 1) * M ^ (n + 2)) * |s| ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb (n + 1) a ha) hn) (by positivity)
    _ = _ := by dsimp only [q]; rw [mul_pow, pow_add]; ring

/-- At a fixed squared radius within the common convergence disk, the
    matter and potential values and their radial-coordinate slopes are
    continuous in the central amplitude. -/
theorem choquard_origin_data_continuous (M s : ℝ) (hM : 1 ≤ M) (hs : M * |s| < 1) :
    ContinuousOn (fun a => (choquardOriginSeries a s).1) (Icc (-M) M) ∧
    ContinuousOn (fun a => (choquardOriginSeries a s).2) (Icc (-M) M) ∧
    ContinuousOn (fun a => deriv (fun z => (choquardOriginSeries a z).1) s) (Icc (-M) M) ∧
    ContinuousOn (fun a => deriv (fun z => (choquardOriginSeries a z).2) s) (Icc (-M) M) := by
  have hU (n : ℕ) (a : ℝ) (ha : a ∈ Icc (-M) M) :=
    (choquard_origin_coeff_bound a M hM (abs_le.mpr ha) n).1
  have hW (n : ℕ) (a : ℝ) (ha : a ∈ Icc (-M) M) :=
    (choquard_origin_coeff_bound a M hM (abs_le.mpr ha) n).2
  refine ⟨continuous_origin_series M s hM hs _ (fun n => (choquard_coeff_continuous n).1) hU,
    continuous_origin_series M s hM hs _ (fun n => (choquard_coeff_continuous n).2) hW, ?_, ?_⟩
  · exact (continuous_origin_slope M s hM hs _ (fun n => (choquard_coeff_continuous n).1) hU).congr
      (fun a ha => (choquard_origin_series_derivatives a M hM (abs_le.mpr ha) s hs).1.deriv)
  · exact (continuous_origin_slope M s hM hs _ (fun n => (choquard_coeff_continuous n).2) hW).congr
      (fun a ha => (choquard_origin_series_derivatives a M hM (abs_le.mpr ha) s hs).2.deriv)

end
end C19SchrodingerPoisson
