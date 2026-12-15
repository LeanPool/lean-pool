/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Defs
public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The normalized symmetric difference and its Taylor estimate (`planar.tex`, lines 3298–3303).
The normalization in equation (23.14) uses the factor `n / Q ^ 3` on the dual second difference,
as specified by erratum PF-1 in the upstream `lean/ledger/PLANAR-FINDINGS.md`.
-/

public section

open Set
open CurvatureVariance FPPLattice

namespace FPPCurvature

private theorem iterate_normalization (μ : PtNorm 1) (n : ℕ) (t l : ℝ)
    (hQ : scaleR μ n t ≠ 0) (hl : l ≠ 0) :
    ((n : ℝ) / scaleR μ n t ^ 3) * dualSecondDiff μ (deriv (slopeCost μ) t) l =
      (dualProfileH μ n t (-(scaleR μ n t * l)) + dualProfileH μ n t (scaleR μ n t * l) -
        2 * dualProfileH μ n t 0) / (scaleR μ n t * l) ^ 2 := by
  let Q := scaleR μ n t
  have hplus : Q * l / Q = l := by
    rw [mul_comm]
    exact mul_div_cancel_right₀ l hQ
  have hminus : -(Q * l) / Q = -l := by rw [neg_div, hplus]
  unfold dualProfileH dualSecondDiff
  change _ = (((n : ℝ) / Q) * (_ - dualSlopeCost μ (_ + -(Q * l) / Q) - _) +
    ((n : ℝ) / Q) * (_ - dualSlopeCost μ (_ + Q * l / Q) - _) -
    2 * (((n : ℝ) / Q) * (_ - dualSlopeCost μ (_ + 0 / Q) - _))) / (Q * l) ^ 2
  rw [hplus, hminus, ← sub_eq_add_neg, zero_div, add_zero]
  dsimp only [Q] at hQ hl ⊢
  field_simp
  ring

private theorem iterate_taylor_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {C x : ℝ}
    (hC : ∀ y, |y| ≤ 1 → |iteratedDeriv 3 f y| ≤ C) (hx : x ≠ 0) (hb : |x| ≤ 1) :
    |f x - (f 0 + x * iteratedDeriv 1 f 0 + x ^ 2 / 2 * iteratedDeriv 2 f 0)| ≤
      C * |x| ^ 3 := by
  have hne : (0 : ℝ) ≠ x := Ne.symm hx
  obtain ⟨y, hy, hr⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne hf.contDiffOn
  have hd (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j f (uIcc 0 x) 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hf.contDiffAt.of_le (by exact_mod_cast hj)) left_mem_uIcc
  have hpoly : taylorWithinEval f 2 (uIcc 0 x) 0 x =
      f 0 + x * iteratedDeriv 1 f 0 + x ^ 2 / 2 * iteratedDeriv 2 f 0 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    rw [hd 1 (by decide), hd 2 (by decide)]
    simp only [Nat.cast_one, Nat.cast_zero, Nat.factorial_one, Nat.factorial_zero, sub_zero,
      zero_add, one_mul, inv_one, pow_one, smul_eq_mul]
    ring
  have hyb : |y| ≤ 1 := by
    rw [abs_le] at hb ⊢
    obtain ⟨hy₁, hy₂⟩ := hy
    exact ⟨(le_min (by norm_num) hb.1).trans hy₁.le, hy₂.le.trans (max_le (by norm_num) hb.2)⟩
  have hCn : 0 ≤ C := (abs_nonneg _).trans (hC y hyb)
  rw [← hpoly, hr]
  norm_num [abs_div, abs_mul, abs_pow]
  calc
    |iteratedDeriv 3 f y| * |x| ^ 3 / 6 ≤ C * |x| ^ 3 / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC y hyb) (by positivity)) (by
        norm_num)
    _ ≤ C * |x| ^ 3 := div_le_self (by positivity) (by norm_num)

/-- A uniform comparison on the chart controls its normalized symmetric differences. -/
theorem iterate_normalized_sub_curvature (μ : PtNorm 1) (n : ℕ) (t l : ℝ)
    (hQ : 0 < scaleR μ n t) (hl : 0 < l) (hw : scaleR μ n t * l ≤ 1)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (C E : ℝ)
    (hC : ∀ x, |x| ≤ 1 → |iteratedDeriv 3 f x| ≤ C)
    (hE : ∀ x, |x| ≤ 1 → |dualProfileH μ n t x - f x| ≤ E) :
    |((n : ℝ) / scaleR μ n t ^ 3) * dualSecondDiff μ (deriv (slopeCost μ) t) l -
      iteratedDeriv 2 f 0| ≤ 2 * C * (scaleR μ n t * l) + 4 * E / (scaleR μ n t * l) ^ 2 := by
  rw [iterate_normalization μ n t l hQ.ne' hl.ne']
  let w := scaleR μ n t * l
  have hwp : 0 < w := mul_pos hQ hl
  have hwa : |w| ≤ 1 := (abs_of_pos hwp).le.trans hw
  have hwna : |-w| ≤ 1 := (abs_neg w).le.trans hwa
  have hp := iterate_taylor_remainder hf hC hwp.ne' hwa
  have hm := iterate_taylor_remainder hf hC (neg_ne_zero.mpr hwp.ne') hwna
  rw [abs_neg, abs_of_pos hwp] at hm
  rw [abs_of_pos hwp] at hp
  have hplus := hE w hwa
  have hminus := hE (-w) hwna
  have hzero := hE 0 (by norm_num)
  rw [div_sub' (pow_ne_zero _ hwp.ne'), abs_div, abs_of_pos (pow_pos hwp _)]
  apply (div_le_iff₀ (pow_pos hwp _)).2
  have hcancel : (2 * C * w + 4 * E / w ^ 2) * w ^ 2 = 2 * C * w ^ 3 + 4 * E := by
    field_simp
  rw [hcancel]
  rw [abs_le] at hp hm hplus hminus hzero ⊢
  constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2, hplus.1, hplus.2,
    hminus.1, hminus.2, hzero.1, hzero.2]

end FPPCurvature
