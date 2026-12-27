/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Refinement
public import Mathlib.Analysis.Calculus.Taylor

/-! # A fourth-derivative criterion for the centered sampling defect -/

@[expose] public section

namespace YoungInterference.Sampling

noncomputable section
open Set Native Amplitude Refinement C19Core.CoarseGraining

private theorem cubic_remainder (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (M : ℝ)
    (_hM : 0 ≤ M) (x b : ℝ) (h₄ : ∀ y ∈ uIcc x (x + b), |iteratedDeriv 4 f y| ≤ M) :
    |f (x + b) -
      (f x + b * iteratedDeriv 1 f x + b ^ 2 / 2 * iteratedDeriv 2 f x+
        b ^ 3 / 6 * iteratedDeriv 3 f x)| ≤ M * |b| ^ 4 / 24 := by
  by_cases hb : b = 0
  · simp [hb]
  have hn : x ≠ x + b := by intro he; exact hb (by linarith)
  obtain ⟨y, hy, hr⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hn hf.contDiffOn
  have hiter (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k f (uIcc x (x + b)) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn)
      ((hf.of_le (by exact_mod_cast hk)).contDiffAt) left_mem_uIcc
  have ht : taylorWithinEval f 3 (uIcc x (x + b)) x (x + b) =
      f x + b * iteratedDeriv 1 f x + b ^ 2 / 2 * iteratedDeriv 2 f x + b ^ 3 / 6
        * iteratedDeriv 3 f x := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_sub_cancel_left,
      hiter 0 (by decide), hiter 1 (by decide), hiter 2 (by decide), hiter 3 (by decide),
      iteratedDeriv_zero, smul_eq_mul]
    norm_num
    ring
  rw [ht, show x + b - x = b by ring] at hr
  rw [hr, abs_div, abs_mul, abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h₄ y (uIoo_subset_uIcc_self hy)) (by positivity)) (by norm_num)

theorem symmetric_remainder (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (M : ℝ)
    (hM : 0 ≤ M) (x b : ℝ)
    (h₄ : ∀ y ∈ uIcc (x - b) (x + b), |iteratedDeriv 4 f y| ≤ M) :
    |f (x + b) + f (x - b) - 2 * f x - b ^ 2 * iteratedDeriv 2 f x| ≤ (M / 12) * b ^ 4 := by
  let p := fun u : ℝ => f x + u * iteratedDeriv 1 f x + u ^ 2 / 2 * iteratedDeriv 2 f x+
    u ^ 3 / 6 * iteratedDeriv 3 f x
  have hm : x ∈ uIcc (x - b) (x + b) := by
    by_cases hb : 0 ≤ b
    · rw [uIcc_of_le (by linarith : x - b ≤ x + b)]
      exact ⟨by linarith, by linarith⟩
    · rw [uIcc_of_ge (by linarith : x + b ≤ x - b)]
      exact ⟨by linarith, by linarith⟩
  have h₁ : |f (x + b) - p b| ≤ M * |b| ^ 4 / 24 :=
    cubic_remainder f hf M hM x b (fun y hy => h₄ y (uIcc_subset_uIcc hm right_mem_uIcc hy))
  have h₂ : |f (x - b) - p (-b)| ≤ M * |b| ^ 4 / 24 := by
    have hh (y : ℝ) (hy : y ∈ uIcc x (x + -b)) : |iteratedDeriv 4 f y| ≤ M := by
      rw [← sub_eq_add_neg] at hy
      exact h₄ y (uIcc_subset_uIcc hm left_mem_uIcc hy)
    simpa only [sub_eq_add_neg, abs_neg] using cubic_remainder f hf M hM x (-b) hh
  have he : f (x + b) + f (x - b) - 2 * f x - b ^ 2 * iteratedDeriv 2 f x =
      (f (x + b) - p b) + (f (x - b) - p (-b)) := by
    unfold p
    ring
  rw [he]
  calc
    _ ≤ M * |b| ^ 4 / 24 + M * |b| ^ 4 / 24 := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by rw [show |b| ^ 4 = b ^ 4 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      pow_mul, sq_abs]]; ring

/-- A compatible directional line is specified by the three samples, its
curvature, and fourth-derivative bound. Its error certificate is derived. -/
structure LineSample (left mid right second M s : ℝ) where
  /-- A single smooth directional curve through the three reference samples. -/
  trace : ℝ → ℝ
  smooth : ContDiff ℝ 4 trace
  left_value : trace (-s) = left
  center_value : trace 0 = mid
  right_value : trace s = right
  curvature : iteratedDeriv 2 trace 0 = second
  fourth : ∀ y ∈ uIcc (-s) s, |iteratedDeriv 4 trace y| ≤ M

theorem LineSample.error {l m r q M s : ℝ} (p : LineSample l m r q M s) (hM : 0 ≤ M) :
    |r + l - 2 * m - s ^ 2 * q| ≤ (M / 12) * s ^ 4 := by
  have h₄ (y : ℝ) (hy : y ∈ uIcc (0 - s) (0 + s)) : |iteratedDeriv 4 p.trace y| ≤ M :=
    p.fourth y (by simpa using hy)
  simpa [p.right_value, p.left_value, p.center_value, p.curvature] using
    symmetric_remainder p.trace p.smooth M hM 0 s h₄

/-- On a specified physical mesh the temporal and directional wave
curvatures supply a derived residual bound; an assumed residual is
unnecessary once these independent samples are provided. -/
theorem sampled_residual {N : ℕ} (h eps Mx Mt : ℝ) (hx0 : 0 ≤ Mx) (ht0 : 0 ≤ Mt)
    (u : ℕ → Scalar N) (H : ℕ → Torus N → Hessian) (n : ℕ)
    (space : ∀ x v,
      LineSample (u (n + 1) (shift x (LeanDirac.c19Reverse v))) (u (n + 1) x)
        (u (n + 1) (shift x v)) (directionalCurvature (H n x) v) Mx eps)
    (time : ∀ x, LineSample (u n x) (u (n + 1) x) (u (n + 2) x)
      (12 * trace (H n x)) Mt (h * eps)) (x : Torus N) :
    |positionResidual h u n x| ≤ ((Mt / 12) * h ^ 4 + 2 * h ^ 2 * Mx) * eps ^ 4 := by
  have hs : SpatialTaylor (periodicGeometry N) eps (Mx / 12) (u (n + 1)) (H n) := by
    intro i v
    exact (space i v).error hx0
  have ht (i : Torus N) :
      |(u (n + 2) i - u (n + 1) i) - (u (n + 1) i - u n i) - (h * eps) ^ 2 * (12 * trace (H n i))| ≤
        (Mt / 12) * (h * eps) ^ 4 := by
    convert (time i).error ht0 using 2; ring
  refine (residual_bound h eps (Mx / 12) (Mt / 12) u H n hs ht x).trans_eq ?_
  ring


section CompactDirections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative_on_affine_line (F : E → ℝ) (x v : E) (n : ℕ) (a : ℝ)
    (hF : ContDiffAt ℝ n F (x + a • v)) :
    iteratedDeriv n (fun b : ℝ => F (x + b • v)) a =
      iteratedFDeriv ℝ n F (x + a • v) (fun _ => v) := by
  let A : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hA (b : ℝ) : A b = b • v := by simp [A, ContinuousLinearMap.smulRight_apply]
  let G : E → ℝ := fun y => F (x + y)
  have hG : ContDiffAt ℝ n G (A a) := by
    apply ContDiffAt.comp (A a)
    · simpa [hA] using hF
    · fun_prop
  obtain ⟨U, hU, hGU⟩ := hG.contDiffOn le_rfl (by simp)
  obtain ⟨S, hSU, hS, ha⟩ := mem_nhds_iff.mp hU
  have hpre : IsOpen (A ⁻¹' S) := hS.preimage A.continuous
  have hp : a ∈ A ⁻¹' S := ha
  have he := A.iteratedFDerivWithin_comp_right (hGU.mono hSU) hS.uniqueDiffOn
    hpre.uniqueDiffOn ha (i := n) (by simp)
  rw [iteratedFDerivWithin_of_isOpen n hpre hp, iteratedFDerivWithin_of_isOpen n hS ha] at he
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n (G ∘ A) a (fun _ => (1 : ℝ)) = _
  rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ n (fun y => F (x + y)) (A a) _ = _
  rw [iteratedFDeriv_comp_add_left]
  simp [hA]

/-- A single constant bounds all fourth line derivatives in directions of
norm at most one on a fixed compact physical region. -/
theorem compact_fourth_derivative_bound (F : E → ℝ) (K : Set E) (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffAt ℝ 4 F y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v a, x + a • v ∈ K → ‖v‖ ≤ 1 →
      |iteratedDeriv 4 (fun b : ℝ => F (x + b • v)) a| ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ 4 F) K := fun y hy =>
    ((hF y hy).continuousAt_iteratedFDeriv (k := 4) (by norm_num)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x v a hx hv => ?_⟩
  rw [derivative_on_affine_line F x v 4 a (hF _ hx), ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 4 F (x + a • v)).unit_le_opNorm ?_).trans
    ((hC _ hx).trans (le_max_left _ _))
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => hv)

end CompactDirections

end
end YoungInterference.Sampling
