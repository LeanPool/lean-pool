/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Regularity of the two penalty profiles (pl:1066–1072). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

private theorem upper_zero_sqrt_pos {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    0 < Real.sqrt (lam ^ 2 + s ^ 2) :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _))

private theorem upper_zero_abs_le_sqrt (lam s : ℝ) : |s| ≤ Real.sqrt (lam ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem upper_zero_abs_div_sqrt_le_one {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    |s / Real.sqrt (lam ^ 2 + s ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (upper_zero_sqrt_pos hlam s)]
  exact (div_le_one (upper_zero_sqrt_pos hlam s)).mpr (upper_zero_abs_le_sqrt lam s)

private theorem upper_zero_sqrt_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (lam ^ 2 + x ^ 2)) (s / Real.sqrt (lam ^ 2 + s ^ 2)) s := by
  have hsq := ((hasDerivAt_id s).pow 2).const_add (lam ^ 2)
  have h := hsq.sqrt (show lam ^ 2 + s ^ 2 ≠ 0 from
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)).ne')
  convert h using 1
  · funext x
    simp only [Pi.pow_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [(upper_zero_sqrt_pos hlam s).ne']

private theorem upper_zero_ratio_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x : ℝ => x / Real.sqrt (lam ^ 2 + x ^ 2))
      (lam ^ 2 / Real.sqrt (lam ^ 2 + s ^ 2) ^ 3) s := by
  let R := Real.sqrt (lam ^ 2 + s ^ 2)
  have hR : 0 < R := upper_zero_sqrt_pos hlam s
  have hR2 : R ^ 2 = lam ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have h := (hasDerivAt_id s).div (upper_zero_sqrt_hasDerivAt hlam s) hR.ne'
  convert h using 1
  · rfl
  · change lam ^ 2 / R ^ 3 = (1 * R - s * (s / R)) / R ^ 2
    field_simp
    nlinarith only [hR2]

private theorem upper_zero_ratio_deriv_le {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lam ^ 2 / Real.sqrt (lam ^ 2 + s ^ 2) ^ 3 ≤ 1 / lam := by
  have hR := upper_zero_sqrt_pos hlam s
  have hlamR : lam ≤ Real.sqrt (lam ^ 2 + s ^ 2) := by
    have h := upper_zero_abs_le_sqrt s lam
    rwa [abs_of_pos hlam, add_comm] at h
  have hc := pow_le_pow_left₀ hlam.le hlamR 3
  apply (div_le_div_iff₀ (pow_pos hR 3) hlam).mpr
  rw [one_mul]
  simpa only [pow_succ _ 2] using hc

private theorem upper_zero_affine_sqrt_deriv {lam A B : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x)
      (A * (s / Real.sqrt (lam ^ 2 + s ^ 2)) + B) s :=
  ((upper_zero_sqrt_hasDerivAt hlam s).const_mul A).add (hasDerivAt_const_mul B)

private theorem upper_zero_affine_sqrt_estimates {lam A B L H : ℝ} (hlam : 0 < lam)
    (hA : 0 < A) (hL : A + |B| ≤ L) (hH : A / lam ≤ H) :
    StrictConvexOn ℝ univ (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) ∧
      (∀ s : ℝ, |deriv (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) s| ≤ L) ∧
      ∀ s r : ℝ, |deriv (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) s -
        deriv (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) r| ≤ H * |s - r| := by
  let F : ℝ → ℝ := fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x
  have hD (s : ℝ) := upper_zero_affine_sqrt_deriv (A := A) (B := B) hlam s
  have hD' : deriv F = fun s => A * (s / Real.sqrt (lam ^ 2 + s ^ 2)) + B :=
    funext fun s => (hD s).deriv
  have hD2 (s : ℝ) : HasDerivAt (deriv F)
      (A * (lam ^ 2 / Real.sqrt (lam ^ 2 + s ^ 2) ^ 3)) s := by
    rw [hD']
    exact ((upper_zero_ratio_hasDerivAt hlam s).const_mul A).add_const B
  change StrictConvexOn ℝ univ F ∧ (∀ s, |deriv F s| ≤ L) ∧
    ∀ s r, |deriv F s - deriv F r| ≤ H * |s - r|
  refine ⟨?_, ?_, ?_⟩
  · apply strictConvexOn_univ_of_deriv2_pos (show Continuous F from
      continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt)
    intro s
    change 0 < deriv (deriv F) s
    rw [(hD2 s).deriv]
    exact mul_pos hA (div_pos (sq_pos_of_pos hlam) (pow_pos (upper_zero_sqrt_pos hlam s) _))
  · intro s
    rw [hD']
    refine (abs_add_le _ _).trans ((add_le_add_left ?_ _).trans hL)
    rw [abs_mul, abs_of_pos hA]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (upper_zero_abs_div_sqrt_le_one hlam s) hA.le
  · intro s r
    have hdif (x : ℝ) (_ : x ∈ (univ : Set ℝ)) := (hD2 x).differentiableAt
    have hbound (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖deriv (deriv F) x‖ ≤ H := by
      rw [(hD2 x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (upper_zero_ratio_deriv_le hlam x) hA.le).trans
        (by rwa [mul_one_div])
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdif hbound convex_univ (mem_univ r) (mem_univ s)


private theorem upper_zero_sqrt_coefficients (μ : PtNorm 1) (mode : ScPenaltyChoice)
    (lam p wQ : ℝ) (i : Fin 2) :
    ∃ a b : ℝ, upperPenalty μ mode lam p wQ i =
      fun s => a * Real.sqrt (lam ^ 2 + s ^ 2) + b * s := by
  cases mode with
  | symm M =>
      refine ⟨M, 0, funext fun s => ?_⟩
      simp only [upperPenalty, scPenSym, zero_mul, add_zero]
  | asymm δ =>
      refine ⟨wQ * (μ.val (pt2 0 1) - δ), -(wQ * ((if i = 0 then 1 else -1) * p)),
        funext fun s => ?_⟩
      simp only [upperPenalty, scPenAsym]
      ring

theorem upper_zero_penalty_regular (μ : PtNorm 1) (mode : ScPenaltyChoice)
    (lam p wQ L : ℝ) (hlam : 0 < lam) (i : Fin 2)
    (hφ : ∀ s, |s| / 2 ≤ upperPenalty μ mode lam p wQ i s)
    (hL : ∀ s, |deriv (upperPenalty μ mode lam p wQ i) s| ≤ L) :
    StrictConvexOn ℝ univ (upperPenalty μ mode lam p wQ i) ∧
    (∀ s, HasDerivAt (upperPenalty μ mode lam p wQ i)
      (deriv (upperPenalty μ mode lam p wQ i) s) s) ∧
    ∀ s t, |deriv (upperPenalty μ mode lam p wQ i) s -
      deriv (upperPenalty μ mode lam p wQ i) t| ≤ (2 * L / lam) * |s - t| := by
  obtain ⟨a, b, he⟩ := upper_zero_sqrt_coefficients μ mode lam p wQ i
  rw [he] at hφ hL ⊢
  let f (s : ℝ) := a * Real.sqrt (lam ^ 2 + s ^ 2) + b * s
  change (∀ s, |s| / 2 ≤ f s) at hφ
  change (∀ s, |deriv f s| ≤ L) at hL
  have hd (s : ℝ) : HasDerivAt f (a * (s / Real.sqrt (lam ^ 2 + s ^ 2)) + b) s :=
    ((upper_zero_sqrt_hasDerivAt hlam s).const_mul a).add (hasDerivAt_const_mul b)
  let R := Real.sqrt (lam ^ 2 + lam ^ 2)
  have hR : 0 < R := upper_zero_sqrt_pos hlam lam
  have hRle : R ≤ 2 * lam := by
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [sq_nonneg lam]⟩)
  have ha : 0 < a := by
    have hp := hφ lam
    have hn := hφ (-lam)
    simp only [f, neg_sq, abs_of_pos hlam, abs_neg, mul_neg] at hp hn
    change lam / 2 ≤ a * R + b * lam at hp
    change lam / 2 ≤ a * R + -(b * lam) at hn
    exact pos_of_mul_pos_left (show 0 < a * R by linarith only [hp, hn, hlam]) hR.le
  have haL : a ≤ 2 * L := by
    have hp := (abs_le.mp (hL lam)).2
    have hn := (abs_le.mp (hL (-lam))).1
    rw [(hd lam).deriv] at hp
    rw [(hd (-lam)).deriv, neg_sq, neg_div] at hn
    change a * (lam / R) + b ≤ L at hp
    change -L ≤ a * -(lam / R) + b at hn
    have hhalf : 1 / 2 ≤ lam / R := (le_div_iff₀ hR).mpr (by linarith only [hRle])
    linarith only [hp, hn, mul_le_mul_of_nonneg_left hhalf ha.le]
  obtain ⟨hc, _, hlip⟩ := upper_zero_affine_sqrt_estimates (B := b) (L := a + |b|)
    hlam ha le_rfl (div_le_div_of_nonneg_right haL hlam.le)
  exact ⟨hc, fun s => (hd s).deriv ▸ hd s, hlip⟩

end FPPCurvature
