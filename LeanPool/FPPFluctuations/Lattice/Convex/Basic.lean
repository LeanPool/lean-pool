/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity and scale comparisons in the slope chart

The norm restricted to the slope chart is convex and Lipschitz. Its symmetric
second differences inherit convexity, giving the comparisons in
`scales.tex`, Lemma `scalelem`, and `intrinsic.tex`, equation `wbound`.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem convex_pt2_sub (x y : ℝ) :
    pt2 1 x - pt2 1 y = (x - y) • pt2 0 1 := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change (1 : ℝ) - 1 = (x - y) * 0
    ring
  · apply PiLp.ext
    intro i
    change x - y = (x - y) * 1
    ring

private theorem convex_pt2_combo (x y a b : ℝ) (hab : a + b = 1) :
    pt2 1 (a * x + b * y) = a • pt2 1 x + b • pt2 1 y := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change (1 : ℝ) = a * 1 + b * 1
    simpa only [mul_one] using hab.symm
  · rfl

theorem slopeCost_convexOn (μ : PtNorm 1) : ConvexOn ℝ univ (slopeCost μ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simpa only [slopeCost, smul_eq_mul, convex_pt2_combo x y a b hab] using
    μ.val.convexOn.2 (mem_univ (pt2 1 x)) (mem_univ (pt2 1 y)) ha hb hab

theorem abs_slopeCost_sub_le (μ : PtNorm 1) (s t : ℝ) :
    |slopeCost μ s - slopeCost μ t| ≤ μ.val (pt2 0 1) * |s - t| := by
  calc
    _ ≤ μ.val (pt2 1 s - pt2 1 t) := μ.val.norm_sub_map_le_sub _ _
    _ = _ := by rw [convex_pt2_sub, map_smul_eq_mul, Real.norm_eq_abs, mul_comm]

private theorem convex_pt2_smul (a x y : ℝ) : a • pt2 x y = pt2 (a * x) (a * y) := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> rfl

/-- `g(t) = |t| g(1/t)` (scales.tex l.172), from the lattice symmetries (LD-SYM's
`timeConstant_swap`, `timeConstant_refl` supply `hswap`, `hrefl` for the time constant). -/
theorem slopeCost_eq_abs_mul_slopeCost_inv (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) {t : ℝ} (ht : t ≠ 0) :
    slopeCost μ t = |t| * slopeCost μ t⁻¹ := by
  have hpos (s : ℝ) (hs : 0 < s) : slopeCost μ s = s * slopeCost μ s⁻¹ := by
    change μ.val (pt2 1 s) = s * μ.val (pt2 1 s⁻¹)
    calc
      μ.val (pt2 1 s) = μ.val (pt2 s 1) := hswap 1 s
      _ = μ.val (s • pt2 1 s⁻¹) := by
        rw [convex_pt2_smul, mul_one, mul_inv_cancel₀ hs.ne']
      _ = s * μ.val (pt2 1 s⁻¹) := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hs]
  rcases ht.lt_or_gt with h | h
  · change μ.val (pt2 1 t) = |t| * μ.val (pt2 1 t⁻¹)
    rw [hrefl 1 t, abs_of_neg h, hrefl 1 t⁻¹]
    simpa only [slopeCost, inv_neg] using hpos (-t) (neg_pos.mpr h)
  · rw [abs_of_pos h]
    exact hpos t h

theorem secondDiff_nonneg (μ : PtNorm 1) (t u : ℝ) : 0 ≤ secondDiff μ t u := by
  have h := (slopeCost_convexOn μ).2 (mem_univ (t + u)) (mem_univ (t - u))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * (t + u) + 1 / 2 * (t - u) = t by ring] at h
  unfold secondDiff
  linarith only [h]

theorem secondDiff_neg_right (μ : PtNorm 1) (t u : ℝ) : secondDiff μ t (-u) = secondDiff μ t u := by
  rw [secondDiff, secondDiff, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

theorem secondDiff_zero_right (μ : PtNorm 1) (t : ℝ) : secondDiff μ t 0 = 0 := by
  rw [secondDiff, add_zero, sub_zero]
  ring

theorem secondDiff_convexOn (μ : PtNorm 1) (t : ℝ) : ConvexOn ℝ univ (secondDiff μ t) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hplus : a * (t + x) + b * (t + y) = t + (a * x + b * y) := calc
    _ = (a + b) * t + (a * x + b * y) := by ring
    _ = _ := by rw [hab, one_mul]
  have hminus : a * (t - x) + b * (t - y) = t - (a * x + b * y) := calc
    _ = (a + b) * t - (a * x + b * y) := by ring
    _ = _ := by rw [hab, one_mul]
  have hp := (slopeCost_convexOn μ).2 (mem_univ (t + x)) (mem_univ (t + y)) ha hb hab
  have hm := (slopeCost_convexOn μ).2 (mem_univ (t - x)) (mem_univ (t - y)) ha hb hab
  simp only [smul_eq_mul, hplus] at hp
  simp only [smul_eq_mul, hminus] at hm
  have ht := congrArg (fun c : ℝ => c * slopeCost μ t) hab
  simp only [add_mul, one_mul] at ht
  simp only [smul_eq_mul, secondDiff]
  linarith only [hp, hm, ht]

private theorem secondDiff_le_ratio_mul (μ : PtNorm 1) (t : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    secondDiff μ t x ≤ (x / y) * secondDiff μ t y := by
  have ha := div_nonneg hx hy.le
  have hb : 0 ≤ 1 - x / y := sub_nonneg.mpr ((div_le_one hy).2 hxy)
  have h := (secondDiff_convexOn μ t).2 (mem_univ y) (mem_univ (0 : ℝ)) ha hb (by ring)
  simpa only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hy.ne',
    secondDiff_zero_right] using h

theorem secondDiff_monotoneOn (μ : PtNorm 1) (t : ℝ) : MonotoneOn (secondDiff μ t) (Ici 0) := by
  intro x hx y _ hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact le_rfl
  · have hy := (mem_Ici.mp hx).trans_lt hxy
    exact (secondDiff_le_ratio_mul μ t hx hy hxy.le).trans
      (mul_le_of_le_one_left (secondDiff_nonneg μ t y) ((div_le_one hy).2 hxy.le))

theorem secondDiff_le_mul_abs (μ : PtNorm 1) (t u : ℝ) :
    secondDiff μ t u ≤ μ.val (pt2 0 1) * |u| := by
  have hp := (le_abs_self (slopeCost μ (t + u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t + u) t)
  have hm := (le_abs_self (slopeCost μ (t - u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t - u) t)
  rw [add_sub_cancel_left] at hp
  rw [sub_sub_cancel_left, abs_neg] at hm
  unfold secondDiff
  linarith only [hp, hm]

theorem abs_mul_sub_le_secondDiff (μ : PtNorm 1) (t u : ℝ) :
    |u| * μ.val (pt2 0 1) - 2 * slopeCost μ t ≤ secondDiff μ t u := by
  have h := map_add_le_add μ.val (pt2 1 (t + u)) (-pt2 1 (t - u))
  rw [← sub_eq_add_neg, convex_pt2_sub, map_smul_eq_mul, Real.norm_eq_abs, map_neg_eq_map,
    show t + u - (t - u) = 2 * u by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have ht : 0 ≤ slopeCost μ t := apply_nonneg _ _
  unfold secondDiff slopeCost at *
  linarith only [h, ht]

/-- `d_t(u/r) ≤ d_t(u)/r` (scales.tex l.152). -/
theorem secondDiff_div_le (μ : PtNorm 1) (t : ℝ) {u r : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) :
    secondDiff μ t (u / r) ≤ secondDiff μ t u / r := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  rcases hu.eq_or_lt with heq | hu
  · rw [← heq, zero_div, secondDiff_zero_right, zero_div]
  · have h := secondDiff_le_ratio_mul μ t (div_nonneg hu.le hr₀.le) hu
      (div_le_self hu.le hr)
    convert h using 1
    field_simp [hu.ne', hr₀.ne']

/-- intrinsic.tex eq. `wbound`, first part: `R² ≤ w ≤ Q R` when `n d_t(R²/n) = R ≤ Q = n d_t(w/n)`
(no strict convexity needed; apply with `R = scaleR μ n t` by LD-R's `scaleR_spec`). -/
theorem sq_le_and_le_mul_of_secondDiff_eq (μ : PtNorm 1) {t n R Q w : ℝ} (hn : 0 < n)
    (hR : 0 < R) (hRQ : R ≤ Q) (hw : 0 < w) (hReq : n * secondDiff μ t (R ^ 2 / n) = R)
    (hweq : n * secondDiff μ t (w / n) = Q) : R ^ 2 ≤ w ∧ w ≤ Q * R := by
  have hR' : 0 < R ^ 2 / n := div_pos (pow_pos hR _) hn
  have hw' : 0 < w / n := div_pos hw hn
  have hRd : 0 < secondDiff μ t (R ^ 2 / n) := by
    rw [← hReq] at hR
    exact pos_of_mul_pos_right hR hn.le
  have hle : R ^ 2 ≤ w := by
    by_contra! hlt
    have hlt' := div_lt_div_of_pos_right hlt hn
    have hc := secondDiff_le_ratio_mul μ t hw'.le hR' hlt'.le
    have hstrict := mul_lt_of_lt_one_left hRd ((div_lt_one hR').2 hlt')
    have hscaled := mul_lt_mul_of_pos_left (hc.trans_lt hstrict) hn
    rw [hweq, hReq] at hscaled
    exact hscaled.not_ge hRQ
  refine ⟨hle, ?_⟩
  have hc := secondDiff_le_ratio_mul μ t hR'.le hw' (div_le_div_of_nonneg_right hle hn.le)
  have hrdiv : secondDiff μ t (R ^ 2 / n) = R / n := (eq_div_iff hn.ne').2 (by
    simpa only [mul_comm] using hReq)
  have hwdiv : secondDiff μ t (w / n) = Q / n := (eq_div_iff hn.ne').2 (by
    simpa only [mul_comm] using hweq)
  rw [hrdiv, hwdiv, div_div_div_cancel_right₀ hn.ne', ← mul_div_assoc] at hc
  have hscaled := (div_le_div_iff_of_pos_right hn).mp hc
  have hcross : R * w ≤ R ^ 2 * Q := by
    exact (le_div_iff₀ hw).mp (by simpa only [div_mul_eq_mul_div] using hscaled)
  apply le_of_mul_le_mul_left _ hR
  calc
    R * w ≤ R ^ 2 * Q := hcross
    _ = R * (Q * R) := by ring

/-- regularity.tex l.526: at `s = u/d_t(u)²` the value `R = u/d_t(u)` solves the scale equation
`s d_t(R²/s) = R` (so `R = scaleR μ s t` by LD-R's `scaleR_unique`). -/
theorem mul_secondDiff_sq_div_eq (μ : PtNorm 1) (t : ℝ) {u : ℝ} (hu : 0 < u)
    (hd : 0 < secondDiff μ t u) :
    u / secondDiff μ t u ^ 2 * secondDiff μ t ((u / secondDiff μ t u) ^ 2 /
      (u / secondDiff μ t u ^ 2)) = u / secondDiff μ t u := by
  rw [show (u / secondDiff μ t u) ^ 2 / (u / secondDiff μ t u ^ 2) = u by
    field_simp [hu.ne', hd.ne']]
  field_simp

end FPPLattice
