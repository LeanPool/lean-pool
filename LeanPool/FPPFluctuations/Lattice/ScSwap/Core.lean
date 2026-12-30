/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second differences at reciprocal slopes

For small displacements the reciprocal map transports an affine support and
reverses the two sides of the chart. For larger displacements a uniform
strict-convexity gap gives the comparison. See `scales.tex`, lines 169–175.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem scSwap_exists_support (μ : PtNorm 1) (t : ℝ) :
    ∃ b : ℝ, ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s := by
  have hc := slopeCost_convexOn μ
  have ht : t ∈ interior (univ : Set ℝ) := by rw [interior_univ]; exact mem_univ t
  refine ⟨derivWithin (slopeCost μ) (Ioi t) t, fun s => ?_⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hs := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ _) ht hst).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
    linarith only [hs]
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := hc.rightDeriv_le_slope_of_mem_interior ht (mem_univ _) hts
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
    linarith only [hs]

private def scSwap_remainder (μ : PtNorm 1) (t b w : ℝ) : ℝ :=
  slopeCost μ (t + w) - slopeCost μ t - b * w

private theorem scSwap_remainder_contract (μ : PtNorm 1) {t b : ℝ}
    (hb : ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s)
    (w : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    scSwap_remainder μ t b (q * w) ≤ scSwap_remainder μ t b w := by
  have h := (slopeCost_convexOn μ).2 (mem_univ (t + w)) (mem_univ t)
    hq (sub_nonneg.mpr hq') (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show q * (t + w) + (1 - q) * t = t + q * w by ring] at h
  have hcontract : scSwap_remainder μ t b (q * w) ≤ q * scSwap_remainder μ t b w := by
    unfold scSwap_remainder
    linarith only [h]
  exact hcontract.trans (mul_le_of_le_one_left (tangentRemainder_bounds μ hb w).1 hq')

private theorem scSwap_reciprocal_displacement {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    v⁻¹ - t = -(t * (v - t⁻¹) / v) := by
  field_simp [ht.ne', hv.ne']
  ring

/-- Subtracting the transported support from `g(v)` on the positive half-line. -/
private theorem scSwap_reciprocal_remainder (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (b : ℝ) :
    slopeCost μ v - slopeCost μ t⁻¹ - (slopeCost μ t - b * t) * (v - t⁻¹) =
      v * scSwap_remainder μ t b (v⁻¹ - t) := by
  have hg (x : ℝ) (hx : 0 < x) : slopeCost μ x = x * slopeCost μ x⁻¹ := by
    simpa only [abs_of_pos hx] using slopeCost_eq_abs_mul_slopeCost_inv μ hswap hrefl hx.ne'
  rw [scSwap_remainder, add_sub_cancel, hg v hv, hg t⁻¹ (inv_pos.mpr ht), inv_inv]
  field_simp [ht.ne', hv.ne']
  ring

private theorem scSwap_inv_mem {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) 4) :
    t⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  constructor
  · rw [← one_div]
    exact (le_div_iff₀ ht₀).2 (by linarith only [ht.2])
  · rw [← one_div]
    exact (div_le_iff₀ ht₀).2 (by linarith only [ht.1])

private theorem scSwap_secondDiff_small (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {t u : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) 4) (hu : 0 < u) (hu' : u ≤ 1 / 8) :
    (1 / 8 : ℝ) * secondDiff μ t ((1 / 20) * u) ≤ secondDiff μ t⁻¹ u := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨ha, ha'⟩ := scSwap_inv_mem ht
  obtain ⟨b, hb⟩ := scSwap_exists_support μ t
  -- Both reciprocal endpoints lie between 1/8 and 5.
  let p := t⁻¹ + u
  let m := t⁻¹ - u
  have hp : (1 / 8 : ℝ) ≤ p := by dsimp only [p]; linarith only [ha, hu]
  have hm : (1 / 8 : ℝ) ≤ m := by dsimp only [m]; linarith only [ha, hu']
  have hp' : p ≤ 5 := by dsimp only [p]; linarith only [ha', hu']
  have hm' : m ≤ 5 := by dsimp only [m]; linarith only [ha', hu]
  have hp₀ : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hden : 0 < 20 * t := mul_pos (by norm_num) ht₀
  have hq (v : ℝ) (hv : 0 < v) (hv' : v ≤ 5) : 0 ≤ v / (20 * t) ∧ v / (20 * t) ≤ 1 :=
    ⟨div_nonneg hv.le hden.le, (div_le_one hden).2 (by linarith only [hv', ht.1])⟩
  have hpdisp : p / (20 * t) * (p⁻¹ - t) = -((1 / 20) * u) := by
    rw [scSwap_reciprocal_displacement ht₀ hp₀, show p - t⁻¹ = u by dsimp only [p]; ring]
    field_simp [hp₀.ne', ht₀.ne']
  have hmdisp : m / (20 * t) * (m⁻¹ - t) = (1 / 20) * u := by
    rw [scSwap_reciprocal_displacement ht₀ hm₀, show m - t⁻¹ = -u by dsimp only [m]; ring]
    field_simp [hm₀.ne', ht₀.ne']
  have hprod (v : ℝ) (hv : (1 / 8 : ℝ) ≤ v) (hv' : v ≤ 5) (w : ℝ)
      (hw : v / (20 * t) * (v⁻¹ - t) = w) :
      (1 / 8 : ℝ) * scSwap_remainder μ t b w ≤
        slopeCost μ v - slopeCost μ t⁻¹ - (slopeCost μ t - b * t) * (v - t⁻¹) := by
    have hv₀ : 0 < v := lt_of_lt_of_le (by norm_num) hv
    obtain ⟨hq₀, hq₁⟩ := hq v hv₀ hv'
    have hc := scSwap_remainder_contract μ hb (v⁻¹ - t) hq₀ hq₁
    rw [hw] at hc
    rw [scSwap_reciprocal_remainder μ hswap hrefl ht₀ hv₀]
    exact (mul_le_mul_of_nonneg_left hc (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hv (tangentRemainder_bounds μ hb _).1)
  have hplus := hprod p hp hp' _ hpdisp
  have hminus := hprod m hm hm' _ hmdisp
  dsimp only [p, m, scSwap_remainder] at hplus hminus
  rw [← sub_eq_add_neg] at hplus
  unfold secondDiff
  linarith only [hplus, hminus]

private theorem scSwap_secondDiff_large (μ : PtNorm 1) {c : ℝ}
    (hc : ∀ t : ℝ, |t| ≤ 4 → c ≤ secondDiff μ t (1 / 8))
    {t u : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) 4) (hu : 1 / 8 ≤ u) :
    (8 * c) * u ≤ secondDiff μ t⁻¹ u := by
  obtain ⟨ha, ha'⟩ := scSwap_inv_mem ht
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hr : 1 ≤ 8 * u := by linarith only [hu]
  have h := secondDiff_div_le μ t⁻¹ hu₀.le hr
  rw [show u / (8 * u) = (1 / 8 : ℝ) by field_simp [hu₀.ne']] at h
  have hnonneg : 0 ≤ t⁻¹ := by linarith only [ha]
  have hc' := hc t⁻¹ (by simpa only [abs_of_nonneg hnonneg] using ha')
  calc
    (8 * c) * u = c * (8 * u) := by ring
    _ ≤ secondDiff μ t⁻¹ u := (le_div_iff₀ (mul_pos (by norm_num) hu₀)).mp (hc'.trans h)

/-- The reciprocal chart controls the second difference at a fixed smaller radius. -/
theorem scSwap_secondDiff_inv (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈ Icc (1 / 4 : ℝ) 4, ∀ u : ℝ, 0 < u →
      c₂ * secondDiff μ t (c₁ * u) ≤ secondDiff μ t⁻¹ u := by
  obtain ⟨c, hc, hgap⟩ := exists_le_secondDiff_of_strictConvex μ hS 4 (1 / 8) (by norm_num)
  let M := μ.val (pt2 0 1)
  have hM : 0 ≤ M := apply_nonneg _ _
  have hM' : 0 < 1 + M := by linarith only [hM]
  refine ⟨1 / 20, min (1 / 8) (8 * c / (1 + M)), by norm_num,
    lt_min (by norm_num) (div_pos (mul_pos (by norm_num) hc) hM'), ?_⟩
  intro t ht u hu
  by_cases hu' : u ≤ 1 / 8
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (secondDiff_nonneg μ t _)).trans
      (scSwap_secondDiff_small μ hswap hrefl ht hu hu')
  · have hsmall : (1 / 20 : ℝ) * u ≤ u := by linarith only [hu]
    have hupper : secondDiff μ t ((1 / 20) * u) ≤ (1 + M) * u := by
      calc
        _ ≤ M * ((1 / 20) * u) := by
          simpa only [abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 20) hu)] using
            secondDiff_le_mul_abs μ t ((1 / 20) * u)
        _ ≤ M * u := mul_le_mul_of_nonneg_left hsmall hM
        _ ≤ (1 + M) * u := mul_le_mul_of_nonneg_right (by linarith) hu.le
    calc
      _ ≤ (8 * c / (1 + M)) * secondDiff μ t ((1 / 20) * u) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (secondDiff_nonneg μ t _)
      _ ≤ (8 * c / (1 + M)) * ((1 + M) * u) :=
        mul_le_mul_of_nonneg_left hupper (div_nonneg (mul_nonneg (by norm_num) hc.le) hM'.le)
      _ = (8 * c) * u := by rw [← mul_assoc, div_mul_cancel₀ _ hM'.ne']
      _ ≤ secondDiff μ t⁻¹ u := scSwap_secondDiff_large μ hgap ht (le_of_not_ge hu')

end FPPLattice
