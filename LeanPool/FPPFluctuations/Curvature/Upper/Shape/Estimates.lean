/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import Mathlib.Basic.Sign.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supporting slopes, secant bounds, and the tilted transverse gap (pl:876–905, 998–1001). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem upper_slope_even (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (t : ℝ) :
    slopeCost μ (-t) = slopeCost μ t :=
  (hrefl 1 t).symm

private theorem upper_slope_min (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (t : ℝ) :
    slopeCost μ 0 ≤ slopeCost μ t := by
  have hmid := (slopeCost_convexOn μ).2 (mem_univ t) (mem_univ (-t))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * t + 1 / 2 * (-t) = 0 by ring,
    upper_slope_even μ hrefl] at hmid
  linarith only [hmid]

private theorem upper_norm_midpoint_le (μ : PtNorm 1) (a b c d : ℝ) :
    μ.val (pt2 ((a + c) / 2) ((b + d) / 2)) ≤ (μ.val (pt2 a b) + μ.val (pt2 c d)) / 2 := by
  have hpt : (1 / 2 : ℝ) • pt2 a b + (1 / 2 : ℝ) • pt2 c d =
      pt2 ((a + c) / 2) ((b + d) / 2) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change 1 / 2 * a + 1 / 2 * c = (a + c) / 2
      ring
    · apply PiLp.ext
      intro i
      change 1 / 2 * b + 1 / 2 * d = (b + d) / 2
      ring
  have hmid := μ.val.convexOn.2 (mem_univ (pt2 a b)) (mem_univ (pt2 c d))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
  linarith only [hmid]

private theorem upper_support_at_one (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a)) (s : ℝ) :
    slopeCost μ 1 + (slopeCost μ 1 / 2) * (s - 1) ≤ slopeCost μ s := by
  -- The midpoint of a point and its swap lies on the diagonal.
  have hmid := upper_norm_midpoint_le μ 1 s s 1
  rw [hswap s 1, add_comm s 1] at hmid
  have hpt : pt2 ((1 + s) / 2) ((1 + s) / 2) = ((1 + s) / 2) • pt2 1 1 := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (1 + s) / 2 = (1 + s) / 2 * 1
      rw [mul_one]
    · apply PiLp.ext
      intro i
      change (1 + s) / 2 = (1 + s) / 2 * 1
      rw [mul_one]
  rw [hpt, map_smul_eq_mul, Real.norm_eq_abs] at hmid
  change |(1 + s) / 2| * slopeCost μ 1 ≤ (slopeCost μ s + slopeCost μ s) / 2 at hmid
  have h := mul_le_mul_of_nonneg_right (le_abs_self ((1 + s) / 2)) (apply_nonneg μ.val (pt2 1 1))
  change (1 + s) / 2 * slopeCost μ 1 ≤ |(1 + s) / 2| * slopeCost μ 1 at h
  linarith only [hmid, h]

private theorem upper_exists_support_nonneg (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ p₀ : ℝ, (∀ s : ℝ, slopeCost μ t + p₀ * (s - t) ≤ slopeCost μ s) ∧
      |p₀| ≤ slopeCost μ t - t * p₀ := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · refine ⟨0, fun s => ?_, ?_⟩
    · simpa only [zero_mul, add_zero] using upper_slope_min μ hrefl s
    · simpa only [abs_zero, mul_zero, sub_zero, slopeCost] using apply_nonneg μ.val (pt2 1 0)
  rcases ht₁.eq_or_lt with rfl | ht₁
  · refine ⟨slopeCost μ 1 / 2, upper_support_at_one μ hswap, ?_⟩
    have hnonneg : 0 ≤ slopeCost μ 1 := apply_nonneg _ _
    rw [abs_of_nonneg (div_nonneg hnonneg (by norm_num))]
    linarith only
  obtain ⟨p₀, hp₀⟩ := reg_exists_supporting_slope μ t
  refine ⟨p₀, hp₀, ?_⟩
  have hneg := hp₀ (-t)
  rw [upper_slope_even μ hrefl] at hneg
  have hp₀₀ : 0 ≤ p₀ := by
    by_contra! h
    have hprod := mul_pos_of_neg_of_neg h (show -t - t < 0 by linarith only [ht₀])
    linarith only [hneg, hprod]
  rw [abs_of_nonneg hp₀₀]
  -- The support inequality at the reciprocal slope compares the two components.
  have hswapCost := slopeCost_eq_abs_mul_slopeCost_inv μ hswap hrefl ht₀.ne'
  rw [abs_of_pos ht₀] at hswapCost
  have hcompare := mul_le_mul_of_nonneg_left (hp₀ t⁻¹) ht₀.le
  rw [← hswapCost] at hcompare
  have hmul : t * (slopeCost μ t + p₀ * (t⁻¹ - t)) =
      t * slopeCost μ t + p₀ * (1 - t * t) := by
    rw [mul_add, mul_left_comm t p₀, mul_sub, mul_inv_cancel₀ ht₀.ne']
  rw [hmul] at hcompare
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr ht₁)
  nlinarith only [hcompare]

/-- (u:support) (pl:902–905). -/
theorem exists_upperSupport (μ : PtNorm 1) (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ p₀ : ℝ, (∀ s : ℝ, slopeCost μ t + p₀ * (s - t) ≤ slopeCost μ s) ∧
      |p₀| ≤ slopeCost μ t - t * p₀ ∧ μ.val (pt2 0 1) / 2 ≤ slopeCost μ t - t * p₀ := by
  suffices hex : ∃ p₀ : ℝ, (∀ s : ℝ, slopeCost μ t + p₀ * (s - t) ≤ slopeCost μ s) ∧
      |p₀| ≤ slopeCost μ t - t * p₀ by
    obtain ⟨p₀, hp₀, hbound⟩ := hex
    refine ⟨p₀, hp₀, hbound, ?_⟩
    have hmin := upper_slope_min μ hrefl t
    change μ.val (pt2 1 0) ≤ slopeCost μ t at hmin
    rw [hswap 1 0] at hmin
    have hprod : t * p₀ ≤ |p₀| := by
      calc
        t * p₀ ≤ |t * p₀| := le_abs_self _
        _ = |t| * |p₀| := abs_mul _ _
        _ ≤ 1 * |p₀| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
        _ = |p₀| := one_mul _
    linarith only [hmin, hprod, hbound]
  by_cases ht₀ : 0 ≤ t
  · exact upper_exists_support_nonneg μ hswap hrefl t ht₀ ((le_abs_self t).trans ht)
  · obtain ⟨p₀, hp₀, hbound⟩ :=
      upper_exists_support_nonneg μ hswap hrefl (-t) (neg_nonneg.mpr (le_of_not_ge ht₀))
        ((neg_le_abs t).trans ht)
    rw [upper_slope_even μ hrefl] at hbound
    refine ⟨-p₀, fun s => ?_, ?_⟩
    · have h := hp₀ (-s)
      rw [upper_slope_even μ hrefl, upper_slope_even μ hrefl] at h
      linarith only [h]
    · simpa only [abs_neg, neg_mul, mul_neg, neg_neg] using hbound

/-- (u:wbd), deterministic last clause (pl:875–878): the two secants `p ± Q/w` are bounded by
`μ(e₂)`.
-/
theorem abs_symmSecant_add_secondDiff_div_le (μ : PtNorm 1) (t u : ℝ) (hu : 0 < u) :
    |symmSecant μ t u| + secondDiff μ t u / u ≤ μ.val (pt2 0 1) := by
  have hplus := (abs_le.mp (abs_slopeCost_sub_le μ (t + u) t)).2
  have hminus := (abs_le.mp (abs_slopeCost_sub_le μ (t - u) t)).2
  rw [add_sub_cancel_left, abs_of_pos hu] at hplus
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hu] at hminus
  have hscale : symmSecant μ t u * u = (slopeCost μ (t + u) - slopeCost μ (t - u)) / 2 := by
    unfold symmSecant
    field_simp [hu.ne']
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ hu
  · rw [neg_mul, sub_mul, div_mul_cancel₀ _ hu.ne', hscale, secondDiff]
    linarith only [hminus]
  · rw [hscale, sub_mul, div_mul_cancel₀ _ hu.ne', secondDiff]
    linarith only [hplus]

private theorem upper_slope_mono_abs (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) {a b : ℝ}
    (hab : |a| ≤ |b|) : slopeCost μ a ≤ slopeCost μ b := by
  have habs (x : ℝ) : slopeCost μ |x| = slopeCost μ x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, upper_slope_even μ hrefl]
  by_cases hb : b = 0
  · subst b
    rw [abs_zero] at hab
    rw [abs_nonpos_iff.mp hab]
  have hb' : 0 < |b| := abs_pos.mpr hb
  have hq : |a| / |b| ≤ 1 := (div_le_one₀ hb').mpr hab
  have h := (slopeCost_convexOn μ).2 (mem_univ (0 : ℝ)) (mem_univ |b|)
    (sub_nonneg.mpr hq) (div_nonneg (abs_nonneg a) hb'.le)
    (sub_add_cancel 1 (|a| / |b|))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hb'.ne', habs] at h
  have hmin := mul_le_mul_of_nonneg_left (upper_slope_min μ hrefl b) (sub_nonneg.mpr hq)
  linarith only [h, hmin]

/-- The symmetric secant has the sign of `t` (u:strict, pl:1001). -/
theorem symmSecant_mul_nonneg (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (t u : ℝ) (hu : 0 < u) : 0 ≤ t * symmSecant μ t u ∧ (t = 0 → symmSecant μ t u = 0) := by
  have hden : 0 ≤ 2 * u := mul_nonneg (by norm_num) hu.le
  constructor
  · rcases le_total 0 t with ht | ht
    · have harg : |t - u| ≤ |t + u| := by
        rw [abs_of_nonneg (add_nonneg ht hu.le), abs_le]
        constructor <;> linarith only [ht, hu]
      exact mul_nonneg ht (div_nonneg (sub_nonneg.mpr (upper_slope_mono_abs μ hrefl harg)) hden)
    · have harg : |t + u| ≤ |t - u| := by
        rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans hu.le)), abs_le]
        constructor <;> linarith only [ht, hu]
      exact mul_nonneg_of_nonpos_of_nonpos ht
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (upper_slope_mono_abs μ hrefl harg)) hden)
  · rintro rfl
    simp only [symmSecant, zero_add, zero_sub, upper_slope_even μ hrefl, sub_self, zero_div]

private theorem upper_point_corVtx (σ : ℤ) :
    point (corVtx σ 0 1) = pt2 (-(σ : ℝ)) 1 := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change ((0 - σ * 1 : ℤ) : ℝ) = -(σ : ℝ)
    simp only [mul_one, zero_sub, Int.cast_neg]
  · apply PiLp.ext
    intro i
    change ((1 : ℤ) : ℝ) = 1
    exact Int.cast_one

/-- (u:strict), tilted case (pl:998–1001): if `|p| > 7m/8` for the symmetric secant `p`, then `t ≠
0`
and in the chart `σ = sign t`, `v = (−σ, 1)`: `|ζ·v| ≤ μ(v) − 5m/8`. -/
theorem abs_upperForm_tilt_le (μ : PtNorm 1) (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (t u : ℝ) (ht : |t| ≤ 1) (hu : 0 < u)
    (hp : 7 / 8 * μ.val (pt2 0 1) < |symmSecant μ t u|) (σ : ℤ) (hσ : (σ : ℝ) = SignType.sign t) :
    t ≠ 0 ∧ 0 ≤ σ * t ∧
      |upperForm μ t (symmSecant μ t u) (point (corVtx σ 0 1))| ≤
        corVertical μ σ - 5 / 8 * μ.val (pt2 0 1) := by
  let m := μ.val (pt2 0 1)
  let p := symmSecant μ t u
  let A := slopeCost μ t - t * p
  change 7 / 8 * m < |p| at hp
  have hm : 0 ≤ m := apply_nonneg _ _
  have ⟨hsign, hzero⟩ := symmSecant_mul_nonneg μ hrefl t u hu
  have ht₀ : t ≠ 0 := by
    intro ht₀
    rw [show p = 0 from hzero ht₀, abs_zero] at hp
    linarith only [hp, hm]
  obtain ⟨p₀, hsupport, hp₀, _⟩ := exists_upperSupport μ hswap hrefl t ht
  have hbound : |p| + secondDiff μ t u / u ≤ m := abs_symmSecant_add_secondDiff_div_le μ t u hu
  have hd : 0 ≤ secondDiff μ t u / u := div_nonneg (secondDiff_nonneg μ t u) hu.le
  have hclose : |p - p₀| ≤ secondDiff μ t u / u := abs_symmSecant_sub_le μ hu hsupport
  have htri : |p| ≤ |p - p₀| + |p₀| := by
    simpa only [sub_add_cancel] using abs_add_le (p - p₀) p₀
  have hA₀ : slopeCost μ t - t * p₀ ≤ m := by
    have h := hsupport 0
    rw [show slopeCost μ 0 = m from hswap 1 0, zero_sub, mul_neg, ← sub_eq_add_neg] at h
    simpa only [mul_comm p₀ t] using h
  have hAclose : |A - (slopeCost μ t - t * p₀)| ≤ |p - p₀| := by
    rw [show A - (slopeCost μ t - t * p₀) = -(t * (p - p₀)) by dsimp only [A]; ring,
      abs_neg, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have hA := abs_le.mp hAclose
  -- The support and secant bounds put both coefficients within 3m/8 of each other.
  have hgap : abs (|p| - A) ≤ 3 / 8 * m := by
    apply abs_le.mpr
    constructor <;> linarith only [hp, hbound, hd, hclose, htri, hp₀, hA₀, hA.1, hA.2]
  have hvert : m ≤ corVertical μ σ := by
    rw [corVertical, upper_point_corVtx]
    have h := upper_norm_midpoint_le μ (-(σ : ℝ)) 1 (σ : ℝ) 1
    rw [show (-(σ : ℝ) + σ) / 2 = 0 by ring, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
    rw [hswap (σ : ℝ) 1, hrefl 1 (σ : ℝ), ← hswap (-(σ : ℝ)) 1] at h
    linarith only [h]
  refine ⟨ht₀, ?_⟩
  have hform : upperForm μ t p (point (corVtx σ 0 1)) = A * -(σ : ℝ) + p := by
    rw [upper_point_corVtx]
    change A * -(σ : ℝ) + p * 1 = _
    rw [mul_one]
  change 0 ≤ (σ : ℝ) * t ∧ |upperForm μ t p (point (corVtx σ 0 1))| ≤ _
  rw [hform]
  change 0 ≤ t * p at hsign
  rw [mul_comm t p] at hsign
  rcases ht₀.lt_or_gt with ht' | ht'
  · have hσ' : (σ : ℝ) = -1 := by simpa only [sign_neg ht', SignType.coe_neg_one] using hσ
    have hp' : p ≤ 0 := nonpos_of_mul_nonneg_left hsign ht'
    rw [abs_of_nonpos hp'] at hgap
    rw [hσ', neg_neg, mul_one, neg_one_mul]
    refine ⟨neg_nonneg.mpr ht'.le, ?_⟩
    rw [show A + p = -(-p - A) by ring, abs_neg]
    linarith only [hgap, hvert]
  · have hσ' : (σ : ℝ) = 1 := by simpa only [sign_pos ht', SignType.coe_one] using hσ
    have hp' : 0 ≤ p := nonneg_of_mul_nonneg_left hsign ht'
    rw [abs_of_nonneg hp'] at hgap
    rw [hσ', one_mul, mul_neg, mul_one]
    refine ⟨ht'.le, ?_⟩
    rw [show -A + p = p - A by ring]
    linarith only [hgap, hvert]

end FPPCurvature
