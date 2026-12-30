/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The planar lattice fluctuation scale

The positive root in the slope chart is the greatest admissible radius. Convexity
of the second difference then gives the deterministic comparison between scales.
-/

public section

open Set
open CurvatureVariance

namespace FPPLattice

private theorem scaleR_pt2_sub (x y : ℝ) :
    pt2 1 x - pt2 1 y = (x - y) • pt2 0 1 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (1 : ℝ) - 1 = (x - y) * 0
    ring
  · apply PiLp.ext
    intro i
    change x - y = (x - y) * 1
    ring

private theorem scaleR_pt2_combo (x y a b : ℝ) (hab : a + b = 1) :
    a • pt2 1 x + b • pt2 1 y = pt2 1 (a * x + b * y) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change a * 1 + b * 1 = 1
    simpa only [mul_one] using hab
  · rfl

private theorem scaleR_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
  intro h
  have hz := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
  change (1 : ℝ) = 0 at hz
  exact one_ne_zero hz

private theorem scaleR_slope_dist_le (μ : PtNorm 1) (x y : ℝ) :
    |slopeCost μ x - slopeCost μ y| ≤ μ.val (pt2 0 1) * |x - y| := by
  calc
    _ ≤ μ.val (pt2 1 x - pt2 1 y) := μ.val.norm_sub_map_le_sub _ _
    _ = _ := by rw [scaleR_pt2_sub, map_smul_eq_mul, Real.norm_eq_abs, mul_comm]

private theorem scaleR_slope_continuous (μ : PtNorm 1) : Continuous (slopeCost μ) := by
  apply (LipschitzWith.of_dist_le' (K := μ.val (pt2 0 1)) _).continuous
  intro x y
  simpa only [Real.dist_eq] using scaleR_slope_dist_le μ x y

private theorem scaleR_slope_combo (μ : PtNorm 1) (x y a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    slopeCost μ (a * x + b * y) ≤ a * slopeCost μ x + b * slopeCost μ y := by
  simpa only [slopeCost, scaleR_pt2_combo x y a b hab, smul_eq_mul] using
    μ.val.convexOn.2 (mem_univ (pt2 1 x)) (mem_univ (pt2 1 y)) ha hb hab

private theorem secondDiff_convex_combo (μ : PtNorm 1) (t x y a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    secondDiff μ t (a * x + b * y) ≤ a * secondDiff μ t x + b * secondDiff μ t y := by
  have hplus : a * (t + x) + b * (t + y) = t + (a * x + b * y) := by
    calc
      _ = (a + b) * t + (a * x + b * y) := by ring
      _ = _ := by rw [hab, one_mul]
  have hminus : a * (t - x) + b * (t - y) = t - (a * x + b * y) := by
    calc
      _ = (a + b) * t - (a * x + b * y) := by ring
      _ = _ := by rw [hab, one_mul]
  have hp := scaleR_slope_combo μ (t + x) (t + y) a b ha hb hab
  have hm := scaleR_slope_combo μ (t - x) (t - y) a b ha hb hab
  rw [hplus] at hp
  rw [hminus] at hm
  have ht := congrArg (fun c : ℝ => c * slopeCost μ t) hab
  simp only [add_mul, one_mul] at ht
  unfold secondDiff
  linarith only [hp, hm, ht]

private theorem secondDiff_zero (μ : PtNorm 1) (t : ℝ) : secondDiff μ t 0 = 0 := by
  rw [secondDiff, add_zero, sub_zero]
  ring

-- The secant slopes from the origin increase on the positive half-line.
private theorem secondDiff_mul_le (μ : PtNorm 1) (t : ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) (huv : u ≤ v) :
    v * secondDiff μ t u ≤ u * secondDiff μ t v := by
  have ha : 0 ≤ u / v := div_nonneg hu hv.le
  have hb : 0 ≤ 1 - u / v := sub_nonneg.mpr ((div_le_iff₀ hv).2 (by simpa using huv))
  have h := secondDiff_convex_combo μ t v 0 (u / v) (1 - u / v) ha hb (by ring)
  rw [mul_zero, add_zero, div_mul_cancel₀ _ hv.ne', secondDiff_zero, mul_zero, add_zero] at h
  rw [mul_comm v, ← le_div_iff₀ hv, mul_div_right_comm]
  exact h

private theorem secondDiff_le_vertical (μ : PtNorm 1) (t u : ℝ) :
    secondDiff μ t u ≤ μ.val (pt2 0 1) * |u| := by
  have hp := (le_abs_self (slopeCost μ (t + u) - slopeCost μ t)).trans
    (scaleR_slope_dist_le μ (t + u) t)
  have hm := (le_abs_self (slopeCost μ (t - u) - slopeCost μ t)).trans
    (scaleR_slope_dist_le μ (t - u) t)
  rw [add_sub_cancel_left] at hp
  rw [sub_sub_cancel_left, abs_neg] at hm
  unfold secondDiff
  linarith only [hp, hm]

private theorem secondDiff_ge_vertical (μ : PtNorm 1) (t u : ℝ) :
    μ.val (pt2 0 1) * |u| - slopeCost μ t ≤ secondDiff μ t u := by
  have h := map_add_le_add μ.val (pt2 1 (t + u)) (-pt2 1 (t - u))
  rw [← sub_eq_add_neg, scaleR_pt2_sub, map_smul_eq_mul, Real.norm_eq_abs, map_neg_eq_map] at h
  rw [show t + u - (t - u) = 2 * u by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  unfold secondDiff slopeCost
  linarith only [h]

private theorem secondDiff_continuous (μ : PtNorm 1) (t : ℝ) :
    Continuous (secondDiff μ t) := by
  have hg := scaleR_slope_continuous μ
  exact (((hg.comp (continuous_const.add continuous_id)).add
    (hg.comp (continuous_const.sub continuous_id))).div_const 2).sub continuous_const

private theorem scaleR_exists_root (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∃ R : ℝ, 0 < R ∧ s * secondDiff μ t (R ^ 2 / s) = R := by
  let L := μ.val (pt2 0 1)
  have hL : 0 < L := scaleR_vertical_pos μ
  have hg : 0 ≤ slopeCost μ t := apply_nonneg _ _
  let a := 1 / (L + 1)
  let b := a + 1 + 2 / L + s * slopeCost μ t
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    have := div_pos (by norm_num : (0 : ℝ) < 2) hL
    have := mul_nonneg hs.le hg
    dsimp [b]
    linarith
  have hb := ha.trans_le hab
  have hLa : L * a ≤ 1 := by
    dsimp [a]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hLb : 2 ≤ L * b := by
    have h : 2 / L ≤ b := by
      dsimp [b]
      linarith only [ha, mul_nonneg hs.le hg]
    exact (div_le_iff₀' hL).1 h
  have hbg : s * slopeCost μ t ≤ b := by
    dsimp [b]
    linarith only [ha, div_pos (by norm_num : (0 : ℝ) < 2) hL]
  have hs_mul_div (x : ℝ) : s * (L * (x ^ 2 / s)) = L * x ^ 2 := by
    field_simp
  have hsmall : s * secondDiff μ t (a ^ 2 / s) ≤ a := by
    have h := mul_le_mul_of_nonneg_left (secondDiff_le_vertical μ t (a ^ 2 / s)) hs.le
    rw [abs_of_nonneg (by positivity), hs_mul_div] at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hLa ha.le])
  have hlarge : b ≤ s * secondDiff μ t (b ^ 2 / s) := by
    have h := mul_le_mul_of_nonneg_left (secondDiff_ge_vertical μ t (b ^ 2 / s)) hs.le
    rw [abs_of_nonneg (by positivity), mul_sub, hs_mul_div] at h
    exact le_trans (by nlinarith only [hbg, mul_le_mul_of_nonneg_right hLb hb.le]) h
  let f : ℝ → ℝ := fun R => s * secondDiff μ t (R ^ 2 / s) - R
  have hf : Continuous f :=
    (continuous_const.mul
      ((secondDiff_continuous μ t).comp ((continuous_id.pow 2).div_const s))).sub continuous_id
  have hzero : (0 : ℝ) ∈ Icc (f a) (f b) := ⟨sub_nonpos.mpr hsmall, sub_nonneg.mpr hlarge⟩
  obtain ⟨R, hR, heq⟩ := intermediate_value_Icc hab hf.continuousOn hzero
  exact ⟨R, ha.trans_le hR.1, sub_eq_zero.mp heq⟩

-- A larger squared radius per unit length forces a smaller radius when the
-- first radius is a root and the second is admissible.
private theorem scaleR_le_of_displacement_le (μ : PtNorm 1) (t : ℝ)
    {r s A B : ℝ} (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hroot : r * secondDiff μ t (A ^ 2 / r) = A)
    (hadm : s * secondDiff μ t (B ^ 2 / s) ≤ B)
    (huv : A ^ 2 / r ≤ B ^ 2 / s) : B ≤ A := by
  have hsec := secondDiff_mul_le μ t (div_nonneg (sq_nonneg A) hr.le)
    (div_pos (pow_pos hB _) hs) huv
  have hscaled := mul_le_mul_of_nonneg_left hsec (mul_nonneg hr.le hs.le)
  have hcross : B ^ 2 * A ≤ A ^ 2 * B := calc
    B ^ 2 * A = (r * s) * (B ^ 2 / s * secondDiff μ t (A ^ 2 / r)) := by
      calc
        B ^ 2 * A = B ^ 2 * (r * secondDiff μ t (A ^ 2 / r)) :=
          congrArg (B ^ 2 * ·) hroot.symm
        _ = _ := by field_simp
    _ ≤ (r * s) * (A ^ 2 / r * secondDiff μ t (B ^ 2 / s)) := hscaled
    _ = A ^ 2 * (s * secondDiff μ t (B ^ 2 / s)) := by
      field_simp
    _ ≤ A ^ 2 * B := mul_le_mul_of_nonneg_left hadm (sq_nonneg A)
  by_contra! hlt
  have hfactor := mul_lt_mul_of_pos_left hlt (mul_pos hA hB)
  nlinarith only [hcross, hfactor]

private theorem scaleR_root_isGreatest (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t R : ℝ)
    (hR : 0 < R) (h : s * secondDiff μ t (R ^ 2 / s) = R) :
    IsGreatest {B : ℝ | 0 < B ∧ s * secondDiff μ t (B ^ 2 / s) ≤ B} R := by
  refine ⟨⟨hR, h.le⟩, ?_⟩
  intro B hB
  rcases hB with ⟨hB, hineq⟩
  by_contra! hlt
  have hsq : R ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hR.le hlt.le 2
  exact hlt.not_ge (scaleR_le_of_displacement_le μ t hs hs hR hB h hineq
    (div_le_div_of_nonneg_right hsq hs.le))

/-- **D-R1.** For every norm and `s > 0`, `scaleR μ s t` is a positive solution of `s d_t(R²/s) =
R`.
-/
theorem Provider.scaleR_spec (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 < scaleR μ s t ∧ s * secondDiff μ t (scaleR μ s t ^ 2 / s) = scaleR μ s t := by
  obtain ⟨R, hR, heq⟩ := scaleR_exists_root μ hs t
  have hscale : scaleR μ s t = R := (scaleR_root_isGreatest μ hs t R hR heq).csSup_eq
  rw [hscale]
  exact ⟨hR, heq⟩

/-- **D-R2.** The positive solution of `s d_t(R²/s) = R` is unique, for every norm (intrinsic.tex
l.106; strict convexity is not needed, AUD-29). -/
theorem Provider.scaleR_unique (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t R : ℝ) (hR : 0 < R)
    (h : s * secondDiff μ t (R ^ 2 / s) = R) : R = scaleR μ s t :=
  (scaleR_root_isGreatest μ hs t R hR h).csSup_eq.symm

private theorem scaleR_displacement_le (μ : PtNorm 1) {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) (t : ℝ) :
    scaleR μ s t ^ 2 / s ≤ scaleR μ r t ^ 2 / r := by
  have hs := hr.trans_le hrs
  obtain ⟨hRr, heqr⟩ := Provider.scaleR_spec μ hr t
  obtain ⟨hRs, heqs⟩ := Provider.scaleR_spec μ hs t
  by_contra! hlt
  have hR := scaleR_le_of_displacement_le μ t hr hs hRr hRs heqr heqs.le hlt.le
  have hsq := pow_le_pow_left₀ hRs.le hR 2
  exact hlt.not_ge ((div_le_div_of_nonneg_right hsq hs.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hr hrs))

/-- `R(·, t)` is nondecreasing. -/
theorem scaleR_mono (μ : PtNorm 1) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (t : ℝ) :
    scaleR μ r t ≤ scaleR μ s t := by
  have hs := hr.trans_le hrs
  obtain ⟨hRr, heqr⟩ := Provider.scaleR_spec μ hr t
  obtain ⟨hRs, heqs⟩ := Provider.scaleR_spec μ hs t
  exact scaleR_le_of_displacement_le μ t hs hr hRs hRr heqs heqr.le
    (scaleR_displacement_le μ hr hrs t)

/-- The upper ratio bound `R(s,t)/R(r,t) ≤ (s/r)^{1/2}` (intrinsic.tex Theorem `regular`, the
deterministic half). -/
theorem scaleR_le_sqrt_mul (μ : PtNorm 1) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (t : ℝ) :
    scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t := by
  have hs := hr.trans_le hrs
  have h := Real.sqrt_le_sqrt (scaleR_displacement_le μ hr hrs t)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (Provider.scaleR_spec μ hs t).1.le, Real.sqrt_sq (Provider.scaleR_spec μ hr
    t).1.le] at h
  calc
    scaleR μ s t ≤ (scaleR μ r t / Real.sqrt r) * Real.sqrt s :=
      (div_le_iff₀ (Real.sqrt_pos.2 hs)).1 h
    _ = Real.sqrt (s / r) * scaleR μ r t := by
      rw [Real.sqrt_div hs.le]
      ring

end FPPLattice
