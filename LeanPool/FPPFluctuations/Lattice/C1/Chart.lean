/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.C1.SlopeChart
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# From the slope chart to circle regularity

Quarter-turns transport the chart to four closed sectors. A chord between nearby unit
vectors lies in a ball away from zero. Cutting that ball along the two diagonals glues the
four sector estimates, and the global derivative bound handles longer chords.
-/

public section

namespace FPPLattice

open CurvatureVariance Set
open scoped NNReal

private noncomputable def chartRotate (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  left_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    change u⁻¹ * (u * z) = z
    rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  right_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    change u * (u⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  map_add' := mul_add u
  map_smul' r z := mul_smul_comm r u z
  norm_map' z := by
    change ‖u * z‖ = ‖z‖
    rw [norm_mul, hu, one_mul]

private noncomputable def diagonalPlus : ℂ →L[ℝ] ℝ := Complex.reCLM + Complex.imCLM
private noncomputable def diagonalMinus : ℂ →L[ℝ] ℝ := Complex.reCLM - Complex.imCLM

private def signedSide (b : Bool) (x : ℝ) : Prop := if b then 0 ≤ x else x ≤ 0

private theorem sector_rotation (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (s t : Bool) :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, latticeComplexNorm μ ∘ R = latticeComplexNorm μ ∧
      ∀ z, signedSide s (diagonalPlus z) → signedSide t (diagonalMinus z) →
        |(R z).im| ≤ (R z).re := by
  have hneg (z : ℂ) : latticeComplexNorm μ (-z) = latticeComplexNorm μ z := by
    rw [← neg_one_smul ℝ z, latticeComplexNorm_smul, abs_neg, abs_one, one_mul]
  have hI (z : ℂ) : latticeComplexNorm μ (Complex.I * z) = latticeComplexNorm μ z := by
    simp only [latticeComplexNorm, latticeComplexToPt_apply, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    rw [hswap (-z.im) z.re, ← hrefl z.re z.im]
  cases s <;> cases t
  · refine ⟨chartRotate (-1) (by simp), funext fun z => ?_, fun z hp hm => ?_⟩
    · change latticeComplexNorm μ (-1 * z) = latticeComplexNorm μ z
      rw [neg_one_mul]
      exact hneg z
    · change |(-1 * z).im| ≤ (-1 * z).re
      rw [neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg, abs_le]
      change z.re + z.im ≤ 0 at hp
      change z.re - z.im ≤ 0 at hm
      exact ⟨by linarith only [hm], by linarith only [hp]⟩
  · refine ⟨chartRotate Complex.I Complex.norm_I, funext hI, fun z hp hm => ?_⟩
    change |(Complex.I * z).im| ≤ (Complex.I * z).re
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, zero_sub, abs_le]
    change z.re + z.im ≤ 0 at hp
    change 0 ≤ z.re - z.im at hm
    exact ⟨by linarith only [hm], by linarith only [hp]⟩
  · refine ⟨chartRotate (-Complex.I) (by rw [norm_neg, Complex.norm_I]), funext fun z => ?_,
      fun z hp hm => ?_⟩
    · change latticeComplexNorm μ (-Complex.I * z) = latticeComplexNorm μ z
      rw [neg_mul, hneg, hI]
    · change |(-Complex.I * z).im| ≤ (-Complex.I * z).re
      simp only [neg_mul, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_neg, abs_neg, abs_le]
      change 0 ≤ z.re + z.im at hp
      change z.re - z.im ≤ 0 at hm
      exact ⟨by linarith only [hp], by linarith only [hm]⟩
  · refine ⟨LinearIsometryEquiv.refl ℝ ℂ, rfl, fun z hp hm => ?_⟩
    change 0 ≤ z.re + z.im at hp
    change 0 ≤ z.re - z.im at hm
    change |z.im| ≤ z.re
    exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩

private theorem differentiableAt_of_sectors (μ : PtNorm 1)
    (hrot : ∀ s t : Bool, ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, latticeComplexNorm μ ∘ R = latticeComplexNorm μ ∧
      ∀ z, signedSide s (diagonalPlus z) → signedSide t (diagonalMinus z) →
        |(R z).im| ≤ (R z).re)
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (slopeCost μ) t)
    (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℝ (latticeComplexNorm μ) z := by
  have hside (r : ℝ) : ∃ b : Bool, signedSide b r := by
    rcases le_total r 0 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨s, hs⟩ := hside (diagonalPlus z)
  obtain ⟨t, ht⟩ := hside (diagonalMinus z)
  obtain ⟨R, hR, hsec⟩ := hrot s t
  have hcone := hsec z hs ht
  have hpos : 0 < (R z).re := by
    by_contra! h
    have hzero : (R z).re = 0 := le_antisymm h ((abs_nonneg _).trans hcone)
    have him : (R z).im = 0 := abs_eq_zero.mp (le_antisymm (hcone.trans h) (abs_nonneg _))
    exact hz (R.injective (by simpa only [map_zero] using Complex.ext hzero him))
  have hchart := latticeComplexNorm_hasFDerivAt_of_slopeCost μ hpos
    (hd _ (lattice_slope_mem_Icc hpos hcone))
  have hcomp := hchart.differentiableAt.comp z
    R.toLinearIsometry.toContinuousLinearMap.differentiableAt
  change DifferentiableAt ℝ (latticeComplexNorm μ ∘ R) z at hcomp
  rwa [hR] at hcomp

private theorem fderiv_comp_rotation (μ : PtNorm 1) (R : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hR : latticeComplexNorm μ ∘ R = latticeComplexNorm μ) {z : ℂ}
    (h : DifferentiableAt ℝ (latticeComplexNorm μ) (R z)) :
    fderiv ℝ (latticeComplexNorm μ) z =
      (fderiv ℝ (latticeComplexNorm μ) (R z)).comp R.toLinearIsometry.toContinuousLinearMap := by
  have hc := (h.hasFDerivAt.comp z R.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (latticeComplexNorm μ ∘ R) z = _ at hc
  rwa [hR] at hc

private theorem holder_glue_halfspaces {F : ℂ → ℂ →L[ℝ] ℝ} {D : Set ℂ} (hD : Convex ℝ D)
    (l : ℂ →L[ℝ] ℝ) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hle : ∀ z ∈ D, ∀ w ∈ D, l z ≤ 0 → l w ≤ 0 → ‖F z - F w‖ ≤ C * ‖z - w‖ ^ α)
    (hge : ∀ z ∈ D, ∀ w ∈ D, 0 ≤ l z → 0 ≤ l w → ‖F z - F w‖ ≤ C * ‖z - w‖ ^ α) :
    ∀ z ∈ D, ∀ w ∈ D, ‖F z - F w‖ ≤ (2 * C) * ‖z - w‖ ^ α := by
  have hdouble (r : ℝ) (hr : 0 ≤ r) : C * r ^ α ≤ (2 * C) * r ^ α :=
    mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.rpow_nonneg hr _)
  have hcross (z w : ℂ) (hz : z ∈ D) (hw : w ∈ D) (hzl : l z ≤ 0) (hwl : 0 ≤ l w) :
      ‖F z - F w‖ ≤ (2 * C) * ‖z - w‖ ^ α := by
    let p : ℝ → ℂ := AffineMap.lineMap z w
    have hp : Continuous p := (lipschitzWith_lineMap z w).continuous
    have hz0 : (0 : ℝ) ∈ Icc (l (p 0)) (l (p 1)) := by
      simpa only [p, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using (show (0 : ℝ)
        ∈ Icc (l z) (l w) from ⟨hzl, hwl⟩)
    obtain ⟨r, hr, hzero⟩ :=
      intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) (l.continuous.comp hp).continuousOn hz0
    change l (p r) = 0 at hzero
    have hpr : p r ∈ D := hD.segment_subset hz hw (lineMap_mem_segment ℝ z w hr)
    have hleft : ‖z - p r‖ ≤ ‖z - w‖ := by
      simp only [← dist_eq_norm, p, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left dist_nonneg hr.2
    have hright : ‖p r - w‖ ≤ ‖z - w‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      change dist (AffineMap.lineMap z w r) w ≤ dist z w
      rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact mul_le_of_le_one_left dist_nonneg (by linarith only [hr.1])
    have hmon (d : ℝ) (hd : 0 ≤ d) (hle : d ≤ ‖z - w‖) : C * d ^ α ≤ C * ‖z - w‖ ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hle hα) hC
    calc
      ‖F z - F w‖ ≤ ‖F z - F (p r)‖ + ‖F (p r) - F w‖ := by
        conv_lhs => rw [← sub_add_sub_cancel (F z) (F (p r)) (F w)]
        exact norm_add_le _ _
      _ ≤ C * ‖z - w‖ ^ α + C * ‖z - w‖ ^ α :=
        add_le_add
          ((hle z hz (p r) hpr hzl hzero.le).trans (hmon _ (norm_nonneg _) hleft))
          ((hge (p r) hpr w hw hzero.ge hwl).trans (hmon _ (norm_nonneg _) hright))
      _ = _ := by ring
  intro z hz w hw
  rcases le_total (l z) 0 with hlz | hlz <;> rcases le_total (l w) 0 with hlw | hlw
  · exact (hle z hz w hw hlz hlw).trans (hdouble _ (norm_nonneg _))
  · exact hcross z w hz hw hlz hlw
  · simpa only [norm_sub_rev (F w) (F z), norm_sub_rev w z] using hcross w z hw hz hlw hlz
  · exact (hge z hz w hw hlz hlw).trans (hdouble _ (norm_nonneg _))

private theorem holder_glue_sectors {F : ℂ → ℂ →L[ℝ] ℝ} {D : Set ℂ} (hD : Convex ℝ D)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hsector : ∀ s t : Bool, ∀ z ∈ D, ∀ w ∈ D,
      signedSide s (diagonalPlus z) → signedSide s (diagonalPlus w) →
      signedSide t (diagonalMinus z) → signedSide t (diagonalMinus w) →
      ‖F z - F w‖ ≤ C * ‖z - w‖ ^ α) :
    ∀ z ∈ D, ∀ w ∈ D, ‖F z - F w‖ ≤ (4 * C) * ‖z - w‖ ^ α := by
  let Dle := D ∩ {z | diagonalPlus z ≤ 0}
  let Dge := D ∩ {z | 0 ≤ diagonalPlus z}
  have hle : Convex ℝ Dle := hD.inter (convex_halfSpace_le diagonalPlus.toLinearMap.isLinear 0)
  have hge : Convex ℝ Dge := hD.inter (convex_halfSpace_ge diagonalPlus.toLinearMap.isLinear 0)
  have hfirstLe := holder_glue_halfspaces hle diagonalMinus hC hα
    (fun z hz w hw hz' hw' => hsector false false z hz.1 w hw.1 hz.2 hw.2 hz' hw')
    (fun z hz w hw hz' hw' => hsector false true z hz.1 w hw.1 hz.2 hw.2 hz' hw')
  have hfirstGe := holder_glue_halfspaces hge diagonalMinus hC hα
    (fun z hz w hw hz' hw' => hsector true false z hz.1 w hw.1 hz.2 hw.2 hz' hw')
    (fun z hz w hw hz' hw' => hsector true true z hz.1 w hw.1 hz.2 hw.2 hz' hw')
  rw [show (4 : ℝ) * C = 2 * (2 * C) by ring]
  exact holder_glue_halfspaces hD diagonalPlus (mul_nonneg (by norm_num) hC) hα
    (fun z hz w hw hz' hw' => hfirstLe z ⟨hz, hz'⟩ w ⟨hw, hw'⟩)
    (fun z hz w hw hz' hw' => hfirstGe z ⟨hz, hz'⟩ w ⟨hw, hw'⟩)

/-- Chart to circle: if `μ` has the lattice symmetries (coordinate swap and reflection of the second
coordinate) and `g = slopeCost μ` is differentiable on `[-1, 1]` with `α`-Hölder derivative there,
then `μ|_{S¹} ∈ C^{1,α}`. -/
theorem isC1HolderOnCircle_of_slopeCost (μ : PtNorm 1) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ (slopeCost μ) t)
    (hH : ∃ C : ℝ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ α) :
    IsC1HolderOnCircle μ α := by
  rw [isC1HolderOnCircle_iff_complex]
  have hrot := sector_rotation μ hswap hrefl
  have hdiff := differentiableAt_of_sectors μ hrot hd
  obtain ⟨C, hC, hchart⟩ := latticeComplexNorm_chart_holder μ hα hα₁ hd hH
  obtain ⟨K, hK⟩ := latticeComplexNorm_exists_lipschitz μ
  let F := fderiv ℝ (latticeComplexNorm μ)
  refine ⟨hdiff, max (4 * C) (2 * K / (1 / 2 : ℝ) ^ α), fun x y hx _hy => ?_⟩
  change ‖F x - F y‖ ≤ _
  by_cases hxy : ‖x - y‖ ≤ 1 / 2
  · let D := Metric.closedBall x (1 / 2)
    have hD (z : ℂ) (hz : z ∈ D) : (1 / 2 : ℝ) ≤ ‖z‖ := by
      have hb : ‖z - x‖ ≤ 1 / 2 := by
        simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
      have hn := norm_sub_norm_le x z
      rw [hx, norm_sub_rev x z] at hn
      linarith only [hb, hn]
    have hsector (s t : Bool) (z : ℂ) (hz : z ∈ D) (w : ℂ) (hw : w ∈ D)
        (hsz : signedSide s (diagonalPlus z)) (hsw : signedSide s (diagonalPlus w))
        (htz : signedSide t (diagonalMinus z)) (htw : signedSide t (diagonalMinus w)) :
        ‖F z - F w‖ ≤ C * ‖z - w‖ ^ α := by
      obtain ⟨R, hR, hcones⟩ := hrot s t
      have hdR (v : ℂ) (hv : v ∈ D) : DifferentiableAt ℝ (latticeComplexNorm μ) (R v) := by
        apply hdiff
        apply norm_ne_zero_iff.mp
        apply ne_of_gt
        rw [LinearIsometryEquiv.norm_map]
        linarith only [hD v hv]
      change ‖fderiv ℝ (latticeComplexNorm μ) z - fderiv ℝ (latticeComplexNorm μ) w‖ ≤ _
      rw [fderiv_comp_rotation μ R hR (hdR z hz), fderiv_comp_rotation μ R hR (hdR w hw),
        ← ContinuousLinearMap.sub_comp]
      calc
        _ = ‖F (R z) - F (R w)‖ := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ R
        _ ≤ C * ‖z - w‖ ^ α := by
          simpa only [← map_sub, LinearIsometryEquiv.norm_map] using
            hchart (R z) (R w) (by simpa using hD z hz) (by simpa using hD w hw)
              (hcones z hsz htz) (hcones w hsw htw)
    have hxD : x ∈ D := Metric.mem_closedBall_self (by norm_num)
    have hyD : y ∈ D := Metric.mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hxy)
    exact (holder_glue_sectors (convex_closedBall x _) hC hα.le hsector x hxD y hyD).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hpow : (1 / 2 : ℝ) ^ α ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow (by norm_num) (le_of_not_ge hxy) hα.le
    have hpos : 0 < (1 / 2 : ℝ) ^ α := by positivity
    calc
      ‖F x - F y‖ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
      _ ≤ 2 * K := by
        linarith only [latticeComplexNorm_fderiv_bound hK x, latticeComplexNorm_fderiv_bound hK y]
      _ = (2 * (K : ℝ) / (1 / 2 : ℝ) ^ α) * (1 / 2 : ℝ) ^ α :=
        (div_mul_cancel₀ _ hpos.ne').symm
      _ ≤ max (4 * C) (2 * K / (1 / 2 : ℝ) ^ α) * ‖x - y‖ ^ α :=
        mul_le_mul (le_max_right _ _) hpow hpos.le
          ((div_nonneg (by positivity) hpos.le).trans (le_max_right _ _))

end FPPLattice
