/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowShrink.Chart
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.C1.SlopeChart
import LeanPool.FPPFluctuations.Lattice.Dual
import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.Linarith

/-! Strict convexity and inverse-logarithmic direction control from the initial
derivative-window estimate (pl:1636, 1768–1776, 1806). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

private theorem angle_rotate_to_chart (μ : PtNorm 1)
    (hs : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hr : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (z : ℂ) :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, latticeComplexNorm μ ∘ R = latticeComplexNorm μ ∧ |(R z).im| ≤ (R z).re := by
  have hn (w : ℂ) : latticeComplexNorm μ (-w) = latticeComplexNorm μ w := by
    rw [← neg_one_smul ℝ w, latticeComplexNorm_smul, abs_neg, abs_one, one_mul]
  have hi (w : ℂ) : latticeComplexNorm μ (Complex.I * w) = latticeComplexNorm μ w := by
    simp only [latticeComplexNorm, latticeComplexToPt_apply, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    rw [hs (-w.im) w.re, ← hr w.re w.im]
  by_cases hp : 0 ≤ z.re + z.im <;> by_cases hm : 0 ≤ z.re - z.im
  · refine ⟨LinearIsometryEquiv.refl ℝ ℂ, rfl, ?_⟩
    change |z.im| ≤ z.re
    exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩
  · refine ⟨rotation ⟨-Complex.I, by rw [← Submonoid.mem_carrier, Submonoid.unitSphere,
    mem_sphere_zero_iff_norm, norm_neg, Complex.norm_I]⟩, funext fun w => ?_, ?_⟩
    · change latticeComplexNorm μ (-Complex.I * w) = latticeComplexNorm μ w
      rw [neg_mul, hn, hi]
    · change |(-Complex.I * z).im| ≤ (-Complex.I * z).re
      simp only [neg_mul, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_neg, abs_neg, abs_le]
      exact ⟨by linarith only [hp], by linarith only [hm]⟩
  · refine ⟨rotation ⟨Complex.I, by rw [← Submonoid.mem_carrier, Submonoid.unitSphere,
    mem_sphere_zero_iff_norm, Complex.norm_I]⟩, funext hi, ?_⟩
    change |(Complex.I * z).im| ≤ (Complex.I * z).re
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, zero_sub, abs_le]
    exact ⟨by linarith only [hm], by linarith only [hp]⟩
  · refine ⟨rotation ⟨-1, by rw [← Submonoid.mem_carrier, Submonoid.unitSphere,
    mem_sphere_zero_iff_norm, norm_neg, norm_one]⟩, funext fun w => ?_, ?_⟩
    · change latticeComplexNorm μ (-1 * w) = latticeComplexNorm μ w
      rw [neg_one_mul, hn]
    · change |(-1 * z).im| ≤ (-1 * z).re
      rw [neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg, abs_le]
      exact ⟨by linarith only [hm], by linarith only [hp]⟩


private theorem angle_abs_sub_le_windowWidth (μ : PtNorm 1) {q l x y : ℝ}
    (hu : BddAbove (derivWindow μ q l)) (hl : BddBelow (derivWindow μ q l))
    (hx : x ∈ derivWindow μ q l) (hy : y ∈ derivWindow μ q l) :
    |x - y| ≤ windowWidth μ q l := by
  rw [windowWidth, abs_le, neg_sub]
  exact ⟨sub_le_sub (csInf_le hl hx) (le_csSup hu hy),
    sub_le_sub (le_csSup hu hx) (csInf_le hl hy)⟩

private theorem angle_chart_smul {z : ℂ} (hz : 0 < z.re) :
    z.re • ((1 : ℂ) + (z.im / z.re) • Complex.I) = z := by
  rw [smul_add, smul_smul, mul_div_cancel₀ _ hz.ne']
  exact (lattice_complex_decompose z).symm

private theorem angle_slope_ne (μ : PtNorm 1) {z v : ℂ} (hz : 0 < z.re) (hv : 0 < v.re)
    (hzn : latticeComplexNorm μ z = 1) (hvn : latticeComplexNorm μ v = 1) (hne : z ≠ v) :
    z.im / z.re ≠ v.im / v.re := by
  intro heq
  have hz' := angle_chart_smul hz
  have hv' := angle_chart_smul hv
  rw [heq] at hz'
  have hnz := congrArg (latticeComplexNorm μ) hz'
  have hnv := congrArg (latticeComplexNorm μ) hv'
  rw [latticeComplexNorm_smul, abs_of_pos hz, hzn] at hnz
  rw [latticeComplexNorm_smul, abs_of_pos hv, hvn] at hnv
  have hnorm : latticeComplexNorm μ (1 + (v.im / v.re) • Complex.I) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hnv
    exact zero_ne_one hnv
  rw [← hnv, mul_left_inj' hnorm] at hnz
  exact hne (hz'.symm.trans (hnz ▸ hv'))

private theorem angle_fderiv_eq_support (μ : PtNorm 1) (L : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hd : DifferentiableAt ℝ (latticeComplexNorm μ) z)
    (hle : ∀ w, L w ≤ latticeComplexNorm μ w) (heq : L z = latticeComplexNorm μ z) :
    fderiv ℝ (latticeComplexNorm μ) z = L := by
  have hmin : IsLocalMin (fun w => latticeComplexNorm μ w - L w) z :=
    (show IsMinOn (fun w => latticeComplexNorm μ w - L w) univ z from fun w _ => by
      change latticeComplexNorm μ z - L z ≤ latticeComplexNorm μ w - L w
      rw [heq, sub_self]
      exact sub_nonneg.mpr (hle w)).isLocalMin (by simp)
  exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub L.hasFDerivAt))

private theorem angle_flat_slopes_of_boundary_combo (μ : PtNorm 1)
    (hs : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hr : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hd : ∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t)
    {x y : Pt 1} (hx : μ.val x ≤ 1) (hy : μ.val y ≤ 1) (hxy : x ≠ y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hz : μ.val (a • x + b • y) = 1) :
    ∃ t v : ℝ, |t| ≤ 1 ∧ t ≠ v ∧ deriv (slopeCost μ) t = deriv (slopeCost μ) v := by
  obtain ⟨u, rfl⟩ := latticeComplexToPt.surjective x
  obtain ⟨v, rfl⟩ := latticeComplexToPt.surjective y
  obtain ⟨R, hR, hcone⟩ := angle_rotate_to_chart μ hs hr (a • u + b • v)
  let z := R (a • u + b • v)
  have hcombo : z = a • R u + b • R v := by simp only [z, map_add, map_smul]
  have hR' (w : ℂ) : latticeComplexNorm μ (R w) = latticeComplexNorm μ w :=
    congrFun hR w
  have hzn : latticeComplexNorm μ z = 1 := by
    change latticeComplexNorm μ (R (a • u + b • v)) = 1
    rw [hR', latticeComplexNorm, map_add, map_smul, map_smul, hz]
  have hzne : z ≠ 0 := by
    intro heq
    simp only [heq, latticeComplexNorm, map_zero, zero_ne_one] at hzn
  have hzr : 0 < z.re := by
    refine lt_of_le_of_ne ((abs_nonneg _).trans hcone) (Ne.symm fun heq => hzne ?_)
    apply Complex.ext
    · exact heq
    · exact abs_eq_zero.mp (le_antisymm (hcone.trans_eq heq) (abs_nonneg _))
  have hhd := ((isC1HolderOnCircle_iff_complex μ (1 / 4)).mp hC1).1
  let L := fderiv ℝ (latticeComplexNorm μ) z
  have hLp : L = (fderiv ℝ (fun w => μ.val w) (latticeComplexToPt z)).comp
      latticeComplexToPt.toLinearIsometry.toContinuousLinearMap :=
    latticeComplexNorm_fderiv μ z (hhd z hzne)
  have hzp : latticeComplexToPt z ≠ 0 := (map_ne_zero_iff latticeComplexToPt
    latticeComplexToPt.injective).mpr hzne
  have hdp := (latticeComplexNorm_differentiableAt_iff μ z).mp (hhd z hzne)
  have hle (w : ℂ) : L w ≤ latticeComplexNorm μ w := by
    rw [hLp]
    exact fderiv_apply_le_norm μ hzp hdp _
  have hLz : L z = 1 := by
    rw [hLp]
    exact (fderiv_apply_self μ hzp hdp).trans hzn
  have hLu : L (R u) ≤ 1 := (hle _).trans ((hR' _).trans_le hx)
  have hLv : L (R v) ≤ 1 := (hle _).trans ((hR' _).trans_le hy)
  have hsum : a * L (R u) + b * L (R v) = 1 := by
    simpa only [hcombo, map_add, map_smul, smul_eq_mul] using hLz
  have hu₁ : L (R u) = 1 := by
    refine le_antisymm hLu (le_of_not_gt fun h => ?_)
    have h1 := mul_lt_mul_of_pos_left h ha
    have h2 := mul_le_mul_of_nonneg_left hLv hb.le
    linarith only [h1, h2, hsum, hab]
  have hv₁ : L (R v) = 1 := by
    rw [hu₁, mul_one] at hsum
    have hh : b * (L (R v) - 1) = 0 := by nlinarith only [hsum, hab]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hb.ne')
  have hex : ∃ w : ℂ, 0 < w.re ∧ w ≠ z ∧ L w = 1 ∧ latticeComplexNorm μ w ≤ 1 := by
    have hzre : z.re = a * (R u).re + b * (R v).re := by
      simp only [hcombo, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hn : R u ≠ R v := fun h => hxy (congrArg latticeComplexToPt (R.injective h))
    have hznu : R u ≠ z := by
      intro heq
      apply hn
      apply smul_right_injective (M := ℂ) hb.ne'
      apply add_left_cancel (a := a • R u)
      rw [← add_smul, hab, one_smul]
      exact heq.trans hcombo
    have hznv : R v ≠ z := by
      intro heq
      apply hn
      apply smul_right_injective (M := ℂ) ha.ne'
      apply add_right_cancel (b := b • R v)
      rw [← add_smul, hab, one_smul]
      exact hcombo.symm.trans heq.symm
    by_cases hu : 0 < (R u).re
    · exact ⟨R u, hu, hznu, hu₁, (hR' _).trans_le hx⟩
    · have hv : 0 < (R v).re := by
        by_contra! hh
        exact hzr.not_ge (hzre.trans_le (add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hu))
          (mul_nonpos_of_nonneg_of_nonpos hb.le hh)))
      exact ⟨R v, hv, hznv, hv₁, (hR' _).trans_le hy⟩
  obtain ⟨w, hw, hwz, hLw, hwn⟩ := hex
  have hwn' : latticeComplexNorm μ w = 1 := le_antisymm hwn (hLw ▸ hle w)
  have hwne : w ≠ 0 := fun h => hw.ne' (by rw [h, Complex.zero_re])
  have hf (p : ℂ) (hp : 0 < p.re) :
      fderiv ℝ (latticeComplexNorm μ) p Complex.I = deriv (slopeCost μ) (p.im / p.re) := by
    rw [(latticeComplexNorm_hasFDerivAt_of_slopeCost μ hp (hd _)).fderiv]
    simp
  refine ⟨z.im / z.re, w.im / w.re, abs_le.mpr (lattice_slope_mem_Icc hzr hcone),
    angle_slope_ne μ hzr hw hzn hwn' hwz.symm, ?_⟩
  rw [← hf z hzr, ← hf w hw,
    angle_fderiv_eq_support μ L (hhd w hwne) hle (hLw.trans hwn'.symm)]

private theorem angle_tendsto_width_rate (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun l : ℝ => C * Real.exp (-(c * Real.log l ^ 3))) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ 3) atTop atTop := tendsto_pow_atTop (by decide)
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hp.comp Real.tendsto_log_atTop).const_mul_atTop hc)).const_mul C
  simpa only [Function.comp_def, mul_zero] using h

/-- `f:shape`, "in particular": strict convexity of the unit ball (pl:1636, 1768). -/
theorem strictConvex_timeConstant_of_useful_of_inputs
    (h_windowWidth_initial_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
          windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-(c * Real.log l ^ 3)))
    (h_windowWidth_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
          let q := deriv (slopeCost μ) s₀
          ∀ l : ℝ, l₀ ≤ l →
            (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
            BddBelow (derivWindow μ q l) ∧
            deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
            deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
            (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
            c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
            windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
            ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
              windowWidth μ q l ≤ windowWidth μ q l' ∧
              windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l')
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
          P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} := by
  obtain ⟨_, hC1, hd, _⟩ := h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ
    (1 / 4) (by norm_num) (by norm_num)
  norm_num at hC1
  obtain ⟨C, c, _, hc, hinit⟩ := h_windowWidth_initial_of_useful F hU P hP μ hμ
  obtain ⟨_, l₀, _, _, _, _, _, _, hwindow⟩ := h_windowWidth_bounds_of_useful F hU P hP μ hμ
  have hcont : Continuous fun x => μ.val x :=
    continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)
  intro x hx y hy hxy a b ha hb hab
  have hle : μ.val (a • x + b • y) ≤ 1 := by
    exact ((μ.val.convexOn.2 (mem_univ x) (mem_univ y) ha.le hb.le hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx ha.le)
        (mul_le_mul_of_nonneg_left hy hb.le))).trans_eq (by simpa only [mul_one] using hab)
  suffices hh : μ.val (a • x + b • y) < 1 by
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt hcont continuous_const).mem_nhds hh) fun _ h => le_of_lt h)
  by_contra! hh
  obtain ⟨t, v, ht, hne, hderiv⟩ := angle_flat_slopes_of_boundary_combo μ
    (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ)
    hC1 hd hx hy hxy ha hb hab (hle.antisymm hh)
  have hpos : 0 < |t - v| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hsmall := (angle_tendsto_width_rate C hc).eventually (gt_mem_nhds hpos)
  obtain ⟨l, hinit', hl, hsmall'⟩ :=
    ((hinit.and ((eventually_ge_atTop l₀).and hsmall))).exists
  obtain ⟨_, hu, hl', _⟩ := hwindow t ht l hl
  have hmem (w : ℝ) (hw : deriv (slopeCost μ) w = deriv (slopeCost μ) t) :
      w ∈ derivWindow μ (deriv (slopeCost μ) t) l := by
    simpa only [derivWindow, mem_ofPred_eq, hw, sub_self, abs_zero] using
      (Real.exp_pos (-l)).le
  exact hsmall'.not_ge ((angle_abs_sub_le_windowWidth μ hu hl' (hmem t rfl)
    (hmem v hderiv.symm)).trans (hinit' t ht))

private theorem angle_slopeCost_deriv_support (μ : PtNorm 1) {t : ℝ}
    (hd : DifferentiableAt ℝ (slopeCost μ) t) (s : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (s - t) ≤ slopeCost μ s := by
  have hc := slopeCost_convexOn μ
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hs := ConvexOn.slope_le_deriv hc (mem_univ _) (mem_univ _) hst hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
    linarith only [hs]
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := ConvexOn.deriv_le_slope hc (mem_univ _) (mem_univ _) hts hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
    linarith only [hs]

/-- The bounded-slope remark after `f:shape` (pl:1806). -/
theorem exists_abs_deriv_slopeCost_le_of_useful_of_inputs
    (h_windowWidth_initial_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
          windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-(c * Real.log l ^ 3)))
    (h_windowWidth_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
          let q := deriv (slopeCost μ) s₀
          ∀ l : ℝ, l₀ ≤ l →
            (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
            BddBelow (derivWindow μ q l) ∧
            deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
            deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
            (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
            c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
            windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
            ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
              windowWidth μ q l ≤ windowWidth μ q l' ∧
              windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l')
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
          P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ := by
  have hS := strictConvex_timeConstant_of_useful_of_inputs h_windowWidth_initial_of_useful
    h_windowWidth_bounds_of_useful h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ
  obtain ⟨_, _, hd, _⟩ := h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ
    (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨κ, hκ, hsub⟩ := exists_abs_subgradient_le_of_strictConvex μ hS T
  exact ⟨κ, hκ, fun t ht => hsub t ht _ (angle_slopeCost_deriv_support μ (hd t))⟩

private theorem angle_powWidth_le_windowWidth (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1) (l : ℝ)
    (hu : BddAbove (derivWindow μ (deriv (slopeCost μ) t) l))
    (hl : BddBelow (derivWindow μ (deriv (slopeCost μ) t) l)) :
    powWidth μ t l ≤ windowWidth μ (deriv (slopeCost μ) t) l := by
  have hsub : powDerivativeWindow μ t l ⊆ derivWindow μ (deriv (slopeCost μ) t) l :=
    fun _ h => h.2
  have hne := pow_derivativeWindow_nonempty μ t l
  exact sub_le_sub (csSup_le_csSup hu hne hsub) (csInf_le_csInf hl hne hsub)

private theorem angle_log_rate {C c b K : ℝ} (hC : 0 < C) (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ s : ℝ in atTop,
      2 * C * Real.exp (-(c * Real.log (b * Real.log s) ^ 3)) ≤ (Real.log s) ^ (-K) := by
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hb)
  have hp : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hr := (hp.comp hlog).const_mul_atTop hc
  filter_upwards [hr.eventually_ge_atTop (K + 1),
    hlog.eventually_ge_atTop (max 1 (Real.log (2 * C) - K * Real.log b)),
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with s hrate hlog' hs
  let x := Real.log (b * Real.log s)
  change K + 1 ≤ c * x ^ 2 at hrate
  have hx : 1 ≤ x := (le_max_left ..).trans hlog'
  have hlast : Real.log (2 * C) - K * Real.log b ≤ x := (le_max_right ..).trans hlog'
  have hmul := mul_le_mul_of_nonneg_right hrate (zero_le_one.trans hx)
  have hlogeq : x = Real.log b + Real.log (Real.log s) := Real.log_mul hb.ne' hs.ne'
  rw [← Real.exp_log (show 0 < 2 * C by positivity), ← Real.exp_add, Real.rpow_def_of_pos hs]
  apply Real.exp_le_exp.mpr
  change Real.log (2 * C) + -(c * x ^ 3) ≤ Real.log (Real.log s) * -K
  calc
    _ ≤ Real.log (2 * C) - (K + 1) * x := by
      have hh : (K + 1) * x ≤ c * x ^ 3 := by
        simpa only [pow_succ _ 2, ← mul_assoc] using hmul
      linarith only [hh]
    _ ≤ _ := by linear_combination hlast - K * hlogeq

private theorem angle_support_threshold (B : ℝ) {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    ∀ᶠ s : ℝ in atTop, 0 < s ∧
      B * (s ^ (-γ)) ^ (1 / 5 : ℝ) ≤ Real.exp (-(γ / 6 * Real.log s)) ∧
      Real.exp (-(γ / 6 * Real.log s)) ≤ θ := by
  have ha : 0 < γ / 30 := by positivity
  have hb : 0 < γ / 6 := by positivity
  have hθ' := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Real.tendsto_log_atTop.const_mul_atTop hb)).eventually (gt_mem_nhds hθ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop B, hθ'] with s hs hB' hθ'
  refine ⟨hs, ?_, hθ'.le⟩
  rw [← Real.rpow_mul hs.le, show -γ * (1 / 5) = -(γ / 5) by ring,
    show -(γ / 6 * Real.log s) = Real.log s * (-(γ / 6)) by ring, ← Real.rpow_def_of_pos hs,
    show -(γ / 6) = γ / 30 + -(γ / 5) by ring, Real.rpow_add hs]
  exact mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg hs.le _)

/-- `f:angle` (pl:1768–1776). -/
theorem direction_le_log_of_useful_of_inputs
    (h_windowWidth_initial_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
          windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-(c * Real.log l ^ 3)))
    (h_windowWidth_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
          let q := deriv (slopeCost μ) s₀
          ∀ l : ℝ, l₀ ≤ l →
            (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
            BddBelow (derivWindow μ q l) ∧
            deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
            deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
            (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
            c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
            windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
            ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
              windowWidth μ q l ≤ windowWidth μ q l' ∧
              windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l')
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
          P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ γ K : ℝ, 0 < γ → 0 < K →
      ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
        μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K) := by
  have hS := strictConvex_timeConstant_of_useful_of_inputs h_windowWidth_initial_of_useful
    h_windowWidth_bounds_of_useful h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ
  obtain ⟨_, hC1, _, _⟩ := h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ
    (1 / 4) (by norm_num) (by norm_num)
  norm_num at hC1
  obtain ⟨θ, hθ, hchart⟩ := pow_shrink_circle_le_width μ hS hC1
    (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ)
  obtain ⟨B, hB, hgap⟩ := exists_norm_fderiv_sub_le_rpow μ (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hC1
  norm_num at hgap
  obtain ⟨C, c, hC, hc, hinit⟩ := h_windowWidth_initial_of_useful F hU P hP μ hμ
  obtain ⟨_, l₀, _, _, _, _, _, _, hwindow⟩ := h_windowWidth_bounds_of_useful F hU P hP μ hμ
  intro γ K hγ _hK
  have hb : 0 < γ / 6 := by positivity
  have hl := Real.tendsto_log_atTop.const_mul_atTop hb
  filter_upwards [hl.eventually hinit, hl.eventually_ge_atTop l₀,
    angle_log_rate (K := K) hC hc hb, angle_support_threshold B hγ hθ]
    with s hwidth h₀ hrate hs e e' he he' h
  obtain ⟨_, hth, hθ'⟩ := hs
  have he₀' : e' ≠ 0 := by intro hh; rw [hh, norm_zero] at he'; norm_num at he'
  have hg₀ := sub_nonneg.mpr (fderiv_apply_le_norm μ he₀' (hC1.1 e' he₀') e)
  have hsmall := (hgap e e' he he').trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg₀ h (by norm_num)) hB.le).trans hth)
  let l := γ / 6 * Real.log s
  obtain ⟨t, ht⟩ := hchart e e' he he' l (hsmall.trans hθ') hsmall
  have ht₁ : |(t : ℝ)| ≤ 1 := abs_le.mpr t.property
  obtain ⟨_, hu, hlo, _⟩ := hwindow t ht₁ l h₀
  have hle := (angle_powWidth_le_windowWidth μ t l hu hlo).trans (hwidth t ht₁)
  exact ht.trans ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans
    (by simpa only [mul_assoc] using hrate))

end FPPCurvature
