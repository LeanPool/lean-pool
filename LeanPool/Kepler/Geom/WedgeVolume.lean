/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: SectorArea, Volume, WedgeVolume
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.Azim
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Circular Sector Area in ℂ (`Kepler.Geom.SectorArea`)

Computes the 2D Lebesgue measure of an open circular sector
`{z : ℂ | ‖z‖ < ρ ∧ 0 < z.arg ∧ z.arg < θ}` via `Complex.polarCoord` change of
variables (`sector_area`: `ρ² * θ / 2`), supporting the 3D wedge and lune volume
formulas in `Kepler.Geom.WedgeVolume` and `Kepler.Geom.LuneVolume`.
-/

@[expose] public section

/-! ### Section: `SectorArea` -/
section
open MeasureTheory Complex
open scoped Real ENNReal

noncomputable section

/-- The `ℝ≥0∞`-integral of `x ↦ x` over `(0, ρ)` is `ρ²/2` (for `ρ ≥ 0`). -/
theorem lintegral_Ioo_zero_ofReal_id {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ x in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal x = ENNReal.ofReal (ρ ^ 2 / 2) := by
  have h_int : IntegrableOn (fun x : ℝ => x) (Set.Ioo (0 : ℝ) ρ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hρ).mp
      intervalIntegral.intervalIntegrable_id
  have h_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) ρ)] (fun x : ℝ => x) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact hx.1.le
  have hIoo : ∫ x in Set.Ioo (0 : ℝ) ρ, x = ρ ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ, integral_id]
    ring
  rw [← hIoo, ofReal_integral_eq_lintegral_ofReal h_int h_nn]

/-- Area of the open circular sector of radius `ρ` and angle `θ`. -/
theorem sector_area {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) :
    volume {z : ℂ | ‖z‖ < ρ ∧ 0 < z.arg ∧ z.arg < θ} = ENNReal.ofReal (ρ ^ 2 * θ / 2) := by
  set S : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 < z.arg ∧ z.arg < θ}
  set A : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (0 : ℝ) θ
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_lt measurable_const Complex.measurable_arg).inter
        (measurableSet_Iio.preimage Complex.measurable_arg))
  have hA_meas : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hA_sub_T : A ⊆ Complex.polarCoord.target := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    rw [Complex.polarCoord_target]
    exact ⟨hr.1, by linarith [hφ.1, Real.pi_pos], lt_of_lt_of_le hφ.2 hθπ⟩
  have h_polar : volume S =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator_one hS_meas]
    exact (Complex.lintegral_comp_polarCoord_symm (S.indicator 1)).symm
  have h_point : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p)
        = A.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
    intro p hp
    rw [Complex.polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    have harg : (Complex.polarCoord.symm p).arg = p.2 := by
      rw [Complex.polarCoord_symm_apply, show (↑p.1 * (↑(Real.cos p.2) + ↑(Real.sin p.2) * I))
          = (↑p.1 * (Complex.cos ↑p.2 + Complex.sin ↑p.2 * I)) by
        rw [Complex.ofReal_cos, Complex.ofReal_sin]]
      exact Complex.arg_mul_cos_add_sin_mul_I hp1 ⟨hp.2.1, hp.2.2.le⟩
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    have hmem : Complex.polarCoord.symm p ∈ S ↔ p ∈ A := by
      simp only [S, A, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo, hnorm, harg]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨hp1, h1⟩, h2, h3⟩, fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    by_cases hpA : p ∈ A
    · rw [Set.indicator_of_mem hpA, Set.indicator_of_mem (hmem.mpr hpA)]; simp
    · rw [Set.indicator_of_notMem hpA, Set.indicator_of_notMem (mt hmem.mp hpA)]; simp
  have hT_to_A : ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p) =
      ∫⁻ p in A, ENNReal.ofReal p.1 := by
    rw [setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet h_point,
      setLIntegral_indicator hA_meas, Set.inter_eq_left.mpr hA_sub_T]
  rw [h_polar, hT_to_A]
  have hprod := setLIntegral_prod (μ := volume) (ν := volume)
    (s := Set.Ioo (0 : ℝ) ρ) (t := Set.Ioo (0 : ℝ) θ)
    (fun p : ℝ × ℝ => ENNReal.ofReal p.1)
    (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable
  change (∫⁻ (p : ℝ × ℝ) in Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (0 : ℝ) θ,
      ENNReal.ofReal p.1 ∂(volume.prod volume)) = ENNReal.ofReal (ρ ^ 2 * θ / 2)
  rw [hprod]
  simp_rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal, lintegral_Ioo_zero_ofReal_id hρ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end

/-! ### Section: `Volume` -/
section
open MeasureTheory
open scoped Topology Pointwise

namespace Kepler.Geom

/--
HOL `radial_norm r x C` (vol1.hl:18): `C` is a ball with `x` in its heart and `r` in its radius.
And the rays that follow from the `x` are closed in the inner diameter of the ball.
-/
def radialNorm (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  C ⊆ Metric.ball x r ∧
    ∀ u : V3, x + u ∈ C → ∀ t : ℝ, 0 < t → t * ‖u‖ < r → x + t • u ∈ C

/--
HOL `eventually_radial x C` (sphere.hl:452): There is a radius that gives `C` the radius direction.
-/
def EventuallyRadial (x : V3) (C : Set V3) : Prop :=
  ∃ r : ℝ, 0 < r ∧ radialNorm r x (C ∩ Metric.ball x r)

/--
Flyspeck references: `sol x C`, vol1.hl:651, `sol_spec`.
-/
noncomputable def sol (x : V3) (C : Set V3) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 < r ∧ MeasurableSet (C ∩ Metric.ball x r) ∧
      radialNorm r x (C ∩ Metric.ball x r)
    then 3 * volume.real (C ∩ Metric.ball x (Classical.choose h)) /
      (Classical.choose h) ^ 3
    else 0

/-! ## Real-Valued Measure Under Translation and Scaling -/

theorem volume_real_add_left (x : V3) (S : Set V3) :
    volume.real ((fun y : V3 => x + y) '' S) = volume.real S := by
  have h : (fun y : V3 => x + y) '' S = (fun z : V3 => -x + z) ⁻¹' S := by
    ext z
    exact ⟨fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy, fun hz => ⟨-x + z, hz, by simp⟩⟩
  rw [h, Measure.real_def, Measure.real_def, measure_preimage_add]

theorem volume_real_add_right (x : V3) (S : Set V3) :
    volume.real ((fun y : V3 => y + x) '' S) = volume.real S := by
  have h : (fun y : V3 => y + x) '' S = (fun z : V3 => z + -x) ⁻¹' S := by
    ext z
    exact ⟨fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy, fun hz => ⟨z + -x, hz, by simp⟩⟩
  rw [h, Measure.real_def, Measure.real_def, measure_preimage_add_right]

theorem volume_real_smul (c : ℝ) (S : Set V3) :
    volume.real (c • S) = |c| ^ 3 * volume.real S := by
  rw [Measure.real_def, Measure.real_def, Measure.addHaar_smul volume c S,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    show Module.finrank ℝ V3 = 3 by simp [V3, finrank_euclideanSpace], abs_pow]

/-! ## Radial Volume Scaling (`vol1.hl:458`, `lemma_r_r'`) -/

theorem radialNorm.volume_scaling {x : V3} {C : Set V3} {r s : ℝ}
    (hC : radialNorm r x C) (hs : 0 < s) (hsr : s < r) :
    volume.real (C ∩ Metric.ball x s) = volume.real C * (s / r) ^ 3 := by
  have hr : 0 < r := lt_trans hs hsr
  have hsrpos : 0 < s / r := div_pos hs hr
  have htr : 0 < r / s := div_pos hr hs
  have hCball : C ∩ Metric.ball x r = C := Set.inter_eq_left.mpr hC.1
  have hstep : ∀ {a b : ℝ} {y : V3}, 0 < a → a * b = r → ‖y - x‖ < b →
      a * ‖y - x‖ < r ∧ ‖x + a • (y - x) - x‖ < r := by
    intro a b y ha hab hy
    have h1 : a * ‖y - x‖ < r := by
      calc a * ‖y - x‖ < a * b := mul_lt_mul_of_pos_left hy ha
        _ = r := hab
    refine ⟨h1, ?_⟩
    simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha] using h1
  have himg : (fun y : V3 => x + (s / r) • (y - x)) '' (C ∩ Metric.ball x r) =
      C ∩ Metric.ball x s := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyC, hyball⟩, rfl⟩
      have hy_norm : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyball
      have hs_lt : (s / r) * ‖y - x‖ < s := by
        calc (s / r) * ‖y - x‖ < (s / r) * r := mul_lt_mul_of_pos_left hy_norm hsrpos
          _ = s := by field_simp
      refine ⟨hC.2 (y - x) (by simpa using hyC) (s / r) hsrpos (by linarith), ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs, abs_of_pos hr] using hs_lt
    · rintro ⟨hzC, hzball⟩
      have hz_norm : ‖z - x‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
      have ⟨ht_norm, hy_norm⟩ := hstep htr (by field_simp) hz_norm
      refine ⟨x + (r / s) • (z - x),
        ⟨hC.2 (z - x) (by simpa using hzC) (r / s) htr ht_norm,
          by simpa [Metric.mem_ball, dist_eq_norm] using hy_norm⟩, ?_⟩
      simp [add_sub_cancel_left, smul_smul, show (s / r) * (r / s) = 1 by field_simp]
  rw [← himg]
  have hcomp : (fun y : V3 => x + (s / r) • (y - x)) =
      (fun z : V3 => x + z) ∘ (fun w : V3 => (s / r) • w) ∘ (fun y : V3 => y + -x) := by
    funext y; simp [sub_eq_add_neg]
  rw [hcomp, Set.image_comp, Set.image_comp, Set.image_smul,
    volume_real_add_left, volume_real_smul, volume_real_add_right, hCball, abs_of_pos hsrpos]
  ring

/-! ## Specification of `sol` (`vol1.hl:651`) -/

/--
Any two radiuss that meet the detectable/repeated conditions give the same volume density.
-/
theorem sol_radius_independent {x : V3} {C : Set V3} {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₁r : radialNorm r₁ x (C ∩ Metric.ball x r₁))
    (h₂ : 0 < r₂) (h₂r : radialNorm r₂ x (C ∩ Metric.ball x r₂)) :
    3 * volume.real (C ∩ Metric.ball x r₁) / r₁ ^ 3 =
      3 * volume.real (C ∩ Metric.ball x r₂) / r₂ ^ 3 := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂ with H
  · exact (H h₂ h₂r h₁ h₁r (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  have hscale := radialNorm.volume_scaling h₂r h₁ hlt
  have hinter : C ∩ Metric.ball x r₁ = (C ∩ Metric.ball x r₂) ∩ Metric.ball x r₁ := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr (Metric.ball_subset_ball hle)]
  rw [hinter, hscale]
  have hr₂ : r₂ ≠ 0 := h₂.ne'
  field_simp

/--
HOL `sol_spec` (vol1.hl:651): `sol` 's volume density specification.
-/
theorem sol_spec {x : V3} {C : Set V3} {r : ℝ}
    (hr : 0 < r) (hm : MeasurableSet (C ∩ Metric.ball x r))
    (hrad : radialNorm r x (C ∩ Metric.ball x r)) :
    sol x C = 3 * volume.real (C ∩ Metric.ball x r) / r ^ 3 := by
  have hex : ∃ r' : ℝ, 0 < r' ∧ MeasurableSet (C ∩ Metric.ball x r') ∧
      radialNorm r' x (C ∩ Metric.ball x r') := ⟨r, hr, hm, hrad⟩
  rw [sol]
  split_ifs
  exact sol_radius_independent (Classical.choose_spec hex).1 (Classical.choose_spec hex).2.2
    hr hrad

end Kepler.Geom
end

/-! ### Section: `WedgeVolume` -/
noncomputable section
open MeasureTheory Complex
open scoped Real ENNReal


namespace Kepler.Geom

/-! ## Translation Invariance -/

private theorem collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases h : a = x
  · subst h
    simp only [sub_self]
    exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · have h' : a - x ≠ 0 := sub_ne_zero.mpr h
    rw [collinear3_iff_smul h, collinear3_iff_smul h']
    simp only [sub_zero]

private theorem azimSpec_zero_sub {x a b c : V3} {θ : ℝ} :
    AzimSpec x a b c θ ↔ AzimSpec 0 (a - x) (b - x) (c - x) θ := by
  unfold AzimSpec
  simp only [sub_zero, sub_ne_zero]
  rw [show dist a x = dist (a - x) 0 by rw [dist_eq_norm, dist_eq_norm, sub_zero]]

private theorem azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [collinear3_zero_sub (x := x) (a := a) (b := b),
    collinear3_zero_sub (x := x) (a := a) (b := c),
    show AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) from
      funext fun _ => propext azimSpec_zero_sub]

private theorem wedge_sub_self (x a b c : V3) :
    wedge x a b c = (fun y => x + y) '' wedge 0 (a - x) (b - x) (c - x) := by
  ext y
  rw [Set.mem_image]
  constructor
  · intro hy
    refine ⟨y - x, ?_, by abel⟩
    simp only [wedge, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨fun h => hy.1 ((collinear3_zero_sub (x := x) (a := a) (b := y)).mpr h),
      by rw [← azim_sub_self x a b y]; exact hy.2.1,
      by rw [← azim_sub_self x a b y, ← azim_sub_self x a b c]; exact hy.2.2⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [wedge, Set.mem_ofPred_eq] at hu ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [collinear3_zero_sub (x := x) (a := a) (b := x + u), add_sub_cancel_left]; exact hu.1
    · rw [azim_sub_self x a b (x + u), add_sub_cancel_left]; exact hu.2.1
    · rw [azim_sub_self x a b (x + u), add_sub_cancel_left, azim_sub_self x a b c]; exact hu.2.2

theorem volume_image_add_left (x : V3) (S : Set V3) :
    volume ((fun y : V3 => x + y) '' S) = volume S := by
  have h : (fun y : V3 => x + y) '' S = (fun z : V3 => -x + z) ⁻¹' S := by
    ext z
    exact ⟨fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy, fun hz => ⟨-x + z, hz, by simp⟩⟩
  rw [h, measure_preimage_add]

private theorem ball_sub_self (x : V3) (r : ℝ) :
    Metric.ball x r = (fun y => x + y) '' Metric.ball 0 r := by
  ext z
  constructor
  · intro hz
    refine ⟨z - x, ?_, by abel_nf⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  · rintro ⟨y, hy, rfl⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hy

/-- Diverse return: Moves the vertex to its original point. -/
theorem volume_ball_wedge_sub (z w w1 w2 : V3) (r : ℝ) :
    volume (Metric.ball z r ∩ wedge z w w1 w2) =
      volume (Metric.ball 0 r ∩ wedge 0 (w - z) (w1 - z) (w2 - z)) := by
  have hset : Metric.ball z r ∩ wedge z w w1 w2 =
      (fun y => z + y) '' (Metric.ball 0 r ∩ wedge 0 (w - z) (w1 - z) (w2 - z)) := by
    rw [ball_sub_self z r, wedge_sub_self z w w1 w2,
      Set.image_inter (f := fun y => z + y) (fun _ _ h => add_left_cancel h)]
  rw [hset, volume_image_add_left]

/-! ## Continuous Argument `ang` (Mapping `Complex.arg ∈ (-π, π]` to `[0, 2π)`) -/

/--
`[0, 2π)` horn: `arg < 0` plus `2π`.
-/
def angArg (t : ℝ) : ℝ := if t < 0 then t + 2 * Real.pi else t

/-- The conjunctive angle of the complex number. -/
def ang (z : ℂ) : ℝ := angArg z.arg

theorem measurable_angArg : Measurable angArg := by
  unfold angArg
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add_const _) measurable_id

theorem measurable_ang : Measurable ang := measurable_angArg.comp Complex.measurable_arg

theorem angArg_nonneg {t : ℝ} (ht : -Real.pi < t) : 0 ≤ angArg t := by
  unfold angArg
  split_ifs <;> linarith [Real.pi_pos]

theorem angArg_lt_two_pi {t : ℝ} (ht : t ≤ Real.pi) : angArg t < 2 * Real.pi := by
  unfold angArg
  split_ifs <;> linarith [Real.pi_pos]

theorem ang_nonneg (z : ℂ) : 0 ≤ ang z := angArg_nonneg (Complex.neg_pi_lt_arg z)
theorem ang_lt_two_pi (z : ℂ) : ang z < 2 * Real.pi := angArg_lt_two_pi (Complex.arg_le_pi z)

theorem ang_eq_arg_of_nonneg {z : ℂ} (h : 0 ≤ z.arg) : ang z = z.arg := by
  simp [ang, angArg, not_lt.mpr h]

theorem ang_eq_arg_add_of_neg {z : ℂ} (h : z.arg < 0) : ang z = z.arg + 2 * Real.pi := by
  simp [ang, angArg, h]

theorem exp_ang (z : ℂ) :
    Complex.exp (ang z * I) = Complex.exp (z.arg * I) := by
  by_cases h : z.arg < 0
  · rw [ang_eq_arg_add_of_neg h, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp
  · rw [ang_eq_arg_of_nonneg (not_lt.mp h)]

theorem ang_mul_exp (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp (ang z * I) := by
  rw [exp_ang]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/--
The true number of times does not change the `ang`.
-/
theorem ang_ofReal_mul_of_pos {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ang ((c : ℂ) * z) = ang z := by
  by_cases hz : z = 0
  · rw [hz, mul_zero]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hmem : ((c : ℂ)).arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hc.le, zero_add]
    exact Complex.arg_mem_Ioc z
  rw [ang, ang, Complex.arg_mul hc0 hz hmem, Complex.arg_ofReal_of_nonneg hc.le, zero_add]

/-! ## 2D Sector Area (Angles up to `2π`) -/

/--
Flyspeck references: `polarCoord`.
-/
def angSet (θ : ℝ) : Set ℝ :=
  {t : ℝ | -Real.pi < t ∧ t < Real.pi ∧ 0 < angArg t ∧ angArg t < θ}

theorem angSet_eq_Ioo {θ : ℝ} (hθ : θ ≤ Real.pi) : angSet θ = Set.Ioo 0 θ := by
  ext t
  rw [angSet, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨_, _, h3, h4⟩
    by_cases ht : t < 0
    · exfalso; simp only [angArg, ht, ↓reduceIte] at h4; linarith [Real.pi_pos]
    · simp only [angArg, ht, ↓reduceIte] at h3 h4; exact ⟨h3, h4⟩
  · rintro ⟨h1, h2⟩
    have ht : ¬ t < 0 := not_lt.mpr h1.le
    exact ⟨by linarith [Real.pi_pos], by linarith [h2, hθ],
      by simp [angArg, ht, h1], by simp [angArg, ht, h2]⟩

theorem angSet_eq_union {θ : ℝ} (hπθ : Real.pi < θ) (hθ2π : θ < 2 * Real.pi) :
    angSet θ = Set.Ioo (-Real.pi) (θ - 2 * Real.pi) ∪ Set.Ioo 0 Real.pi := by
  ext t
  rw [angSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases ht : t < 0
    · left; simp only [angArg, ht, ↓reduceIte] at h4; exact ⟨h1, by linarith⟩
    · right; simp only [angArg, ht, ↓reduceIte] at h3; exact ⟨h3, h2⟩
  · rintro (⟨h1, h4⟩ | ⟨h3, h2⟩)
    · have ht : t < 0 := by linarith
      exact ⟨h1, by linarith [Real.pi_pos],
        by simp [angArg, ht]; linarith [Real.pi_pos], by simp [angArg, ht]; linarith⟩
    · have ht : ¬ t < 0 := not_lt.mpr h3.le
      exact ⟨by linarith, h2, by simp [angArg, ht, h3], by simp [angArg, ht]; linarith⟩

theorem measurableSet_angSet {θ : ℝ} (hθ2π : θ < 2 * Real.pi) :
    MeasurableSet (angSet θ) := by
  by_cases hθ : θ ≤ Real.pi
  · rw [angSet_eq_Ioo hθ]; exact measurableSet_Ioo
  · rw [angSet_eq_union (not_le.mp hθ) hθ2π]
    exact measurableSet_Ioo.union measurableSet_Ioo

theorem volume_angSet {θ : ℝ} (hθ2π : θ < 2 * Real.pi) :
    volume (angSet θ) = ENNReal.ofReal θ := by
  by_cases hθ : θ ≤ Real.pi
  · rw [angSet_eq_Ioo hθ, Real.volume_Ioo, sub_zero]
  · have hπθ : Real.pi < θ := not_le.mp hθ
    rw [angSet_eq_union hπθ hθ2π,
      measure_union (Set.disjoint_left.mpr fun t ht1 ht2 => by
        rw [Set.mem_Ioo] at ht1 ht2; linarith) measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by
        linarith)]
    congr 1; ring

/--
`ang (e^{iθ}) = θ` versus `θ ∈ [0, 2π)`.
-/
theorem ang_exp_mul_I {θ : ℝ} (h0 : 0 ≤ θ) (h2π : θ < 2 * Real.pi) :
    ang (Complex.exp (θ * I)) = θ := by
  apply angle_eq_of_exp_eq (ang_nonneg _) (ang_lt_two_pi _) h0 h2π
  have h1 := ang_mul_exp (Complex.exp (θ * I))
  rw [Complex.norm_exp, show (θ * I).re = 0 by simp, Real.exp_zero, Complex.ofReal_one,
    one_mul] at h1
  exact h1.symm

/--
Radius `ρ`, angle `θ ∈ [0, 2π)` opening area.
-/
theorem sector_area_ang {ρ θ : ℝ} (hρ : 0 ≤ ρ) (_hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) :
    volume {z : ℂ | ‖z‖ < ρ ∧ 0 < ang z ∧ ang z < θ} =
      ENNReal.ofReal (ρ ^ 2 * θ / 2) := by
  set S : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 < ang z ∧ ang z < θ}
  set A : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) ρ ×ˢ angSet θ
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_lt measurable_const measurable_ang).inter
        (measurableSet_lt measurable_ang measurable_const))
  have hA_meas : MeasurableSet A := measurableSet_Ioo.prod (measurableSet_angSet hθ2π)
  have hA_sub_T : A ⊆ Complex.polarCoord.target := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    rw [Complex.polarCoord_target]
    exact ⟨hr.1, hφ.1, hφ.2.1⟩
  have h_polar : volume S =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator_one hS_meas]
    exact (Complex.lintegral_comp_polarCoord_symm (S.indicator 1)).symm
  have h_point : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p)
        = A.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
    intro p hp
    rw [Complex.polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    have harg : (Complex.polarCoord.symm p).arg = p.2 := by
      rw [Complex.polarCoord_symm_apply, show (↑p.1 * (↑(Real.cos p.2) + ↑(Real.sin p.2) * I))
          = (↑p.1 * (Complex.cos ↑p.2 + Complex.sin ↑p.2 * I)) by
        rw [Complex.ofReal_cos, Complex.ofReal_sin]]
      exact Complex.arg_mul_cos_add_sin_mul_I hp1 ⟨hp.2.1, hp.2.2.le⟩
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    have hmem : Complex.polarCoord.symm p ∈ S ↔ p ∈ A := by
      simp only [S, A, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo, angSet, hnorm, ang, harg]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨hp1, h1⟩, hp.2.1, hp.2.2, h2, h3⟩,
        fun ⟨⟨_, h1⟩, _, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    by_cases hpA : p ∈ A
    · rw [Set.indicator_of_mem hpA, Set.indicator_of_mem (hmem.mpr hpA)]; simp
    · rw [Set.indicator_of_notMem hpA, Set.indicator_of_notMem (mt hmem.mp hpA)]; simp
  have hT_to_A : ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p) =
      ∫⁻ p in A, ENNReal.ofReal p.1 := by
    rw [setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet h_point,
      setLIntegral_indicator hA_meas, Set.inter_eq_left.mpr hA_sub_T]
  rw [h_polar, hT_to_A]
  have hprod := setLIntegral_prod (μ := volume) (ν := volume)
    (s := Set.Ioo (0 : ℝ) ρ) (t := angSet θ)
    (fun p : ℝ × ℝ => ENNReal.ofReal p.1)
    (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable
  change (∫⁻ (p : ℝ × ℝ) in Set.Ioo (0 : ℝ) ρ ×ˢ angSet θ,
      ENNReal.ofReal p.1 ∂(volume.prod volume)) = ENNReal.ofReal (ρ ^ 2 * θ / 2)
  rw [hprod]
  simp_rw [setLIntegral_const, volume_angSet hθ2π]
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal, lintegral_Ioo_zero_ofReal_id hρ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ## Frame Linear Isometry `V3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℂ)` -/

private theorem zOf_norm_sq (e1 e2 : V3) (x : V3) :
    ‖zOf e1 e2 x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [zOf, sq]

private theorem zOf_self_left (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) :
    zOf e1 e2 e1 = 1 := by
  simp [zOf, he.1, he.2.2.2.1]

private theorem zOf_self_right (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) :
    zOf e1 e2 e2 = Complex.I := by
  simp [zOf, dotProduct_comm (e2 : Fin 3 → ℝ) e1, he.2.2.2.1, he.2.1]

private theorem zOf_axis_zero (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) :
    zOf e1 e2 e3 = 0 := by
  simp [zOf, dotProduct_comm (e3 : Fin 3 → ℝ) e1, dotProduct_comm (e3 : Fin 3 → ℝ) e2,
    he.2.2.2.2.1, he.2.2.2.2.2.1]

private theorem on3_norm_sq (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (x : V3) :
    ‖x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 + (x ⬝ᵥ e3) ^ 2 := by
  have h12 : e1 ⬝ᵥ e2 = 0 := he.2.2.2.1
  have h21 : e2 ⬝ᵥ e1 = 0 := by rwa [dotProduct_comm]
  have h13 : e1 ⬝ᵥ e3 = 0 := he.2.2.2.2.1
  have h31 : e3 ⬝ᵥ e1 = 0 := by rwa [dotProduct_comm]
  have h23 : e2 ⬝ᵥ e3 = 0 := he.2.2.2.2.2.1
  have h32 : e3 ⬝ᵥ e2 = 0 := by rwa [dotProduct_comm]
  rw [norm_sq_eq_dot, on3_expand he x]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul,
    he.1, he.2.1, he.2.2.1, h12, h21, h13, h31, h23, h32]
  ring

/--
The linear equidistance given by the right-hand ON frame is the `x ↦ (x ⬝ᵥ e3, zOf e1 e2 x)`.
-/
noncomputable def frameIsometry (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) :
    V3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℂ) where
  toLinearEquiv := LinearEquiv.ofBijective
    { toFun := fun (x : V3) => WithLp.toLp 2 (x ⬝ᵥ e3, zOf e1 e2 x)
      map_add' := fun x y => by
        apply congrArg (WithLp.toLp 2)
        ext <;> simp [add_dotProduct, zOf_add]
      map_smul' := fun c x => by
        apply congrArg (WithLp.toLp 2)
        ext <;> simp [smul_dotProduct, zOf_smul] }
    (by
      constructor
      · intro x y hxy
        have h := congrArg WithLp.ofLp hxy
        have h1 : x ⬝ᵥ e3 = y ⬝ᵥ e3 := congrArg Prod.fst h
        have h2 : zOf e1 e2 x = zOf e1 e2 y := congrArg Prod.snd h
        have hx1 : x ⬝ᵥ e1 = y ⬝ᵥ e1 := by simpa [zOf] using congrArg Complex.re h2
        have hx2 : x ⬝ᵥ e2 = y ⬝ᵥ e2 := by simpa [zOf] using congrArg Complex.im h2
        rw [on3_expand he x, on3_expand he y, h1, hx1, hx2]
      · intro z
        refine ⟨z.snd.re • e1 + z.snd.im • e2 + z.fst • e3, ?_⟩
        rw [WithLp.ext_iff]
        have hfst : ((z.snd.re • e1 + z.snd.im • e2 + z.fst • e3 : V3) ⬝ᵥ e3) = z.fst := by
          simp [add_dotProduct, smul_dotProduct, he.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1]
        have hsnd : zOf e1 e2 (z.snd.re • e1 + z.snd.im • e2 + z.fst • e3 : V3) = z.snd := by
          simp [zOf_add, zOf_smul, zOf_self_left e1 e2 e3 he,
            zOf_self_right e1 e2 e3 he, zOf_axis_zero e1 e2 e3 he, Complex.re_add_im]
        change ((z.snd.re • e1 + z.snd.im • e2 + z.fst • e3 : V3) ⬝ᵥ e3,
          zOf e1 e2 (z.snd.re • e1 + z.snd.im • e2 + z.fst • e3 : V3)) = _
        exact Prod.ext hfst hsnd)
  norm_map' := fun x => by
    change ‖(WithLp.toLp 2 (x ⬝ᵥ e3, zOf e1 e2 x) : WithLp 2 (ℝ × ℂ))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖x ⬝ᵥ e3‖ ^ 2 + ‖zOf e1 e2 x‖ ^ 2 = ‖x‖ ^ 2
    rw [zOf_norm_sq, Real.norm_eq_abs, sq_abs, on3_norm_sq e1 e2 e3 he x]
    ring

/--
Projection `x ↦ (x ⬝ᵥ e3, zOf e1 e2 x)` (a multiplier measure to `ℝ × ℂ`).
-/
theorem measurePreserving_proj (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) :
    MeasurePreserving (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) volume
      (volume.prod volume) := by
  have h1 : MeasurePreserving (frameIsometry e1 e2 e3 he) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have h2 : MeasurePreserving (WithLp.ofLp : WithLp 2 (ℝ × ℂ) → ℝ × ℂ) volume volume :=
    WithLp.volume_preserving_ofLp ℝ ℂ
  rw [show (volume : Measure (ℝ × ℂ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℂ] at h2
  exact h2.comp h1

/-! ## Unit Complex Rotations -/

/--
The unit multiplier `z ↦ u * z` is the same as the actual linear equidistance.
-/
noncomputable def cplxRot (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := LinearEquiv.ofBijective
    { toFun := fun z => u * z
      map_add' := fun z w => by ring
      map_smul' := fun c z => by simp [Complex.real_smul]; ring }
    (by
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
      exact ⟨fun z w h => mul_left_cancel₀ hu0 h,
        fun z => ⟨u⁻¹ * z, by change u * (u⁻¹ * z) = z; rw [← mul_assoc, mul_inv_cancel₀ hu0,
          one_mul]⟩⟩)
  norm_map' := fun z => by change ‖u * z‖ = ‖z‖; rw [Complex.norm_mul, hu, one_mul]

/--
Linear equilibrium preserves the `volume` image measure.
-/
private theorem volume_image_cplx (f : ℂ ≃ₗᵢ[ℝ] ℂ) (S : Set ℂ) (hS : MeasurableSet S) :
    volume (f '' S) = volume S := by
  rw [show f '' S = (f.symm : ℂ → ℂ) ⁻¹' S by
    ext z; exact ⟨fun ⟨y, hy, hyz⟩ => by simpa [← hyz] using hy, fun hz => ⟨f.symm z, hz,
      f.apply_symm_apply z⟩⟩]
  exact (LinearIsometryEquiv.measurePreserving f.symm).measure_preimage hS.nullMeasurableSet

/--
Rotates the size of the sector after `a⁻¹` around its original location.
-/
theorem volume_sector_rot {a : ℂ} (ha : a ≠ 0) {R θ : ℝ}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) :
    volume {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ang (a⁻¹ * ζ) ∧ ang (a⁻¹ * ζ) < θ} =
      ENNReal.ofReal (R ^ 2 * θ / 2) := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set u : ℂ := a / (‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a), div_self hnorm_pos.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have ha_eq : a = (‖a‖ : ℂ) * u := by
    have hne : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
    dsimp only [u]; field_simp
  have hkey : ∀ w : ℂ, a⁻¹ * w = ((‖a‖⁻¹ : ℝ) : ℂ) * (u⁻¹ * w) := by
    have ha' : a⁻¹ = u⁻¹ * ((‖a‖⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [ha_eq]
      rw [mul_inv_rev, ← Complex.ofReal_inv]
    intro w; rw [ha']; ring
  have hkeypos : (0 : ℝ) < (‖a‖ : ℝ)⁻¹ := inv_pos.mpr hnorm_pos
  have hset : {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ang (a⁻¹ * ζ) ∧ ang (a⁻¹ * ζ) < θ}
      = (cplxRot u hu) '' {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ang ζ ∧ ang ζ < θ} := by
    ext ζ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hζ
      refine ⟨u⁻¹ * ζ, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [Complex.norm_mul, norm_inv, hu, inv_one, one_mul]; exact hζ.1
      · have h := hζ.2.1; rw [hkey ζ, ang_ofReal_mul_of_pos hkeypos] at h; exact h
      · have h := hζ.2.2; rw [hkey ζ, ang_ofReal_mul_of_pos hkeypos] at h; exact h
      · change u * (u⁻¹ * ζ) = ζ; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    · rintro ⟨ζ', ⟨h1, h2, h3⟩, rfl⟩
      have hmem : u⁻¹ * (u * ζ') = ζ' := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      refine ⟨?_, ?_, ?_⟩
      · change ‖u * ζ'‖ < R; rw [Complex.norm_mul, hu, one_mul]; exact h1
      · change 0 < ang (a⁻¹ * (u * ζ'))
        rwa [hkey (u * ζ'), hmem, ang_ofReal_mul_of_pos hkeypos]
      · change ang (a⁻¹ * (u * ζ')) < θ
        rwa [hkey (u * ζ'), hmem, ang_ofReal_mul_of_pos hkeypos]
  have hS : MeasurableSet {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ang ζ ∧ ang ζ < θ} :=
    (measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_lt measurable_const measurable_ang).inter
        (measurableSet_lt measurable_ang measurable_const))
  rw [hset, volume_image_cplx (cplxRot u hu) _ hS]
  exact sector_area_ang hR hθ0 hθ2π

/-! ## Bridge Between `azim` and Planar Argument `ang` -/

/--
Under the axis frame, `azim 0 w w1 y` is equal to the continuous angle difference of `zOf` in the
plane projection.
-/
theorem azim_eq_ang_of_frame {w w1 y : V3} (e1 e2 e3 : V3)
    (he : Orthonormal3 e1 e2 e3) (hax : (w : V3) = dist w 0 • e3) (hw : w ≠ 0)
    (h1 : ¬ Collinear3 0 w w1) (hy : ¬ Collinear3 0 w y) :
    azim 0 w w1 y = ang ((zOf e1 e2 w1)⁻¹ * zOf e1 e2 y) := by
  have hax' : (w - 0 : V3) = dist w 0 • e3 := by rwa [sub_zero]
  obtain ⟨ψ, r1, ry, hr1, hry, hz1, hzy⟩ := azim_frame_spec h1 hy he hax' hw
  simp only [sub_zero] at hz1 hzy
  have hdiv : (zOf e1 e2 w1)⁻¹ * zOf e1 e2 y
      = ((ry / r1 : ℝ) : ℂ) * Complex.exp (azim 0 w w1 y * I) := by
    rw [← div_eq_inv_mul, hz1, hzy, exp_add_I, Complex.ofReal_div]
    field_simp [hr1.ne', Complex.exp_ne_zero]
  rw [hdiv, ang_ofReal_mul_of_pos (div_pos hry hr1),
    ang_exp_mul_I (azim_nonneg _ _ _ _) (azim_lt_two_pi _ _ _ _)]

/-! ## Projected `ball ∩ wedge` -/

private theorem dot_e3_rep (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (t : ℝ) (ζ : ℂ) :
    ((t • e3 + ζ.re • e1 + ζ.im • e2 : V3) ⬝ᵥ e3) = t := by
  simp [add_dotProduct, smul_dotProduct, he.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1]

private theorem zOf_rep (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (t : ℝ) (ζ : ℂ) :
    zOf e1 e2 (t • e3 + ζ.re • e1 + ζ.im • e2 : V3) = ζ := by
  simp [zOf_add, zOf_smul, zOf_self_left e1 e2 e3 he, zOf_self_right e1 e2 e3 he,
    zOf_axis_zero e1 e2 e3 he, Complex.re_add_im]

/--
The projection of `x ↦ (x ⬝ᵥ e3, zOf e1 e2 x)` is a double-shooting.
-/
theorem proj_rep (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (p : ℝ × ℂ) :
    (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x))
      (p.1 • e3 + p.2.re • e1 + p.2.im • e2) = p :=
  Prod.ext (dot_e3_rep e1 e2 e3 he p.1 p.2) (zOf_rep e1 e2 e3 he p.1 p.2)

/--
The characteristics of the spherical spherical shape (expressed in `ang`).
-/
theorem proj_mem_iff {w w1 w2 : V3} (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3)
    (hax : (w : V3) = dist w 0 • e3) (hw : w ≠ 0) (h1 : ¬ Collinear3 0 w w1)
    {r : ℝ} (hr : 0 ≤ r) (x : V3) :
    (x ∈ Metric.ball 0 r ∧ x ∈ wedge 0 w w1 w2) ↔
      ((x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 < r ^ 2 ∧ zOf e1 e2 x ≠ 0 ∧
        0 < ang ((zOf e1 e2 w1)⁻¹ * zOf e1 e2 x) ∧
        ang ((zOf e1 e2 w1)⁻¹ * zOf e1 e2 x) < azim 0 w w1 w2) := by
  have hax' : (w - 0 : V3) = dist w 0 • e3 := by rwa [sub_zero]
  have hnorm : ‖x‖ ^ 2 = (x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 := by
    rw [on3_norm_sq e1 e2 e3 he x, zOf_norm_sq]; ring
  rw [Metric.mem_ball, dist_zero_right, wedge, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hball, hcol, ha, hb⟩
    refine ⟨?_, by simpa using (zOf_ne_zero_iff he hax' hw x).mpr hcol, ?_, ?_⟩
    · rw [← hnorm]; exact (sq_lt_sq₀ (norm_nonneg x) hr).mpr hball
    · rwa [← azim_eq_ang_of_frame e1 e2 e3 he hax hw h1 hcol]
    · rwa [← azim_eq_ang_of_frame e1 e2 e3 he hax hw h1 hcol]
  · rintro ⟨hball, hz, ha, hb⟩
    have hcol : ¬ Collinear3 0 w x := (zOf_ne_zero_iff he hax' hw x).mp (by simpa using hz)
    refine ⟨?_, hcol, ?_, ?_⟩
    · rw [← hnorm] at hball; exact (sq_lt_sq₀ (norm_nonneg x) hr).mp hball
    · rwa [azim_eq_ang_of_frame e1 e2 e3 he hax hw h1 hcol]
    · rwa [azim_eq_ang_of_frame e1 e2 e3 he hax hw h1 hcol]

/--
The spherical spherical formation of the projection.
-/
theorem image_proj_ball_wedge {w w1 w2 : V3} (e1 e2 e3 : V3)
    (he : Orthonormal3 e1 e2 e3) (hax : (w : V3) = dist w 0 • e3) (hw : w ≠ 0)
    (h1 : ¬ Collinear3 0 w w1) {r : ℝ} (hr : 0 ≤ r) :
    (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) '' (Metric.ball 0 r ∩ wedge 0 w w1 w2)
      = {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2 ∧ p.2 ≠ 0 ∧
          0 < ang ((zOf e1 e2 w1)⁻¹ * p.2) ∧
          ang ((zOf e1 e2 w1)⁻¹ * p.2) < azim 0 w w1 w2} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (proj_mem_iff e1 e2 e3 he hax hw h1 hr x).mp hx
  · intro hp
    refine ⟨p.1 • e3 + p.2.re • e1 + p.2.im • e2, ?_, proj_rep e1 e2 e3 he p⟩
    refine (proj_mem_iff e1 e2 e3 he hax hw h1 hr _).mpr ?_
    rwa [dot_e3_rep e1 e2 e3 he p.1 p.2, zOf_rep e1 e2 e3 he p.1 p.2]

/-! ## Integral Evaluation -/

private theorem norm_lt_sqrt_iff (R : ℝ) (ζ : ℂ) :
    ‖ζ‖ < Real.sqrt R ↔ ‖ζ‖ ^ 2 < R := by
  rcases le_total 0 R with hR | hR
  · rw [Real.lt_sqrt (norm_nonneg ζ), sq]
  · rw [Real.sqrt_eq_zero_of_nonpos hR]
    exact ⟨fun h => absurd h (not_lt.mpr (norm_nonneg ζ)),
      fun h => absurd h (not_lt.mpr (by linarith [hR, sq_nonneg ‖ζ‖]))⟩

/--
`∫⁻ t, ofReal ((r²-t²)θ/2) = ofReal (2r³θ/3)` (not zero points only on `(-r,r)`).
-/
theorem lintegral_parabola {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) :
    ∫⁻ t : ℝ, ENNReal.ofReal ((r ^ 2 - t ^ 2) * θ / 2) =
      ENNReal.ofReal (2 * r ^ 3 * θ / 3) := by
  set s : Set ℝ := Set.Ioo (-r) r
  have hsupp : ∀ t, t ∉ s → ENNReal.ofReal ((r ^ 2 - t ^ 2) * θ / 2) = 0 := by
    intro t ht
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rw [ENNReal.ofReal_eq_zero]
    have hsq : r ^ 2 ≤ t ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hr]
      rcases ht with ht | ht
      · exact le_trans (by linarith) (neg_le_abs t)
      · exact ht.trans (le_abs_self t)
    nlinarith [hθ, hsq]
  have h1 : ∫⁻ t : ℝ, ENNReal.ofReal ((r ^ 2 - t ^ 2) * θ / 2)
      = ∫⁻ t in s, ENNReal.ofReal ((r ^ 2 - t ^ 2) * θ / 2) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext t
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hsupp t ht]
  rw [h1]
  have h_int : IntegrableOn (fun t : ℝ => (r ^ 2 - t ^ 2) * θ / 2) s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -r ≤ r)).mp
      (Continuous.intervalIntegrable (by fun_prop) (-r) r)
  have h_nn : 0 ≤ᵐ[volume.restrict s] (fun t : ℝ => (r ^ 2 - t ^ 2) * θ / 2) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have ht2 : t ^ 2 < r ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg hr]
      exact abs_lt.mpr ht
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  have hint : ∫ t in s, (r ^ 2 - t ^ 2) * θ / 2 = 2 * r ^ 3 * θ / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    simp_rw [show ∀ t : ℝ, (r ^ 2 - t ^ 2) * θ / 2 = (r ^ 2 * θ / 2) - (θ / 2) * t ^ 2 from
      fun t => by ring]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [hint]

/-! ## Main Theorem -/

/--
`z = 0` Case.
-/
theorem volume_ball_wedge_zero {w w1 w2 : V3} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball 0 r ∩ wedge 0 w w1 w2) =
      ENNReal.ofReal (azim 0 w w1 w2 * 2 * r ^ 3 / 3) := by
  by_cases hdeg : Collinear3 0 w w1 ∨ Collinear3 0 w w2
  · have hz : azim 0 w w1 w2 = 0 := by simp [azim, hdeg]
    have hwedge : wedge 0 w w1 w2 = ∅ := by
      ext y
      simp only [wedge, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, hlt⟩
      rw [hz] at hlt
      exact absurd hlt (not_lt.mpr (azim_nonneg 0 w w1 y))
    simp [hwedge, hz]
  · obtain ⟨hw1, hw2⟩ := not_or.mp hdeg
    have hw : w ≠ 0 := fun h => hw1 (by rw [h]; exact collinear3_of_eq rfl)
    obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul w hw
    have hax : (w : V3) = dist w 0 • e3 := by rwa [dist_eq_norm, sub_zero]
    have hax' : (w - 0 : V3) = dist w 0 • e3 := by rwa [sub_zero]
    set a : ℂ := zOf e1 e2 w1
    have ha : a ≠ 0 := by simpa [a] using (zOf_ne_zero_iff he hax' hw w1).mpr hw1
    set θ : ℝ := azim 0 w w1 w2
    have hθ0 : 0 ≤ θ := azim_nonneg 0 w w1 w2
    have hθ2π : θ < 2 * Real.pi := azim_lt_two_pi 0 w w1 w2
    set T : Set (ℝ × ℂ) :=
      {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2 ∧ p.2 ≠ 0 ∧
        0 < ang (a⁻¹ * p.2) ∧ ang (a⁻¹ * p.2) < θ}
    have himg : (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ''
        (Metric.ball 0 r ∩ wedge 0 w w1 w2) = T :=
      image_proj_ball_wedge e1 e2 e3 he hax hw hw1 hr
    have hT_meas : MeasurableSet T := by
      have h1 : MeasurableSet {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2} :=
        measurableSet_lt ((measurable_fst.pow_const 2).add
          (measurable_snd.norm.pow_const 2)) measurable_const
      have h2 : MeasurableSet {p : ℝ × ℂ | p.2 ≠ 0} :=
        (measurableSet_singleton (0 : ℂ)).compl.preimage measurable_snd
      have h3 : MeasurableSet {p : ℝ × ℂ | 0 < ang (a⁻¹ * p.2)} :=
        measurableSet_lt measurable_const
          (measurable_ang.comp (measurable_const.mul measurable_snd))
      have h4 : MeasurableSet {p : ℝ × ℂ | ang (a⁻¹ * p.2) < θ} :=
        measurableSet_lt (measurable_ang.comp (measurable_const.mul measurable_snd))
          measurable_const
      rw [show T = {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2} ∩ {p | p.2 ≠ 0} ∩
          {p | 0 < ang (a⁻¹ * p.2)} ∩ {p | ang (a⁻¹ * p.2) < θ} by
        ext p; simp [T, and_assoc]]
      exact ((h1.inter h2).inter h3).inter h4
    have hproj := measurePreserving_proj e1 e2 e3 he
    have hvol : volume (Metric.ball 0 r ∩ wedge 0 w w1 w2) =
        (volume.prod volume) T := by
      have hinj : Function.Injective (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) := by
        intro x y h
        have h1 : x ⬝ᵥ e3 = y ⬝ᵥ e3 := congrArg Prod.fst h
        have h2 : zOf e1 e2 x = zOf e1 e2 y := congrArg Prod.snd h
        have hx1 : x ⬝ᵥ e1 = y ⬝ᵥ e1 := by simpa [zOf] using congrArg Complex.re h2
        have hx2 : x ⬝ᵥ e2 = y ⬝ᵥ e2 := by simpa [zOf] using congrArg Complex.im h2
        rw [on3_expand he x, on3_expand he y, h1, hx1, hx2]
      have hpre : Metric.ball 0 r ∩ wedge 0 w w1 w2 =
          (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹' T := by
        rw [← himg]
        ext x
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [hinj hyx] at hy⟩
      rw [hpre]
      exact hproj.measure_preimage hT_meas.nullMeasurableSet
    rw [hvol, Measure.prod_apply hT_meas]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) =
        ENNReal.ofReal ((r ^ 2 - t ^ 2) * θ / 2) := by
      intro t
      have hset : Prod.mk t ⁻¹' T =
          {ζ : ℂ | ‖ζ‖ < Real.sqrt (r ^ 2 - t ^ 2) ∧ 0 < ang (a⁻¹ * ζ) ∧
            ang (a⁻¹ * ζ) < θ} := by
        ext ζ
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, _, h3, h4⟩
          exact ⟨(norm_lt_sqrt_iff _ ζ).mpr (by linarith), h3, h4⟩
        · rintro ⟨h1, h3, h4⟩
          refine ⟨?_, ?_, h3, h4⟩
          · rw [norm_lt_sqrt_iff] at h1; linarith
          · intro hz
            rw [hz, mul_zero] at h3
            simp [ang, angArg] at h3
      rw [hset]
      rcases le_total (t ^ 2) (r ^ 2) with ht | ht
      · rw [volume_sector_rot ha (Real.sqrt_nonneg _) hθ0 hθ2π, Real.sq_sqrt (by linarith)]
      · have hsqrt0 : Real.sqrt (r ^ 2 - t ^ 2) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (by linarith)
        have hempty : {ζ : ℂ | ‖ζ‖ < Real.sqrt (r ^ 2 - t ^ 2) ∧ 0 < ang (a⁻¹ * ζ) ∧
            ang (a⁻¹ * ζ) < θ} = ∅ := by
          ext ζ; simp [hsqrt0, not_lt.mpr (norm_nonneg ζ)]
        rw [hempty, measure_empty]
        exact (ENNReal.ofReal_eq_zero.mpr (by nlinarith [hθ0])).symm
    simp_rw [hslice]
    rw [lintegral_parabola hr hθ0]
    congr 1
    ring

/-- HOL Light Flyspeck `VOLUME_BALL_WEDGE`(`Multivariate/flyspeck.ml:5452`). -/
theorem volume_ball_wedge {z w w1 w2 : V3} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball z r ∩ wedge z w w1 w2)
      = ENNReal.ofReal (azim z w w1 w2 * 2 * r ^ 3 / 3) := by
  rw [volume_ball_wedge_sub z w w1 w2 r, azim_sub_self z w w1 w2]
  exact volume_ball_wedge_zero hr

end Kepler.Geom
end
