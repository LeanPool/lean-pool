/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-! # Polar Collar -/

@[expose] public section

open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section

namespace U22E.ExteriorCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Exact angular and radial integration of a continuous density on a half-open shell.
The radius is translated by the inner radius, and the Jacobian is retained. -/
theorem annulus_integral_polar (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → ℝ} (hF : Continuous F) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    (∫ x in {x : E | a < ‖x‖ ∧ ‖x‖ ≤ a+s}, F x ∂μ) =
    ∫ ω : sphere (0:E) 1, (∫ t in 0..s,
      (a+t)^(Module.finrank ℝ E - 1) * F ((a+t) • (ω:E))) ∂μ.toSphere := by
  let n := Module.finrank ℝ E - 1
  let S : Set E := {x | ‖x‖ ∈ Ioc a (a+s)}
  let H : E → ℝ := S.indicator F
  let T := sphere (0:E) 1 × Ioi (0:ℝ)
  let G (z : T) : ℝ := H (z.2.val • z.1.val)
  have hS : MeasurableSet S := measurable_norm measurableSet_Ioc
  have hInt : Integrable H μ := by
    apply (integrable_indicator_iff hS).2
    apply (hF.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall (0:E)
        (a+s))).mono_set
    intro x hx
    exact mem_closedBall_zero_iff.mpr hx.2
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  have hcomp : (G ∘ homeomorphUnitSphereProd E) = fun x : ({(0:E)}ᶜ : Set E) ↦ H x.val := by
    ext x
    change H (((homeomorphUnitSphereProd E).symm ((homeomorphUnitSphereProd E) x)).val) = _
    simp
  have hGI : Integrable G (μ.toSphere.prod (Measure.volumeIoiPow n)) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _) (g := G)).mp
    rw [hcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton
        (0:E)).compl).mp hInt.integrableOn
  calc
    _ = ∫ x, H x ∂μ := (integral_indicator hS).symm
    _ = ∫ x : ({(0:E)}ᶜ : Set E), H x.val ∂μ.comap (↑) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl H, restrict_compl_singleton]
    _ = ∫ z, G z ∂μ.toSphere.prod (Measure.volumeIoiPow n) := by
      rw [← hcomp]
      exact hp.integral_comp (Homeomorph.measurableEmbedding _) G
    _ = _ := by
      rw [integral_prod _ hGI]
      apply integral_congr_ae
      filter_upwards with ω
      have hw : ‖(ω:E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
      have hexpr (r : Ioi (0:ℝ)) :
          G (ω,r) = (Ioc a (a+s)).indicator (fun y : ℝ ↦ F (y • (ω:E))) r.val := by
        have hnorm : ‖r.val • (ω:E)‖ = r.val := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp r.property), hw]
        simp [G, H, S, indicator, hnorm]
      change (∫ r : Ioi (0:ℝ), G (ω,r) ∂Measure.volumeIoiPow n) = _
      simp_rw [hexpr]
      rw [Measure.volumeIoiPow]
      simp only [ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (by fun_prop),
        integral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦
          Real.toNNReal (r ^ n) • (Ioc a (a+s)).indicator (fun y : ℝ ↦ F (y • (ω:E))) r)]
      let J (r : ℝ) := r^n * F (r • (ω:E))
      have hid : (∫ r in Ioi (0:ℝ), Real.toNNReal (r^n) •
          (Ioc a (a+s)).indicator (fun y : ℝ ↦ F (y • (ω:E))) r) =
          ∫ r in Ioi (0:ℝ), (Ioc a (a+s)).indicator J r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases h : r ∈ Ioc a (a+s) <;>
          simp [indicator, h, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), J]
      rw [hid, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc a (a+s) ⊆ Ioi 0 from fun r hr ↦ ha.trans hr.1),
        ← intervalIntegral.integral_of_le (by linarith : a ≤ a+s)]
      simpa [J, n] using (intervalIntegral.integral_comp_add_left (a := 0) (b := s) J a).symm


end U22E.ExteriorCollar
