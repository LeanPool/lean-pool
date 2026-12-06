/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ForceSliceMoments
public import LeanPool.C173.C173PhysicalIncrement
public import LeanPool.C173.C173StepMoments
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The frozen cubic force error in the actual C173 additive-noise dynamics. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- A Gibbs-started shifted path has an integrable squared frozen-drift error bounded
by a constant times the cube of the elapsed time. -/
theorem physical_frozenDrift_second_moment_of_fourth_increments {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (y : Ω → ℝ → ι → ℝ) (hStart : HasLaw (fun w => y w 0) (gibbsMeasure g h K T) μ)
    {H : ℝ}
    (hNoise : AEStronglyMeasurable (fun z : Ω × ℝ => additiveNoise W T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hState : ∀ t ∈ Icc 0 H, AEStronglyMeasurable (fun w => y w t + additiveNoise W T w t) μ)
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v => y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s)
    (hJoint : AEStronglyMeasurable
      (fun z : Ω × ℝ => quarticForce K g h (y z.1 z.2 + additiveNoise W T z.1 z.2))
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hSteps : ∃ D : ℝ, 0 ≤ D ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ H → b - a ≤ 1 →
      let X (t : ℝ) (w : Ω) := y w t + additiveNoise W T w t
      Integrable (fun w => ‖X b w - X a w‖ ^ (4 : ℝ)) μ ∧
        (∫ w, ‖X b w - X a w‖ ^ (4 : ℝ) ∂μ) ≤ D * (b - a) ^ (2 : ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ H → b - a ≤ 1 →
      let X (t : ℝ) (w : Ω) := y w t + additiveNoise W T w t
      let R (w : Ω) := -(∫ t in a..b, quarticForce K g h (X t w))
      let B (w : Ω) := -quarticForce K g h (X a w)
      Integrable (fun w => ‖R w - (b - a) • B w‖ ^ 2) μ ∧
        (∫ w, ‖R w - (b - a) • B w‖ ^ 2 ∂μ) ≤ L * (b - a) ^ 3 := by
  let X (t : ℝ) (w : Ω) := y w t + additiveNoise W T w t
  let G (s : ℝ) (w : Ω) := quarticForce K g h (X s w)
  have hq4 : (1 : ℝ) ≤ 4 := by norm_num
  have hq2 : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨D, hD, hStep⟩ := hSteps
  obtain ⟨M0, hM0, hRadius⟩ :=
    gibbsBrownian_uniformRadiusMoments hW g h K hg hT y hStart hNoise hState hPath 4 hq4
  obtain ⟨C, hC, hForceDiff⟩ := quarticForce_sub_rpow_moment (Ω := Ω) K g h
  let A := (2 : ℝ) ^ (4 : ℝ) * (3 : ℝ) ^ ((4 : ℝ) - 1) * (1 + M0 + M0)
  let L := C ^ (2 : ℝ) * A ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ H) :
      AEStronglyMeasurable (fun z : Ω × ℝ => G z.2 z.1)
        (μ.prod (volume.restrict (Ioc a b))) :=
    hJoint.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono_set _ (fun _ hu => ⟨ha.trans_lt hu.1, hu.2.trans hb⟩)))
  refine ⟨L, hL, ?_⟩
  intro a b ha hab hb hsmall
  dsimp only
  let J (z : Ω × ℝ) := G a z.1 - G z.2 z.1
  have haH : a ∈ Icc 0 H := ⟨ha, hab.le.trans hb⟩
  have hAt : AEStronglyMeasurable (G a) μ :=
    (continuous_quarticForce K g h).comp_aestronglyMeasurable (hState a haH)
  have hJm : AEStronglyMeasurable J (μ.prod (volume.restrict (Ioc a b))) :=
    hAt.comp_fst.sub (hJ a b ha hb)
  have hMotion (s : ℝ) (hs : s ∈ Ioc a b) :
      Integrable (fun w => ‖J (w, s)‖ ^ (2 : ℝ)) μ ∧
      (∫ w, ‖J (w, s)‖ ^ (2 : ℝ) ∂μ) ≤ L * (s - a) ^ ((2 : ℝ) / 2) := by
    have hsH : s ∈ Icc 0 H := ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    have hsmall' : s - a ≤ 1 := (sub_le_sub_right hs.2 _).trans hsmall
    have hXa := hRadius ⟨a,haH⟩
    have hXs := hRadius ⟨s,hsH⟩
    obtain ⟨hAi, hAb⟩ := statePairWeight_rpow_moment hq4
      (hState s hsH) (hState a haH) hXs.1 hXa.1 hXs.2 hXa.2
    have hstep := hStep ha hs.1 hsH.2 hsmall'
    have h4 : (2 : ℝ) * 2 = 4 := by norm_num
    obtain ⟨hi, hbound⟩ := hForceDiff (q := 2) (X := X s) (Y := X a)
      (A := A) (B := D) (δ := s - a) (by norm_num) hA hD (sub_nonneg.mpr hs.1.le)
      (hState s hsH) (hState a haH)
      (by rw [h4]; exact hAi) (by rw [h4]; exact hstep.1)
      (by rw [h4]; exact hAb) (by rw [h4]; exact hstep.2)
    have hnorm (w : Ω) : ‖J (w, s)‖ = ‖G s w - G a w‖ := norm_sub_rev _ _
    exact ⟨by simpa only [hnorm, G] using hi, by simpa only [hnorm, G, L] using hbound⟩
  have hMotionAE : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      Integrable (fun w => ‖J (w, s)‖ ^ (2 : ℝ)) μ ∧
      (∫ w, ‖J (w, s)‖ ^ (2 : ℝ) ∂μ) ≤ L * (b - a) ^ ((2 : ℝ) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨hi, hm⟩ := hMotion s hs
    exact ⟨hi, hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_nonneg.mpr hs.1.le) (sub_le_sub_right hs.2 a) (by norm_num)) hL)⟩
  obtain ⟨hJi, hJ2⟩ := drift_product_integrable hq2 hJm hMotionAE
  have hi := driftNormMoment_integrable hab hq2 hJi hJ2
  have hbound := frozen_drift_moment_bound hab hq2 hL hJm hMotion
  have hshift : ∀ᵐ w ∂μ,
      -(∫ s in a..b, G s w) - (b - a) • (-G a w) = ∫ s in a..b, J (w, s) := by
    filter_upwards [ae_physical_increment_eq_noise_sub_force W T K g h y hPath] with w hw
    have hiw : IntervalIntegrable (fun s => G s w) volume a b := (hw ha hab.le hb).1
    dsimp only [J]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hiw, intervalIntegral.integral_const,
      smul_neg]
    abel
  have hshift2 : (fun w => ‖-(∫ s in a..b, G s w) - (b - a) • (-G a w)‖ ^ 2) =ᵐ[μ]
      (fun w => ‖∫ s in a..b, J (w, s)‖ ^ 2) := by
    filter_upwards [hshift] with w hw
    rw [hw]
  have hsqi : Integrable (fun w => ‖∫ s in a..b, J (w, s)‖ ^ 2) μ := by
    simpa only [Real.rpow_two] using hi
  refine ⟨hsqi.congr hshift2.symm, ?_⟩
  change (∫ w, ‖-(∫ s in a..b, G s w) - (b - a) • (-G a w)‖ ^ 2 ∂μ) ≤
    L * (b - a) ^ 3
  rw [integral_congr_ae hshift2]
  have hexp : 3 * (2 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
  simpa only [Real.rpow_two, hexp, Real.rpow_natCast] using hbound

end C173
