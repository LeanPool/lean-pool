/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalBandWaves
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Half-line endpoint pairings with exponential damping. The damping is
removed on the position side by L² integrability and on the momentum side
after subtracting the two endpoint kernels. -/

@[expose] public section

noncomputable section

namespace C112

open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

/-- The Fourier phase times the free-evolution phase at an endpoint. -/
def endpointPhase (τ x u : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (u * x) : ℝ) * Complex.I) * freePhase τ u

theorem endpointPhase_norm (τ x u : ℝ) : ‖endpointPhase τ x u‖ = 1 := by
  rw [endpointPhase, norm_mul, freePhase_norm, mul_one]
  have h (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  exact h _

theorem endpointPhase_pair (τ x u v : ℝ) :
    conj (endpointPhase τ x u) * endpointPhase τ x v =
      Complex.exp ((τ * (u ^ 2 - v ^ 2) : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * (v - u) * x : ℝ) * Complex.I) := by
  simp only [endpointPhase, freePhase, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The position wave at time `τ` for momentum data on the band. -/
def bandWave (τ a b : ℝ) (f : LineRegion (Ioo a b)) (x : ℝ) : ℂ :=
  ∫ u in Ioo a b, endpointPhase τ x u * f u

/-- The pointwise product used for the endpoint position pairing. -/
def endpointPair (τ a b : ℝ) (f g : LineRegion (Ioo a b)) (x : ℝ) : ℂ :=
  conj (bandWave τ a b f x) * bandWave τ a b g x

theorem endpointPair_integrable (τ a b : ℝ) (f g : LineRegion (Ioo a b)) :
    Integrable (endpointPair τ a b f g) := by
  let F := positionAt τ (extendRegion _ measurableSet_Ioo f)
  let G := positionAt τ (extendRegion _ measurableSet_Ioo g)
  have hF : (fun x => F x) =ᵐ[volume] bandWave τ a b f := by
    exact (positionAt_extendBand_ae τ a b f).mono fun _ hx => hx
  have hG : (fun x => G x) =ᵐ[volume] bandWave τ a b g := by
    exact (positionAt_extendBand_ae τ a b g).mono fun _ hx => hx
  apply (L2.integrable_inner (𝕜 := ℂ) F G).congr
  filter_upwards [hF, hG] with x hf hg
  change inner ℂ (F x) (G x) = _
  rw [hf, hg]
  simp only [endpointPair, RCLike.inner_apply']

/-- Endpoint projection matrix elements in the literal band wavefunctions. -/
theorem leftProjectionAt_band_inner (τ a b : ℝ) (f g : LineRegion (Ioo a b)) :
    inner ℂ (extendRegion _ measurableSet_Ioo f)
        (leftProjectionAt τ (extendRegion _ measurableSet_Ioo g)) =
      ∫ x in Iio (0 : ℝ), endpointPair τ a b f g x := by
  let F := positionAt τ (extendRegion _ measurableSet_Ioo f)
  let G := positionAt τ (extendRegion _ measurableSet_Ioo g)
  let P := lineCut (Iio (0 : ℝ)) measurableSet_Iio
  change inner ℂ (extendRegion _ measurableSet_Ioo f) ((positionAt τ).adjoint (P G)) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ F (P G) = _
  rw [L2.inner_def, ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [lineCut_apply_ae _ measurableSet_Iio G,
    positionAt_extendBand_ae τ a b f, positionAt_extendBand_ae τ a b g] with x hP hF hG
  change inner ℂ (F x) (P G x) = _
  change F x = bandWave τ a b f x at hF
  change G x = bandWave τ a b g x at hG
  rw [hP, hF]
  by_cases hx : x < 0
  · simp only [mem_Iio.mpr hx, indicator_of_mem, hG]
    simp only [endpointPair, RCLike.inner_apply']
  · simp [hx]

theorem tendsto_damped_endpointPair (τ a b : ℝ) (f g : LineRegion (Ioo a b)) :
    Tendsto (fun ε : ℝ => ∫ x in Iio (0 : ℝ),
      (Real.exp (ε * x) : ℂ) * endpointPair τ a b f g x) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x in Iio (0 : ℝ), endpointPair τ a b f g x)) := by
  let μ : Measure ℝ := volume.restrict (Iio (0 : ℝ))
  have hInt : Integrable (endpointPair τ a b f g) μ := (endpointPair_integrable τ a b f g).restrict
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun x => ‖endpointPair τ a b f g x‖)
  · exact Eventually.of_forall fun ε =>
      (Continuous.aestronglyMeasurable (by fun_prop :
        Continuous (fun x : ℝ => (Real.exp (ε * x) : ℂ)))).mul hInt.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iio] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have he : Real.exp (ε * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.le hx.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he
      (norm_nonneg (endpointPair τ a b f g x))
  · exact hInt.norm
  · exact Eventually.of_forall fun x => by
      have h : Continuous (fun ε : ℝ => (Real.exp (ε * x) : ℂ) *
          endpointPair τ a b f g x) := by fun_prop
      simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private theorem bandInput_integrable (a b : ℝ) (f : LineRegion (Ioo a b)) :
    Integrable (fun u => f u) (volume.restrict (Ioo a b)) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  exact (Lp.memLp f).integrable (by norm_num)

private theorem ae_damped_endpointPhase_prod_integrable (τ a b ε : ℝ) (hε : 0 < ε)
    (f g : LineRegion (Ioo a b)) :
    Integrable (fun z : ℝ × (ℝ × ℝ) => (Real.exp (ε * z.1) : ℂ) *
      (conj (endpointPhase τ z.1 z.2.1 * f z.2.1) *
        (endpointPhase τ z.1 z.2.2 * g z.2.2)))
      ((volume.restrict (Iio (0 : ℝ))).prod
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) := by
  have hd : IntegrableOn (fun x => Real.exp (ε * x)) (Iio (0 : ℝ)) :=
    (integrableOn_exp_mul_Iic hε 0).mono_set Iio_subset_Iic_self
  have hbound := hd.mul_prod ((bandInput_integrable a b f).norm.mul_prod
    (bandInput_integrable a b g).norm)
  refine hbound.mono' ?_ ?_
  · have hp (p : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ) → ℝ)
        (hp : Continuous p) (hq : Continuous q) :
        Continuous (fun z => endpointPhase τ (p z) (q z)) := by
      unfold endpointPhase freePhase
      fun_prop
    exact (show Continuous (fun z : ℝ × (ℝ × ℝ) =>
        (Real.exp (ε * z.1) : ℂ)) by fun_prop).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        ((hp Prod.fst (fun z => z.2.1) continuous_fst
          (continuous_fst.comp continuous_snd)).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable f).comp_fst.comp_snd))).mul
        ((hp Prod.fst (fun z => z.2.2) continuous_fst
          (continuous_snd.comp continuous_snd)).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable g).comp_snd.comp_snd)))
  · exact Eventually.of_forall fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      simp [endpointPhase_norm]

/-- Fubini for the damped physical endpoint pairing. -/
theorem damped_endpointPair_eq_band_integral (τ a b ε : ℝ) (hε : 0 < ε)
    (f g : LineRegion (Ioo a b)) :
    (∫ x in Iio (0 : ℝ), (Real.exp (ε * x) : ℂ) * endpointPair τ a b f g x) =
      ∫ z : ℝ × ℝ, conj (f z.1) * g z.2 *
        (Complex.exp ((τ * (z.1 ^ 2 - z.2 ^ 2) : ℝ) * Complex.I) /
          ((ε : ℂ) + (2 * Real.pi * (z.2 - z.1) : ℝ) * Complex.I))
        ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let ν : Measure ℝ := volume.restrict (Iio (0 : ℝ))
  let k (x : ℝ) (z : ℝ × ℝ) : ℂ := (Real.exp (ε * x) : ℂ) *
    (conj (endpointPhase τ x z.1 * f z.1) * (endpointPhase τ x z.2 * g z.2))
  have hk : Integrable (Function.uncurry k) (ν.prod (μ.prod μ)) :=
    ae_damped_endpointPhase_prod_integrable τ a b ε hε f g
  calc
    _ = ∫ x, ∫ z, k x z ∂μ.prod μ ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [k, endpointPair, bandWave, ← integral_conj, integral_const_mul]
        rw [← integral_prod_mul (μ := μ) (ν := μ)]
    _ = ∫ z, ∫ x, k x z ∂ν ∂μ.prod μ := integral_integral_swap hk
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      let ρ : ℝ := 2 * Real.pi * (z.2 - z.1)
      let c : ℂ := (ε : ℂ) + (ρ : ℂ) * Complex.I
      let p : ℂ := conj (f z.1) * g z.2 *
        Complex.exp ((τ * (z.1 ^ 2 - z.2 ^ 2) : ℝ) * Complex.I)
      have hc : 0 < c.re := by simpa [c, Complex.mul_re] using hε
      have hpoint (x : ℝ) : k x z = p * Complex.exp (c * (x : ℂ)) := by
        unfold k p c ρ
        rw [map_mul]
        have ha := endpointPhase_pair τ x z.1 z.2
        rw [show (Real.exp (ε * x) : ℂ) = Complex.exp ((ε : ℂ) * (x : ℂ)) by
          rw [Complex.ofReal_exp, ← Complex.ofReal_mul]]
        rw [show ((ε : ℂ) + (2 * Real.pi * (z.2 - z.1) : ℝ) * Complex.I) * (x : ℂ) =
          (ε : ℂ) * (x : ℂ) + (2 * Real.pi * (z.2 - z.1) * x : ℝ) * Complex.I by
          push_cast; ring, Complex.exp_add]
        calc
          _ = (conj (f z.1) * g z.2) *
              (conj (endpointPhase τ x z.1) * endpointPhase τ x z.2) *
              Complex.exp ((ε : ℂ) * (x : ℂ)) := by ring
          _ = _ := by rw [ha]; ring
      simp_rw [hpoint, integral_const_mul]
      change p * (∫ x in Iio (0 : ℝ), Complex.exp (c * (x : ℂ))) = _
      rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Iic hc]
      simp [p, c, ρ, div_eq_mul_inv, mul_assoc]

end C112

end

end
