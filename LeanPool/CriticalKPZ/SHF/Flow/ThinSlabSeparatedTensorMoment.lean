/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Flow.FiniteScaleBlocks
public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabTensorTests
public import LeanPool.CriticalKPZ.RandomMeasure.PlanePairInterface
import LeanPool.CriticalKPZ.SHF.Flow.PiMomentConvergence
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Probability.Independence.Integration

/-! Tensor moments of two polymer blocks converge to continuum kernel moments. -/

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory
open Critical2DKPZ.SHF.Limit
open Critical2DKPZ.DeltaBose
open scoped CompactlySupported Topology

namespace Critical2DKPZ.SHF.Flow

/-- The two-replica tensor pairing as a continuous functional of a Radon measure. -/
def slabPairingTensorFunctional (φ : Fin 2 → C_c(Plane × Plane, ℝ))
    (μ : RandomMeasure.PlanePairRadonMeasure) : ℝ :=
  RandomMeasure.vaguePairing μ (φ 0) * RandomMeasure.vaguePairing μ (φ 1)

/-- The Radon measures of ordered, nonoverlapping slabs depend on independent disorder blocks. -/
theorem indepFun_polymerRadonMeasure_of_le (ϑ : ℝ) (N : ℕ) {s t r u : ℝ}
    (hst : s < t) (htr : t ≤ r) (hru : r < u) :
    polymerRadonMeasure ϑ N s t ⟂ᵢ[disorderLaw] polymerRadonMeasure ϑ N r u := by
  let clock (x : ℝ) := evenCeil ((N : ℝ) * x)
  have hclock : Monotone clock := fun _ _ h =>
    evenCeil_mono (mul_le_mul_of_nonneg_left h (by positivity))
  have hmeas (x y : ℝ) (hxy : x ≤ y) :
      Measurable[Gaussian.disorderBlock (clock x) (clock y)] (polymerRadonMeasure ϑ N x y) := by
    have hsum := Nat.add_sub_of_le (hclock hxy)
    rw [← hsum]
    exact measurable_polymerRadonMeasure_disorderBlock ϑ N x y (clock x)
      (clock y - clock x) rfl rfl
  rw [IndepFun_iff]
  intro A B hA hB
  exact (Indep_iff _ _ _).1 (Gaussian.indep_disorderBlock_of_le
    (m := clock s) (b := clock u) (hclock htr)) A B
    ((hmeas s t hst.le).comap_le A hA) ((hmeas r u hru.le).comap_le B hB)

private theorem continuous_slabPairingTensorFunctional
    (φ : Fin 2 → C_c(Plane × Plane, ℝ)) : Continuous (slabPairingTensorFunctional φ) :=
  (RandomMeasure.continuous_vaguePairing (φ 0)).mul
    (RandomMeasure.continuous_vaguePairing (φ 1))

private theorem tendsto_slabPairingTensorMoment (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (φ : Fin 2 → C_c(Plane × Plane, ℝ)) :
    Tendsto
      (fun N => ∫ ω, slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) ∂disorderLaw)
      atTop (nhds (∫ x : Configuration 2, ∫ y : Configuration 2,
        (∏ i, φ i (x i, y i)) *
          (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal)) := by
  let F : C_c((Fin 2 → Plane × Plane), ℝ) := slabCompactPiTensorTest φ
  have hsource (N : ℕ) (ω : Disorder) :
      slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) =
        ∫ q, F q ∂(Measure.pi fun _ : Fin 2 => polymerMeasure ϑ N s t ω) := by
    have hSigma : SigmaFinite (polymerMeasure ϑ N s t ω) :=
      @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _
        (polymerMeasure ϑ N s t ω) inferInstance inferInstance
        (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
    change _ = ∫ q, slabCompactPiTensorTest φ q ∂(Measure.pi fun _ : Fin 2 =>
      polymerMeasure ϑ N s t ω)
    rw [integral_slabCompactPiTensorTest (polymerMeasure ϑ N s t ω) hSigma φ]
    simp [slabPairingTensorFunctional, RandomMeasure.vaguePairing, polymerRadonMeasure]
  simp only [hsource]
  simpa only [F, slabCompactPiTensorTest_apply] using
    polymerMeasure_pi_moment_tendsto_of ϑ hPolymerMomentInput hFlatSixthMomentInput 2
      (by norm_num) (by norm_num) hs hst F F.continuous F.hasCompactSupport

/-- Tensor moments factor into the limits for the two independent polymer slabs. -/
theorem tendsto_independentSlabTensorMoment (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t r u : ℝ} (hs : 0 ≤ s) (hst : s < t) (hr : 0 ≤ r) (hru : r < u)
    (hIndep : ∀ N, polymerRadonMeasure ϑ N s t ⟂ᵢ[disorderLaw] polymerRadonMeasure ϑ N r u)
    (φ ψ : Fin 2 → C_c(Plane × Plane, ℝ)) :
    Tendsto
      (fun N => ∫ ω,
        slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N r u ω)
          ∂disorderLaw)
      atTop
      (nhds
        ((∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, φ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal) *
          (∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, ψ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (u - r) x y).toReal))) := by
  have hmeas (χ : Fin 2 → C_c(Plane × Plane, ℝ)) :=
    (continuous_slabPairingTensorFunctional χ).measurable
  have hfact (N : ℕ) :
      ∫ ω, slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) *
        slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N r u ω) ∂disorderLaw =
      (∫ ω, slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) ∂disorderLaw) *
        (∫ ω, slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N r u ω) ∂disorderLaw) :=
    ((hIndep N).comp (hmeas φ) (hmeas ψ)).integral_fun_mul_eq_mul_integral
      ((hmeas φ).comp (measurable_polymerRadonMeasure ϑ N s t)).aestronglyMeasurable
      ((hmeas ψ).comp (measurable_polymerRadonMeasure ϑ N r u)).aestronglyMeasurable
  simp only [hfact]
  exact (tendsto_slabPairingTensorMoment ϑ hPolymerMomentInput hFlatSixthMomentInput hs hst φ).mul
    (tendsto_slabPairingTensorMoment ϑ hPolymerMomentInput hFlatSixthMomentInput hr hru ψ)

/-- Annealed tensor moments on two disjoint polymer slabs factor and converge to the product
of their two-replica moment-kernel integrals. The eventual integrability and mass domination
are supplied by `eventually_slabSeparatedTensorMass_sq_bound`. -/
theorem tendsto_slabSeparatedTensorMoment (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t r u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htr : t < r) (hru : r < u)
    (φ ψ : Fin 2 → C_c(Plane × Plane, ℝ)) :
    Tendsto
      (fun N => ∫ ω,
        slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N r u ω)
          ∂disorderLaw)
      atTop
      (nhds
        ((∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, φ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal) *
          (∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, ψ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (u - r) x y).toReal))) := by
  exact tendsto_independentSlabTensorMoment ϑ hPolymerMomentInput hFlatSixthMomentInput hs hst
    (hs.trans (hst.le.trans htr.le)) hru
    (fun N => indepFun_polymerRadonMeasure_of_le ϑ N hst htr.le hru) φ ψ

end Critical2DKPZ.SHF.Flow

end
