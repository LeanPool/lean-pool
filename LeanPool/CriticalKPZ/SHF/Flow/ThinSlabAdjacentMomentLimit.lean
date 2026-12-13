/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSeparatedCompactMomentLimit
public import LeanPool.CriticalKPZ.SHF.Flow.SubseqDenseMoments
public import LeanPool.CriticalPolymerMoments.SHF.Flow.SlabProductsCore
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Compact moment convergence on touching polymer blocks follows from independence of consecutive
slabs. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set ProbabilityTheory BoundedContinuousFunction
open Critical2DKPZ.SHF.Limit Critical2DKPZ.SHF.Tsai Critical2DKPZ.DeltaBose
open scoped CompactlySupported Topology BoundedContinuousFunction

namespace Critical2DKPZ.SHF.Flow

/-- The product of squared compact tensor masses on two touching polymer slabs is eventually
integrable and uniformly bounded. The sixth-moment input supplies the required second moments,
and disorder-block independence factors their product. -/
theorem eventually_slabAdjacentTensorMass_sq_bound (ϑ : ℝ)
    (hFlatSixthMomentInput : FlatSixthMomentBound ϑ) {s t u : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (g g' : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, 0 ≤ g' x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω =>
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω) ^ 2) disorderLaw ∧
      ∫ ω,
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω) ^ 2
        ∂disorderLaw ≤ C := by
  exact eventually_independentSlabTensorMass_sq_bound ϑ hFlatSixthMomentInput hs hst
    (hs.trans hst.le) htu
    (fun N => indepFun_polymerRadonMeasure_of_le ϑ N hst le_rfl htu) g g' hg hg'

/-- Annealed tensor moments on two touching polymer slabs factor and converge to the product
of their two-replica moment-kernel integrals.
Eventual integrability of the compact tensor products follows by domination using
`eventually_slabAdjacentTensorMass_sq_bound`. -/
theorem tendsto_slabAdjacentTensorMoment (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (φ ψ : Fin 2 → C_c(Plane × Plane, ℝ)) :
    Tendsto
      (fun N => ∫ ω,
        slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw)
      atTop
      (nhds
        ((∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, φ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal) *
          (∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, ψ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (u - t) x y).toReal))) := by
  exact tendsto_independentSlabTensorMoment ϑ hPolymerMomentInput hFlatSixthMomentInput hs hst
    (hs.trans hst.le) htu (fun N => indepFun_polymerRadonMeasure_of_le ϑ N hst le_rfl htu) φ ψ

/-- Touching four-replica tensor moments converge to the two-block kernel integral, with eventual
integrability supplied by `eventually_slabAdjacentTensorMass_sq_bound`. -/
theorem tendsto_slabAdjacentTensorIntegral (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (φ : Fin 4 → C_c(Plane × Plane, ℝ)) :
    Tendsto
      (fun N => ∫ ω, ∫ q, slabCompactPiTensorTest φ q ∂
        (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
          (polymerMeasure ϑ N t u ω)) ∂disorderLaw)
      atTop
      (𝓝 (slabSeparatedMomentIntegral (ϑ - Real.eulerMascheroniConstant) (t - s) (u - t)
        (slabCompactPiTensorTest φ))) := by
  let φ₁ : Fin 2 → C_c(Plane × Plane, ℝ) := fun i => φ (i.castAdd 2)
  let φ₂ : Fin 2 → C_c(Plane × Plane, ℝ) := fun i => φ (i.natAdd 2)
  have hsource (N : ℕ) :
      (∫ ω, ∫ q, slabCompactPiTensorTest φ q ∂
        (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
          (polymerMeasure ϑ N t u ω)) ∂disorderLaw) =
      ∫ ω,
        slabPairingTensorFunctional φ₁ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional φ₂ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw := by
    apply integral_congr_ae
    filter_upwards [] with ω
    have hμ : SigmaFinite (polymerMeasure ϑ N s t ω) :=
      @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _
        (polymerMeasure ϑ N s t ω) inferInstance inferInstance
        (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
    have hν : SigmaFinite (polymerMeasure ϑ N t u ω) :=
      @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _
        (polymerMeasure ϑ N t u ω) inferInstance inferInstance
        (isLocallyFiniteMeasure_polymerMeasure ϑ N t u ω)
    have hprod := integral_slabCompactPiTensorTest_twoBlock hμ hν φ
    have hpair₁ : slabPairingTensorFunctional φ₁
        (polymerRadonMeasure ϑ N s t ω) =
        ∏ i : Fin 2, ∫ p, φ₁ i p ∂polymerMeasure ϑ N s t ω := by
      simp [slabPairingTensorFunctional, RandomMeasure.vaguePairing, polymerRadonMeasure]
    have hpair₂ : slabPairingTensorFunctional φ₂
        (polymerRadonMeasure ϑ N t u ω) =
        ∏ i : Fin 2, ∫ p, φ₂ i p ∂polymerMeasure ϑ N t u ω := by
      simp [slabPairingTensorFunctional, RandomMeasure.vaguePairing, polymerRadonMeasure]
    rw [hpair₁, hpair₂]
    simpa only [φ₁, φ₂] using hprod
  have htensor := tendsto_slabAdjacentTensorMoment ϑ hPolymerMomentInput hFlatSixthMomentInput hs
    hst htu φ₁ φ₂
  have htarget := integral_slabSeparatedMomentPiMeasure_tensor
    (ϑ - Real.eulerMascheroniConstant) (τ₁ := t - s) (τ₂ := u - t)
    (by linarith) (by linarith) φ
  rw [show (fun N => ∫ ω, ∫ q, slabCompactPiTensorTest φ q ∂
      (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
        (polymerMeasure ϑ N t u ω)) ∂disorderLaw) =
      (fun N => ∫ ω,
        slabPairingTensorFunctional φ₁ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional φ₂ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw) from funext hsource]
  rw [htarget]
  exact htensor


private instance instThinSlabConfigurationBorel : BorelSpace (Configuration 2) := by
  infer_instance

private instance instThinSlabConfigurationPairBorel : BorelSpace (Configuration 2 × Configuration 2)
  := by
  infer_instance

private instance instThinSlabSeparatedArrayBorel :
    BorelSpace (Fin 2 → Configuration 2 × Configuration 2) := by
  infer_instance

/-- Touching-block moment convergence extends to compact continuous four-replica tests, with an
integrable majorant supplied by `eventually_slabAdjacentTensorMass_sq_bound`. -/
theorem tendsto_slabAdjacentCompactIntegral (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (F : C_c((Fin 4 → Plane × Plane), ℝ)) :
    Tendsto
      (fun N => ∫ ω, ∫ q, F q ∂
        (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
          (polymerMeasure ϑ N t u ω)) ∂disorderLaw)
      atTop
      (𝓝 (slabSeparatedMomentIntegral (ϑ - Real.eulerMascheroniConstant) (t - s) (u - t) F)) := by
  let π : ℕ → Disorder → Measure (Fin 4 → Plane × Plane) := fun N ω =>
    slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω) (polymerMeasure ϑ N t u ω)
  refine tendsto_slabCompactIntegral_of_tensor π
    (fun N => measurable_slab_two_block_polymer ϑ N s t t u)
    (fun N ω => slab_two_block_locallyFinite _ _
      (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
      (isLocallyFiniteMeasure_polymerMeasure ϑ N t u ω))
    (ϑ - Real.eulerMascheroniConstant) (t - s) (u - t)
    (sub_pos.mpr hst) (sub_pos.mpr htu) ?_ ?_ F
  · intro g g' hg hg'
    obtain ⟨C, hC, hM⟩ := eventually_slabAdjacentTensorMass_sq_bound
      ϑ hFlatSixthMomentInput hs hst htu g g' hg hg'
    refine ⟨C, hC, ?_⟩
    have heq (N : ℕ) (ω : Disorder) := integral_slab_tensor_majorant_eq
      _ _ (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
      (isLocallyFiniteMeasure_polymerMeasure ϑ N t u ω) g g'
    simpa only [π, heq] using hM
  · exact tendsto_slabAdjacentTensorIntegral ϑ hPolymerMomentInput hFlatSixthMomentInput
      hs hst htu

end Critical2DKPZ.SHF.Flow

end
