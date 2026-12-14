/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Array.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Bridge.White
import LeanPool.FPPFluctuations.Array.White.Alignment
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Instances.DistributionCoding

/-!
# The square array for planar white noise

Regroup the Gaussian coefficients of the half-cube construction and move
the resulting distribution to the axes of the paper. Local agreement is
checked on the test evaluations generating the regional information.
See `paper/growth.tex`, lines 136–138.
-/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Paper.Proofs.Bridge
open Infra.WhiteNoise MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace FPPFluctuations.Array

private noncomputable def whiteGlue (ξ : ℤ × ℤ → WhiteCell) : WhiteNoiseConfig (Pt 1) :=
  whiteAct whiteAlign (noise (whiteRegroup ξ))

private theorem measurable_whiteGlue : Measurable whiteGlue :=
  (measurable_whiteAct _).comp (measurable_noise.comp whiteRegroup.measurable)

private theorem map_whiteGlue (Q : Measure (WhiteNoiseConfig (Pt 1)))
    (hQ : IsWhiteNoise (id : WhiteNoiseConfig (Pt 1) → WhiteNoiseConfig (Pt 1)) Q) :
    (Measure.infinitePi fun _ : ℤ × ℤ => whiteCellLaw).map whiteGlue = Q := by
  have hn : IsWhiteNoise (noise (E := Pt 1)) (noiseMeasure (Pt 1)) :=
    ⟨measurable_noise, hasLaw_noise⟩
  have h := Infra.WhiteNoiseProps.rigidMotion_law_eq
    (V := whiteAct whiteAlign ∘ noise) hn whiteAlign
    (fun ω => isMovedBy_whiteAct whiteAlign (noise ω))
  change (Measure.infinitePi fun _ : ℤ × ℤ => whiteCellLaw).map
    ((whiteAct whiteAlign ∘ noise) ∘ whiteRegroup) = Q
  rw [← Measure.map_map ((measurable_whiteAct _).comp measurable_noise)
    whiteRegroup.measurable, whiteRegroup_map, h]
  simpa only [Measure.map_id] using Infra.WhiteNoiseProps.law_eq hn hQ

private theorem whiteGlue_shift (v : ℤ × ℤ) (ξ : ℤ × ℤ → WhiteCell)
    (hξ : ∀ i, ξ i ∈ whiteGoodCell) :
    whiteGlue (fun i => ξ (i - v)) = whiteAct (latticeShift v) (whiteGlue ξ) := by
  unfold whiteGlue
  rw [noise_of_whiteIndexShift (whiteIndexPair.symm v) (whiteRegroup_mem_goodSet hξ)
    (whiteRegroup_mem_goodSet fun i => hξ (i - v)) (whiteRegroup_shift v ξ)]
  apply ContinuousLinearMap.ext
  intro φ
  change noise (whiteRegroup ξ) (pullbackCLM (whiteGridShift (whiteIndexPair.symm v))
    (pullbackCLM whiteAlign φ)) =
    noise (whiteRegroup ξ) (pullbackCLM whiteAlign (pullbackCLM (latticeShift v) φ))
  congr 1
  ext x
  simp only [pullbackCLM_apply, whiteAlign_gridShift]

private theorem whiteGlue_eval_eq {ξ ξ' : ℤ × ℤ → WhiteCell}
    (hξ : ∀ i, ξ i ∈ whiteGoodCell) (hξ' : ∀ i, ξ' i ∈ whiteGoodCell)
    {U : Set (Pt 1)}
    (hag : ∀ i, (Metric.cthickening (1 / 4) (cell i) ∩ U).Nonempty → ξ i = ξ' i)
    (φ : 𝓓((⊤ : Opens (Pt 1)), ℝ)) (hφ : tsupport ⇑φ ⊆ U) :
    whiteGlue ξ φ = whiteGlue ξ' φ := by
  let ψ := pullbackCLM whiteAlign φ
  change noiseValue (whiteRegroup ξ) ψ = noiseValue (whiteRegroup ξ') ψ
  rw [noiseValue_of_mem (whiteRegroup_mem_goodSet hξ),
    noiseValue_of_mem (whiteRegroup_mem_goodSet hξ')]
  congr 1
  funext j
  by_cases hj : (Metric.cthickening (1 / 4) (cell (whiteCubeEquiv j.1).1) ∩ U).Nonempty
  · rw [whiteRegroup_apply, whiteRegroup_apply, hag _ hj]
  · have hz : localCoeff j.1 j.2.1 ψ = 0 := by
      unfold localCoeff
      rw [← fourierCoeff_zero j.2.1]
      apply fourierCoeff_congr
      intro x
      by_cases hx : cubeBump j.1 x = 0
      · rw [hx, mul_zero, Pi.zero_apply]
      · have hnot : whiteAlign x ∉ U := fun hU =>
          hj ⟨whiteAlign x, whiteAlign_mem_cthickening_of_cubeBump_ne_zero hx, hU⟩
        have hzero : ψ x = 0 := by
          change φ (whiteAlign x) = 0
          exact image_eq_zero_of_notMem_tsupport (fun h => hnot (hφ h))
        rw [hzero, zero_mul, Pi.zero_apply]
    simp [noiseCoeff, hz]

private theorem white_insep_of_eval_eq {w w' : WhiteNoiseConfig (Pt 1)}
    {U : Set (Pt 1)}
    (h : ∀ φ : 𝓓((⊤ : Opens (Pt 1)), ℝ), tsupport ⇑φ ⊆ U → w φ = w' φ)
    {E : Set (WhiteNoiseConfig (Pt 1))} (hE : MeasurableSet[Noise.info Noise.white U] E) :
    w ∈ E ↔ w' ∈ E := by
  let f : Bool → WhiteNoiseConfig (Pt 1) := fun b => if b then w else w'
  have hf : (Noise.info Noise.white U).comap f ≤ ⊥ := by
    change (⨆ (φ : 𝓓((⊤ : Opens (Pt 1)), ℝ)) (_ : tsupport ⇑φ ⊆ U),
      (inferInstance : MeasurableSpace ℝ).comap (fun ν : WhiteNoiseConfig (Pt 1) => ν φ)).comap f ≤
        ⊥
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun φ hφ => ?_
    have heq : (fun ν : WhiteNoiseConfig (Pt 1) => ν φ) ∘ f = fun _ => w φ := by
      funext b
      cases b
      · exact (h φ hφ).symm
      · rfl
    rw [heq]
    have hm : @Measurable Bool ℝ ⊥ _ (fun _ => w φ) := measurable_const
    exact hm.comap_le
  have hs : MeasurableSet[⊥] (f ⁻¹' E) := hf _ ⟨E, hE, rfl⟩
  change true ∈ f ⁻¹' E ↔ false ∈ f ⁻¹' E
  rcases MeasurableSpace.measurableSet_bot_iff.1 hs with he | he <;> simp [he]

local instance : StandardBorelSpace (WhiteNoiseConfig (Pt 1)) :=
  Infra.Instances.standardBorel_whiteNoiseConfig

/-- The canonical white-noise model presented as an i.i.d. array of unit squares. -/
noncomputable def whiteSquareArray
    (Q : Measure (WhiteNoiseConfig (Pt 1))) [IsProbabilityMeasure Q]
    (hQ : IsWhiteNoise (id : WhiteNoiseConfig (Pt 1) → WhiteNoiseConfig (Pt 1)) Q) :
    FPPFluctuations.Array.SquareArray (Paper.Proofs.Bridge.whiteNoiseModel Q hQ) where
  Ξ := WhiteCell
  ν := whiteCellLaw
  glue := whiteGlue
  measurable_glue := measurable_whiteGlue
  map_glue := map_whiteGlue Q hQ
  goodCell := whiteGoodCell
  measurableSet_goodCell := measurableSet_whiteGoodCell
  ae_goodCell := mem_ae_iff.1 ae_mem_whiteGoodCell
  insep _ξ _ξ' hξ hξ' _ _hU hag _ hE :=
    white_insep_of_eval_eq (whiteGlue_eval_eq hξ hξ' hag) hE
  glue_shift := whiteGlue_shift

end FPPFluctuations.Array
