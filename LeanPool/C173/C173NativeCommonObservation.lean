/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeHarmonicPathKernel
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # The common physical scalar harmonic path law across graphs -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173

open Pathwise RootDensity

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω}

/-- The actual unweighted observation at any finite list of dates is
centered Gaussian with the literal bright covariance `N T/α` times the
exponential of minus `α` times the absolute time lag. -/
theorem native_harmonic_observation_finite_law {J : Type*} [Fintype J] [DecidableEq J]
  [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) (d : J → Horizon (H : ℝ)) :
    HasLaw (fun w ↦ WithLp.toLp 2 (fun j ↦ Call34.observe (path.stateSegment H w) (d j)))
      (multivariateGaussian 0 (Matrix.of fun i j ↦
        (T / α) * (Fintype.card ι : ℝ) * Real.exp (-α * |(d j : ℝ) - (d i : ℝ)|))) P := by
  let K := harmonicGraphMatrix G α κ
  have hOne : K *ᵥ (1 : ι → ℝ) = α • 1 := by
    ext i
    simpa [K, mulVec, dotProduct] using harmonicGraphMatrix_row G α κ i
  have h := native_harmonic_mode_law K (harmonicGraphMatrix_posDef G hα hκ) hT path hind hH
    (fun _ : J ↦ (1 : ι → ℝ)) (fun _ ↦ α) (fun j ↦ (d j : ℝ)) (fun _ ↦ hOne)
    (fun _ ↦ hα) (fun j ↦ (d j).property)
  have hc : harmonicModeCovariance T (fun _ : J ↦ (1 : ι → ℝ)) (fun _ ↦ α) (fun j ↦ (d j : ℝ)) =
      (Matrix.of fun i j ↦ (T/α) * (Fintype.card ι : ℝ) * Real.exp (-α * |(d j : ℝ) - (d i :
        ℝ)|)) := by
    ext i j
    simp only [harmonicModeCovariance, Matrix.of_apply, dotProduct, Pi.one_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hc] at h
  refine h.congr ?_
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  filter_upwards [path.stateSegment_ae_extend hHp] with w hw
  congr 1
  funext j
  have hj := hw (d j).val (d j).property
  simp only [extendPath, projIcc_of_mem hHp.le (d j).property] at hj
  change (∑ i, path.stateSegment H w (d j) i) = Call27.linearMode 1 (path.state (d j).val w)
  rw [hj]
  simp only [Call27.linearMode, Pi.one_apply, one_mul]

/-- Two harmonic graph references with the same site count, trap and
temperature induce the same entire unweighted scalar path law. The path
laws and time coordinates are those of the original native realizations. -/
theorem native_harmonic_observation_law_eq {Ω' ι' : Type*} [MeasurableSpace Ω']
    [Fintype ι'] [DecidableEq ι'] {P' : Measure Ω'} [IsProbabilityMeasure P]
      [IsProbabilityMeasure P']
    (G : SimpleGraph ι) (G' : SimpleGraph ι') [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hN : Fintype.card ι = Fintype.card ι') {α κ κ' T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (path' : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ') 0 0 T)
    (hind : path.InitialNoiseIndependent) (hind' : path'.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    (P.map (path.stateSegment H)).map Call34.observe =
      (P'.map (path'.stateSegment H)).map Call34.observe := by
  classical
  let Y := fun w ↦ Call34.observe (path.stateSegment H w)
  let Y' := fun w ↦ Call34.observe (path'.stateSegment H w)
  let name (y : Call34.BrightPath H) : Horizon (H : ℝ) → ℝ := Call34.brightCode y
  have hNm : Measurable name := Measurable.of_eval fun s ↦ ContinuousMap.measurable_eval s
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hObs : Continuous (Call34.observe (ι := ι) (H := (H : ℝ))) :=
    ContinuousMap.continuous_postcomp _
  have hObs' : Continuous (Call34.observe (ι := ι') (H := (H : ℝ))) :=
    ContinuousMap.continuous_postcomp _
  have hY : AEMeasurable Y P := hObs.measurable.comp_aemeasurable
    (path.stateSegment_aemeasurable hHp)
  have hY' : AEMeasurable Y' P' := hObs'.measurable.comp_aemeasurable
    (path'.stateSegment_aemeasurable hHp)
  have hCode : (P.map Y).map name = (P'.map Y').map name := by
    rw [AEMeasurable.map_map_of_aemeasurable hNm.aemeasurable hY,
      AEMeasurable.map_map_of_aemeasurable hNm.aemeasurable hY']
    have hLaw := isProjectiveLimit_map (X := fun s w ↦ Y w s) (hNm.comp_aemeasurable hY)
    have hLaw' := isProjectiveLimit_map (X := fun s w ↦ Y' w s) (hNm.comp_aemeasurable hY')
    have hFinite (I : Finset (Horizon (H : ℝ))) :
        P.map (fun w ↦ I.restrict (fun s ↦ Y w s)) = P'.map (fun w ↦ I.restrict (fun s ↦ Y'
          w s)) := by
      have hF := native_harmonic_observation_finite_law G hα hκ hT path hind hH (fun j : I ↦ j.val)
      have hF' := native_harmonic_observation_finite_law G' hα hκ' hT path' hind' hH (fun j
        : I ↦ j.val)
      rw [hN] at hF
      have h1 := (hasLaw_map (WithLp.measurable_ofLp 2 (I → ℝ)).aemeasurable).comp hF
      have h2 := (hasLaw_map (WithLp.measurable_ofLp 2 (I → ℝ)).aemeasurable).comp hF'
      exact h1.map_eq.trans h2.map_eq.symm
    simp_rw [hFinite] at hLaw
    exact hLaw.unique hLaw'
  rw [AEMeasurable.map_map_of_aemeasurable hObs.measurable.aemeasurable
    (path.stateSegment_aemeasurable hHp),
    AEMeasurable.map_map_of_aemeasurable hObs'.measurable.aemeasurable
      (path'.stateSegment_aemeasurable hHp)]
  change P.map Y = P'.map Y'
  ext s hs
  have hs' : MeasurableSet[(inferInstance : MeasurableSpace (Horizon (H : ℝ) → ℝ)).comap
    name] s := by
    rw [show (inferInstance : MeasurableSpace (Horizon (H : ℝ) → ℝ)).comap name = _ from
      Call34.brightCode_comap]
    exact hs
  obtain ⟨r, hr, rfl⟩ := hs'
  rw [← Measure.map_apply hNm hr, hCode, Measure.map_apply hNm hr]

end
end C173
