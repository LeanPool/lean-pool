/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.RandomMeasure.GeneralDetermination
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! On a separable metrizable space, tight laws converge weakly when their finite-dimensional laws
under continuous real-valued maps converge and those maps generate the Borel sigma algebra. -/

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace Critical2DKPZ.Analysis.Sobolev

private theorem measure_eq_of_finite_readout_laws
    {E ι : Type*} [MeasurableSpace E]
    (F : E → ι → ℝ)
    (hmeas : Measurable F)
    (hreadout : (inferInstance : MeasurableSpace E) =
      MeasurableSpace.comap F
        (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)))
    (μ ν : Measure E) [IsFiniteMeasure μ]
    (h : ∀ s : Finset ι,
      Measure.map (fun x : E => fun i : s => F x i.1) μ =
        Measure.map (fun x : E => fun i : s => F x i.1) ν) :
    μ = ν := by
  have hmap : μ.map F = ν.map F :=
    RandomMeasure.measure_eq_of_finiteCoordinateLaws (μ.map F) (ν.map F) fun s => by
      have hprojection : Measurable (fun f : ι → ℝ => fun i : s => f i.1) := by fun_prop
      rw [Measure.map_map hprojection hmeas, Measure.map_map hprojection hmeas]
      exact h s
  ext A hA
  have hA' : @MeasurableSet E (MeasurableSpace.comap F inferInstance) A := hreadout ▸ hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  rw [← Measure.map_apply hmeas hB, ← Measure.map_apply hmeas hB, hmap]

/-- Tight laws on a separable metrizable space converge weakly if their finite-dimensional marginals
under continuous real-valued maps converge and those maps generate the Borel sigma algebra. -/
theorem tendsto_probabilityMeasure_of_tight_finiteReadoutLaws
    {E ι : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [T2Space E] [PseudoMetrizableSpace E] [SeparableSpace E]
    [BorelSpace E] [OpensMeasurableSpace E]
    (F : E → ι → ℝ) (hF : Continuous F) (hmeas : Measurable F)
    (hreadout : (inferInstance : MeasurableSpace E) =
      MeasurableSpace.comap F
        (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)))
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hP : IsTightMeasureSet (Set.range fun n : ℕ => (P n : Measure E)))
    (hread : ∀ s : Finset ι,
      Tendsto (fun n => (P n).map (fun x : E => fun i : s => F x i.1)) atTop
        (𝓝 (Q.map (fun x : E => fun i : s => F x i.1)))) :
    Tendsto P atTop (𝓝 Q) := by
  classical
  have hTight : IsTightMeasureSet
      ((fun μ : ProbabilityMeasure E => (μ : Measure E)) '' Set.range P) := by
    have hrange :
        ((fun μ : ProbabilityMeasure E => (μ : Measure E)) '' Set.range P) =
          Set.range fun n : ℕ => (P n : Measure E) := by
      ext μ
      simp
    rw [hrange]
    exact hP
  have hcompact := _root_.isCompact_closure_of_isTightMeasureSet hTight
  have hmem : ∀ᶠ n : ℕ in atTop, P n ∈ closure (Set.range P) := by
    filter_upwards [] with n
    exact subset_closure ⟨n, rfl⟩
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (l := atTop) (f := P) (y := Q) hmem
  intro R hR hcluster
  obtain ⟨φ, hφ, hlim⟩ := hcluster.tendsto_subseq
  have hfinite : ∀ s : Finset ι,
      Measure.map (fun x : E => fun i : s => F x i.1) (R : Measure E) =
        Measure.map (fun x : E => fun i : s => F x i.1) (Q : Measure E) := by
    intro s
    let G : E → s → ℝ := fun x i => F x i.1
    have hproj : Continuous (fun f : ι → ℝ => fun i : s => f i.1) := by
      apply continuous_pi_iff.mpr
      intro i
      exact continuous_apply i.1
    have hG : Continuous G := hproj.comp hF
    have hclusterMap : Tendsto (fun n => (P (φ n)).map G) atTop
        (𝓝 (R.map G)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun n => P (φ n)) R hlim hG
    have hgivenMap : Tendsto (fun n => (P (φ n)).map G) atTop
        (𝓝 (Q.map G)) := (hread s).comp hφ.tendsto_atTop
    have hprob : R.map G = Q.map G := tendsto_nhds_unique hclusterMap hgivenMap
    exact congrArg Subtype.val hprob
  exact Subtype.ext (measure_eq_of_finite_readout_laws F hmeas hreadout
    (R : Measure E) (Q : Measure E) hfinite)

end Critical2DKPZ.Analysis.Sobolev

end
