/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn

/-!
Weakly convergent law subsequences on compact second-countable Hausdorff spaces, and a
Portmanteau bound for moving events whose sequential cluster points lie in a fixed closed set.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FPPLattice

/-- Every sequence of probability laws on a compact second-countable Hausdorff space has a
weakly convergent subsequence. -/
theorem int_exists_law_subsequence {E : Type*} [TopologicalSpace E] [T2Space E]
    [CompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ν : ℕ → ProbabilityMeasure E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ νlim : ProbabilityMeasure E,
      Tendsto (ν ∘ φ) atTop (𝓝 νlim) := by
  obtain ⟨νlim, φ, hφ, h⟩ := CompactSpace.tendsto_subseq ν
  exact ⟨φ, hφ, νlim, h⟩

private theorem int_eventually_subset_of_cluster {E : Type*} [TopologicalSpace E]
    [CompactSpace E] [FirstCountableTopology E] (A : ℕ → Set E) {C U : Set E}
    (hU : IsOpen U) (hCU : C ⊆ U)
    (hcluster : ∀ (φ : ℕ → ℕ) (x : ℕ → E) (y : E), StrictMono φ →
      (∀ j, x j ∈ A (φ j)) → Tendsto x atTop (𝓝 y) → y ∈ C) :
    ∀ᶠ n in atTop, A n ⊆ U := by
  classical
  by_contra h
  obtain ⟨φ, hφ, hmiss⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  choose x hxA hxU using fun j => not_subset.mp (hmiss j)
  obtain ⟨y, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq x
  have hyC := hcluster (φ ∘ ψ) (x ∘ ψ) y (hφ.comp hψ) (fun j => hxA (ψ j)) hlim
  have hyUc : y ∈ Uᶜ :=
    hU.isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun j => hxU (ψ j))
  exact hyUc (hCU hyC)

/-- The upper limit of probabilities of moving events is bounded by the limiting probability
of any closed set containing all their sequential cluster points. -/
theorem int_limsup_measure_le_of_cluster {E : Type*} [TopologicalSpace E] [T2Space E]
    [CompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ν : ℕ → ProbabilityMeasure E) (νlim : ProbabilityMeasure E)
    (hν : Tendsto ν atTop (𝓝 νlim)) (A : ℕ → Set E) {C : Set E} (hC : IsClosed C)
    (hcluster : ∀ (φ : ℕ → ℕ) (x : ℕ → E) (y : E), StrictMono φ →
      (∀ j, x j ∈ A (φ j)) → Tendsto x atTop (𝓝 y) → y ∈ C) :
    Filter.limsup (fun n => (ν n : Measure E) (A n)) atTop ≤ (νlim : Measure E) C := by
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  obtain ⟨r, _, hrpos, hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hmeasure : Tendsto (fun j => (νlim : Measure E) (Metric.cthickening (r j) C))
      atTop (𝓝 ((νlim : Measure E) C)) :=
    (tendsto_measure_cthickening_of_isClosed
      ⟨1, zero_lt_one, measure_ne_top (νlim : Measure E) _⟩ hC).comp hr
  apply ge_of_tendsto' hmeasure
  intro j
  have hsub := int_eventually_subset_of_cluster A Metric.isOpen_thickening
    (Metric.self_subset_thickening (hrpos j) C) hcluster
  have hmono : ∀ᶠ n in atTop, (ν n : Measure E) (A n) ≤
      (ν n : Measure E) (Metric.cthickening (r j) C) :=
    hsub.mono fun _ hn => measure_mono (hn.trans (Metric.thickening_subset_cthickening _ _))
  exact (limsup_le_limsup hmono).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν Metric.isClosed_cthickening)

end FPPLattice
