/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Finite-measure indicator approximation

Shared L² approximation steps for interval density in [BI-2.1] and rectangle density.
The ambient measure is arbitrary; only the approximated set has finite measure.
-/

@[expose] public section

namespace GaussianAnalysis
open MeasureTheory Set
open scoped ENNReal

/-- Equal measurable sets give the same L² indicator, as used in [BI-2.1]. -/
theorem indicatorConstLp_congr_set {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s t : Set α} (hst : s = t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsf : ν s ≠ ∞) (htf : ν t ≠ ∞) (c : ℝ) :
    indicatorConstLp 2 hs hsf c = indicatorConstLp 2 ht htf c := by
  subst hst
  rfl

/-- A closed subspace containing the indicators of an increasing sequence of sets contains the
indicator of their union, when the union has finite measure; the density step in [BI-2.1]. -/
theorem indicatorConstLp_mem_of_monotone {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (V : Submodule ℝ (Lp ℝ 2 ν)) (hV : IsClosed (V : Set (Lp ℝ 2 ν)))
    (t : ℕ → Set α) (ht : ∀ n, MeasurableSet (t n)) (htf : ∀ n, ν (t n) ≠ ∞)
    (hmono : Monotone t) {s : Set α} (hs : MeasurableSet s) (hsf : ν s ≠ ∞)
    (hunion : ⋃ n, t n = s) (hmem : ∀ n, indicatorConstLp 2 (ht n) (htf n) (1 : ℝ) ∈ V) :
    indicatorConstLp 2 hs hsf (1 : ℝ) ∈ V := by
  have hsub : ∀ n, t n ⊆ s := fun n => hunion ▸ Set.subset_iUnion t n
  -- The missing part decreases to the empty set inside a finite-measure set.
  have hlim : Filter.Tendsto (fun n => ν (symmDiff (t n) s)) Filter.atTop (nhds 0) := by
    have heq : ∀ n, symmDiff (t n) s = s \ t n := fun n => symmDiff_of_le (hsub n)
    simp_rw [heq]
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => s \ t n)
      (fun n => (hs.diff (ht n)).nullMeasurableSet)
      (fun m n hmn => Set.sdiff_subset_sdiff_right (hmono hmn))
      ⟨0, ne_top_of_le_ne_top hsf (measure_mono Set.sdiff_subset)⟩
    have hinter : ⋂ n, s \ t n = ∅ := by
      rw [← Set.sdiff_iUnion, hunion, Set.sdiff_self]
    rw [hinter, measure_empty] at h
    exact h
  -- Convergence of the symmetric differences gives L² convergence of the indicators.
  exact hV.mem_of_tendsto (tendsto_indicatorConstLp_set (hs := hs) (hμs := hsf)
    ENNReal.ofNat_ne_top hlim) (Filter.Eventually.of_forall hmem)

end GaussianAnalysis
