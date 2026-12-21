/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Basic

/-! # Ordered rows upper count -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.DL

/-- A weakly antitone ordered row is below a threshold exactly when at most
its zero-based rank many rows lie strictly above that threshold. This is a
Lean auxiliary derivation for the finite-dimensional step of DOV T:airy-line. -/
theorem ordered_row_upper_count_iff {n : ℕ} (v : Fin n → ℝ)
    (hv : ∀ i j, i ≤ j → v j ≤ v i) (j : Fin n) (u : ℝ) :
    v j ≤ u ↔ (Finset.univ.filter fun i : Fin n => u < v i).card ≤ j.val := by
  constructor
  · intro hj
    -- Every strict exceedance must occur before rank j by weak antitonicity.
    have hsub : (Finset.univ.filter fun i : Fin n => u < v i) ⊆ Finset.Iio j := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      apply Finset.mem_Iio.mpr
      by_contra h
      have hji : v i ≤ v j := hv j i (le_of_not_gt h)
      exact (not_le_of_gt hi') (hji.trans hj)
    exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
  · intro hc
    by_contra hj
    -- A strict exceedance at j puts every index through j into the count.
    have hsub : Finset.Iic j ⊆ (Finset.univ.filter fun i : Fin n => u < v i) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ i, ?_⟩
      have hij : v j ≤ v i := hv i j (Finset.mem_Iic.mp hi)
      exact lt_of_lt_of_le (lt_of_not_ge hj) hij
    have hcard : j.val + 1 ≤ (Finset.univ.filter fun i : Fin n => u < v i).card := by
      rw [← Fin.card_Iic j]
      exact Finset.card_le_card hsub
    omega

/-- Finite simultaneous ordered-row tests preserve the one-coordinate
equivalence, including repeated zero-based ranks, thresholds, or clocks. This
is a Lean auxiliary derivation for the finite-dimensional step of DOV
T:airy-line. -/
theorem ordered_row_upper_count_tests_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ) (hv : ∀ a, ∀ i j, i ≤ j → v a j ≤ v a i)
    (rank : ι → Fin n) (u : ι → ℝ) :
    (∀ a, v a (rank a) ≤ u a) ↔
      (∀ a, (Finset.univ.filter fun i : Fin n => u a < v a i).card ≤ (rank a).val) := by
  constructor
  · intro h a
    -- Apply the coordinate equivalence at each observation label.
    exact (ordered_row_upper_count_iff (v a) (hv a) (rank a) (u a)).mp (h a)
  · intro h a
    -- Reverse each coordinate equivalence while retaining repeated labels.
    exact (ordered_row_upper_count_iff (v a) (hv a) (rank a) (u a)).mpr (h a)

/-- Finite orthant probabilities converge when every joint count atom
converges; the orthant is the finite product of the coordinate intervals.
This is a Lean auxiliary derivation for the bounded-count probability limit
in the finite-dimensional step of DOV T:airy-line. -/
theorem tendsto_finite_count_orthant {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (l : Filter κ) (p : κ → (ι → ℕ) → ℝ) (q : (ι → ℕ) → ℝ)
    (b : ι → ℕ) (hatom : ∀ x, Tendsto (fun k => p k x) l (𝓝 (q x))) :
    Tendsto (fun k => ∑ x ∈ Finset.pi Finset.univ (fun i => Finset.Iic (b i)),
        p k (fun i => x i (Finset.mem_univ i)))
      l (𝓝 (∑ x ∈ Finset.pi Finset.univ (fun i => Finset.Iic (b i)),
        q (fun i => x i (Finset.mem_univ i)))) := by
  -- Sum atom convergence over the finite coordinatewise orthant.
  apply tendsto_finsetSum (Finset.pi Finset.univ (fun i => Finset.Iic (b i)))
  intro x _
  exact hatom (fun i => x i (Finset.mem_univ i))


/-- The finite atom sum computes the probability of the bounded count event.
This is a Lean auxiliary derivation for the event-level bounded-count
probability limit in the finite-dimensional step of DOV T:airy-line. -/
theorem tendsto_measureReal_count_orthant {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (l : Filter κ) (μ : κ → Measure Ω)
    [∀ k, IsFiniteMeasure (μ k)] (X : κ → Ω → ι → ℕ) (hX : ∀ k, Measurable (X k))
    (q : (ι → ℕ) → ℝ) (b : ι → ℕ)
    (hatom : ∀ z, Tendsto (fun k => (μ k).real {ω | X k ω = z}) l (𝓝 (q z))) :
    Tendsto (fun k => (μ k).real {ω | ∀ i, X k ω i ≤ b i}) l
      (𝓝 (∑ z ∈ Finset.pi Finset.univ (fun i => Finset.Iic (b i)),
        q (fun i => z i (Finset.mem_univ i)))) := by
  classical
  let s : Finset (∀ i ∈ (Finset.univ : Finset ι), ℕ) :=
    Finset.pi Finset.univ (fun i => Finset.Iic (b i))
  let e : (∀ i ∈ (Finset.univ : Finset ι), ℕ) ↪ (ι → ℕ) :=
    ⟨fun z i => z i (Finset.mem_univ i), by
      intro z w h
      funext i hi
      exact congrFun h i⟩
  -- The finite product consists exactly of tuples satisfying the coordinate bounds.
  have hmem (k : κ) : (X k) ⁻¹' (↑(s.map e) : Set (ι → ℕ)) =
      {ω | ∀ i, X k ω i ≤ b i} := by
    ext ω
    change X k ω ∈ s.map e ↔ ∀ i, X k ω i ≤ b i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z, hz, he⟩ i
      have hi := Finset.mem_pi.mp hz i (Finset.mem_univ i)
      rw [← he]
      exact Finset.mem_Iic.mp hi
    · intro h
      refine ⟨fun i _ => X k ω i, ?_, rfl⟩
      exact Finset.mem_pi.mpr fun i _ => Finset.mem_Iic.mpr (h i)
  have heq (k : κ) : (∑ z ∈ s, (μ k).real {ω | X k ω = e z}) =
      (μ k).real {ω | ∀ i, X k ω i ≤ b i} := by
    -- Expand the bounded event into disjoint measurable singleton fibers.
    rw [← hmem k, ← MeasureTheory.sum_measureReal_preimage_singleton (s.map e)
      (fun z _ => (hX k) (measurableSet_singleton z)), Finset.sum_map]
    rfl
  have h := tendsto_finite_count_orthant l (fun k z => (μ k).real {ω | X k ω = z}) q b hatom
  change Tendsto (fun k => ∑ z ∈ s, (μ k).real {ω | X k ω = e z}) l _ at h
  simpa only [heq] using h

end PathLaws.DL

end
