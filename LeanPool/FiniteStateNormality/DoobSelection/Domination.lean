/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Measure
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Domination
-/

@[expose] public section
noncomputable section
namespace DoobSelection
open MeasureTheory Set MeasurableSpace
open scoped BigOperators ENNReal symmDiff
variable {α : Type*}

/-- The algebra of arbitrary finite unions of equal-length prefix cylinders. -/
def prefixAlgebra : Set (Set (ℕ → α)) :=
  {s | ∃ n, ∃ t : Set (Fin n → α), s = prefixVector n ⁻¹' t}

theorem prefixAlgebra_univ : univ ∈ prefixAlgebra (α := α) :=
  ⟨0, univ, by simp⟩

theorem measurableSet_of_mem_prefixAlgebra [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {s : Set (ℕ → α)}
    (hs : s ∈ prefixAlgebra) : MeasurableSet s := by
  obtain ⟨n, t, rfl⟩ := hs
  exact measurable_prefixVector n (Set.to_countable t).measurableSet

theorem prefixAlgebra_enlarge {s : Set (ℕ → α)} {n N : ℕ}
    (t : Set (Fin n → α)) (hs : s = prefixVector n ⁻¹' t) (h : n ≤ N) :
    ∃ T : Set (Fin N → α), s = prefixVector N ⁻¹' T := by
  refine ⟨(fun w i => w (Fin.castLE h i)) ⁻¹' t, ?_⟩
  exact hs

section MeasureDomination

theorem prefixAlgebra_isSetRing : IsSetRing (prefixAlgebra (α := α)) where
  empty_mem := ⟨0, ∅, by simp⟩
  union_mem := by
    rintro s t ⟨n, S, hS⟩ ⟨m, T, hT⟩
    obtain ⟨S', rfl⟩ := prefixAlgebra_enlarge S hS (Nat.le_max_left n m)
    obtain ⟨T', rfl⟩ := prefixAlgebra_enlarge T hT (Nat.le_max_right n m)
    exact ⟨max n m, S' ∪ T', rfl⟩
  sdiff_mem := by
    rintro s t ⟨n, S, hS⟩ ⟨m, T, hT⟩
    obtain ⟨S', rfl⟩ := prefixAlgebra_enlarge S hS (Nat.le_max_left n m)
    obtain ⟨T', rfl⟩ := prefixAlgebra_enlarge T hT (Nat.le_max_right n m)
    exact ⟨max n m, S' \ T', rfl⟩

variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- This finite-coordinate algebra generates the actual product sigma-algebra. -/
theorem generateFrom_prefixAlgebra :
    (inferInstance : MeasurableSpace (ℕ → α)) = generateFrom (prefixAlgebra (α := α)) := by
  classical
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply generateFrom_mono
    rintro s ⟨i, t, _, rfl⟩
    exact ⟨i + 1, {w | w ⟨i, Nat.lt_succ_self i⟩ ∈ t}, rfl⟩
  · exact generateFrom_le (fun s hs => measurableSet_of_mem_prefixAlgebra hs)

/-- Atom bounds add to a bound for every set in the finite-prefix algebra. -/
theorem measure_le_on_prefixAlgebra (ν μ : Measure (ℕ → α))
    (h : ∀ n (w : Fin n → α), ν (atom n w) ≤ μ (atom n w))
    {s : Set (ℕ → α)} (hs : s ∈ prefixAlgebra) : ν s ≤ μ s := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨n, t, rfl⟩ := hs
  let S : Finset (Fin n → α) := Finset.univ.filter (· ∈ t)
  have he : t = (S : Set (Fin n → α)) := by ext w; simp [S]
  rw [he, ← sum_measure_preimage_singleton S (fun w _ => measurableSet_atom n w),
    ← sum_measure_preimage_singleton S (fun w _ => measurableSet_atom n w)]
  exact Finset.sum_le_sum (fun w _ => h n w)

/-- Genuine extension from cylinder bounds to domination on every measurable set.
The proof approximates with the finite-prefix algebra in the combined measure
`μ + ν`, controlling both measures' errors simultaneously. -/
theorem measure_le_of_prefixAtom_le (ν μ : Measure (ℕ → α))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : ∀ n (w : Fin n → α), ν (atom n w) ≤ μ (atom n w)) : ν ≤ μ := by
  classical
  apply Measure.le_iff.mpr
  intro s hs
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨t, ht, hclose⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ + ν)
      prefixAlgebra_isSetRing
      ⟨{univ}, by simp, by simpa using prefixAlgebra_univ (α := α), by simp⟩
      generateFrom_prefixAlgebra hs (show (0 : ℝ≥0∞) < ε by exact_mod_cast hε)
  have hν : ν s ≤ ν t + ν (s \ t) := by
    calc
      ν s ≤ ν (t ∪ (s \ t)) := measure_mono (by intro x hx; by_cases ht : x ∈ t <;> simp_all)
      _ ≤ ν t + ν (s \ t) := measure_union_le _ _
  have hμ : μ t ≤ μ s + μ (t \ s) := by
    calc
      μ t ≤ μ (s ∪ (t \ s)) := measure_mono (by intro x hx; by_cases hs : x ∈ s <;> simp_all)
      _ ≤ μ s + μ (t \ s) := measure_union_le _ _
  calc
    ν s ≤ ν t + ν (s \ t) := hν
    _ ≤ μ t + ν (s \ t) := add_le_add (measure_le_on_prefixAlgebra ν μ h ht) le_rfl
    _ ≤ (μ s + μ (t \ s)) + ν (s \ t) := add_le_add hμ le_rfl
    _ ≤ (μ s + μ (t ∆ s)) + ν (t ∆ s) := by
      apply add_le_add
      · exact add_le_add le_rfl (measure_mono (show t \ s ⊆ t ∆ s from fun _ hx => Or.inl hx))
      · exact measure_mono (by intro x hx; exact Or.inr hx)
    _ = μ s + (μ + ν) (t ∆ s) := by rw [add_apply, add_assoc]
    _ ≤ μ s + ε := add_le_add le_rfl hclose.le

end MeasureDomination

end DoobSelection
end
