/-
Copyright (c) 2026 Mark Gladden and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden, Lean Pool contributors
-/
module

public import LeanPool.C145.C145N6LiteralRows

/-!
# Symmetry of the six-vertex certificate tensors

The two literal tables are invariant under adjacent swaps. These symmetries reduce the
arithmetic checks for the physical tensor and the saved residue to ordered triples.
-/

public section

namespace C145N6Literal

/-- For a predicate invariant under adjacent swaps, it suffices to check ordered triples. -/
theorem of_ordered_triples {α : Type*} [LinearOrder α] {P : α → α → α → Prop}
    (swapFirst : ∀ i j k, P j i k → P i j k) (swapLast : ∀ i j k, P i k j → P i j k)
    (ordered : ∀ i j k, i ≤ j → j ≤ k → P i j k) (i j k : α) : P i j k := by
  have firstPair (i j k : α) (hij : i ≤ j) : P i j k := by
    rcases le_total j k with hjk | hkj
    · exact ordered i j k hij hjk
    rcases le_total i k with hik | hki
    · exact swapLast i j k (ordered i k j hik hkj)
    · exact swapLast i j k (swapFirst i k j (ordered k i j hki hij))
  rcases le_total i j with hij | hji
  · exact firstPair i j k hij
  · exact swapFirst i j k (firstPair j i k hji)

private theorem literalTensor_swap_first (i j : Fin 6) :
    baseTensor i j = baseTensor j i ∧ directionTensor i j = directionTensor j i := by
  fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl⟩

theorem baseTensor_swap_first (i j k : Fin 6) :
    baseTensor i j k = baseTensor j i k :=
  congrFun (literalTensor_swap_first i j).1 k

theorem directionTensor_swap_first (i j k : Fin 6) :
    directionTensor i j k = directionTensor j i k :=
  congrFun (literalTensor_swap_first i j).2 k

private theorem literalTensor_swap_last_of_lt (j k : Fin 6) (h : j < k) :
    ∀ i : Fin 6, baseTensor i j k = baseTensor i k j ∧
      directionTensor i j k = directionTensor i k j := by
  fin_cases j <;> fin_cases k <;> try contradiction
  all_goals
    intro i
    fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem literalTensor_swap_last (i j k : Fin 6) :
    baseTensor i j k = baseTensor i k j ∧ directionTensor i j k = directionTensor i k j := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact literalTensor_swap_last_of_lt j k hjk i
  · exact ⟨rfl, rfl⟩
  · obtain ⟨base, direction⟩ := literalTensor_swap_last_of_lt k j hkj i
    exact ⟨base.symm, direction.symm⟩

theorem baseTensor_swap_last (i j k : Fin 6) :
    baseTensor i j k = baseTensor i k j :=
  (literalTensor_swap_last i j k).1

theorem directionTensor_swap_last (i j k : Fin 6) :
    directionTensor i j k = directionTensor i k j :=
  (literalTensor_swap_last i j k).2

theorem directionTensor_ground_first (j k : Fin 6) : directionTensor 0 j k = 0 := by
  fin_cases j <;> fin_cases k <;> rfl

end C145N6Literal
