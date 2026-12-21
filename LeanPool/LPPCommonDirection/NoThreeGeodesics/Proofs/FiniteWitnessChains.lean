/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
import Mathlib.Data.List.Sort

/-!
# Ordered finite chains of recovering cocycles

A finite collection of comparable recovering cocycles can be sorted between two endpoint
cocycles. Sorting preserves every label and repeated occurrence needed for counting. This
supports the proof of Proposition 6.3 of *Geodesics with a common direction in the planar corner
growth model*.
-/

public section

open LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- Equation `eq:chain`: sort finitely many comparable recovering witnesses, retain their labels
and occurrences, and place the endpoint cocycles around the resulting chain. -/
theorem exists_ordered_witness_chain
    {ω : WeightEnvironment} {ι : Type*}
    (lower upper : RecoveringCocycle ω)
    (witnesses : List (RecoveringCocycle ω × ι))
    (hComparable : ∀ p ∈ witnesses, ∀ q ∈ witnesses,
      cocycleSoutheastLE p.1.val q.1.val ∨ cocycleSoutheastLE q.1.val p.1.val)
    (hLower : ∀ p ∈ witnesses, cocycleSoutheastLE lower.val p.1.val)
    (hUpper : ∀ p ∈ witnesses, cocycleSoutheastLE p.1.val upper.val)
    (hEndpoints : cocycleSoutheastLE lower.val upper.val) :
    ∃ sorted : List (RecoveringCocycle ω × ι),
      witnesses.Perm sorted ∧
      sorted.Pairwise (fun p q => cocycleSoutheastLE p.1.val q.1.val) ∧
      List.Pairwise cocycleSoutheastLE
        (lower.val :: sorted.map (fun p => p.1.val) ++ [upper.val]) := by
  classical
  let Candidate := {p : RecoveringCocycle ω × ι // p ∈ witnesses}
  let candidateOrder : Candidate → Candidate → Prop := fun p q =>
    cocycleSoutheastLE p.val.1.val q.val.1.val
  let compare : Candidate → Candidate → Bool := fun p q => decide (candidateOrder p q)
  let candidates : List Candidate := witnesses.attach
  let sortedCandidates : List Candidate := candidates.mergeSort compare
  -- Restrict the total preorder to actual witnesses, so unrelated cocycles need not be comparable.
  have hSortedBool : sortedCandidates.Pairwise (fun p q => compare p q = true) := by
    have h := candidates.pairwise_mergeSort (le := compare)
      (fun p q r hpq hqr => by
        have hpq' : candidateOrder p q := by
          simpa only [compare, decide_eq_true_eq] using hpq
        have hqr' : candidateOrder q r := by
          simpa only [compare, decide_eq_true_eq] using hqr
        simpa only [compare, candidateOrder, decide_eq_true_eq] using
          cocycleSoutheastLE_trans hpq' hqr')
      (by
        intro p q
        simpa [compare, candidateOrder] using
          hComparable p.val p.property q.val q.property)
    simpa only [sortedCandidates] using h
  have hSortedCandidates : sortedCandidates.Pairwise candidateOrder := by
    apply hSortedBool.imp
    intro p q hpq
    simpa [compare, candidateOrder] using hpq
  -- Merge sort gives a permutation, so the witness labels and duplicate entries survive.
  have hSortedPerm : candidates.Perm sortedCandidates := by
    exact (List.mergeSort_perm candidates compare).symm
  let sorted : List (RecoveringCocycle ω × ι) := sortedCandidates.map Subtype.val
  have hPerm : witnesses.Perm sorted := by
    simpa only [sorted, candidates, List.attach_map_subtype_val] using
      hSortedPerm.map Subtype.val
  have hPairwise : sorted.Pairwise (fun p q => cocycleSoutheastLE p.1.val q.1.val) := by
    dsimp only [sorted]
    rw [List.pairwise_map]
    simpa only [candidateOrder] using hSortedCandidates
  let middle : List LatticeField := sorted.map (fun p => p.1.val)
  have hMiddle : middle.Pairwise cocycleSoutheastLE := by
    dsimp only [middle]
    rw [List.pairwise_map]
    exact hPairwise
  have hLowerMiddle : ∀ c ∈ middle, cocycleSoutheastLE lower.val c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hLower q.val q.property
  have hMiddleUpper : ∀ c ∈ middle, cocycleSoutheastLE c upper.val := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hUpper q.val q.property
  have hTail : List.Pairwise cocycleSoutheastLE (middle ++ [upper.val]) := by
    rw [List.pairwise_append]
    refine ⟨hMiddle, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact hMiddleUpper a ha
  have hHead : ∀ b ∈ middle ++ [upper.val], cocycleSoutheastLE lower.val b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hLowerMiddle b hb
    · have hb' : b = upper.val := List.mem_singleton.mp hb
      subst b
      exact hEndpoints
  have hChain : List.Pairwise cocycleSoutheastLE
      (lower.val :: middle ++ [upper.val]) :=
    List.Pairwise.cons hHead hTail
  refine ⟨sorted, hPerm, hPairwise, ?_⟩
  simpa only [middle] using hChain

end LPP.NoThreeGeodesics
