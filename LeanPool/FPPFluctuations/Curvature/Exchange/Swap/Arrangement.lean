/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Swap.Permutation
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.Ring.Parity

/-! Finite arrangements of the commuting swaps in the interval tests (pl:4945–4955). -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace FPPCurvature

open CurvatureVariance

/-- The arrangement of a subset `A` of swaps (pl:4947): the composition of the swaps `σ_l, l ∈ A`;
the swaps commute, so it is the swap of the coordinates lying in an odd number of the regions. -/
noncomputable def arrangement {κ : Type*} (S : κ → Set RCoord) (a : Vertex 1) (A : Finset κ)
    (x : PairSample) : PairSample := by
  classical
  exact regionSwap {c | Odd (A.filter fun l => c ∈ S l).card} a x

theorem arrangement_insert {κ : Type*} [DecidableEq κ] (S : κ → Set RCoord) (a : Vertex 1)
    {A : Finset κ} {l : κ} (hl : l ∉ A) (x : PairSample) :
    arrangement S a (insert l A) x = regionSwap (S l) a (arrangement S a A x) := by
  classical
  unfold arrangement
  rw [regionSwap_regionSwap_eq_symmDiff]
  congr 1
  ext c
  simp only [Set.mem_symmDiff, mem_ofPred_eq, Finset.filter_insert]
  by_cases hc : c ∈ S l
  · have hfiltered : l ∉ A.filter (fun j => c ∈ S j) := fun h => hl (Finset.mem_filter.mp h).1
    simp [hc, Finset.card_insert_of_notMem hfiltered, Nat.odd_add_one]
  · simp [hc]

theorem arrangement_empty {κ : Type*} (S : κ → Set RCoord) (a : Vertex 1) (x : PairSample) :
    arrangement S a ∅ x = x := by
  funext c
  unfold arrangement
  apply regionSwap_apply_of_notMem
  simp [pairRegion]

theorem arrangement_regionSwap {κ : Type*} [DecidableEq κ] (S : κ → Set RCoord) (a : Vertex 1)
    (A : Finset κ) (l : κ) (x : PairSample) :
    arrangement S a A (regionSwap (S l) a x) = arrangement S a (symmDiff A {l}) x := by
  by_cases hl : l ∈ A
  · have hdiff : symmDiff A {l} = A.erase l := by
      ext k
      by_cases hk : k = l
      · subst k
        simp [Finset.mem_symmDiff, hl]
      · simp [Finset.mem_symmDiff, hk]
    have hinsert := arrangement_insert S a (Finset.notMem_erase l A) (regionSwap (S l) a x)
    rw [Finset.insert_erase hl] at hinsert
    rw [hdiff, hinsert]
    change regionSwap (S l) a (regionSwap _ a (regionSwap (S l) a x)) = _
    rw [regionSwap_comm _ (S l), regionSwap_regionSwap]
    rfl
  · have hdiff : symmDiff A {l} = insert l A := by
      ext k
      by_cases hk : k = l
      · subst k
        simp [Finset.mem_symmDiff, hl]
      · simp [Finset.mem_symmDiff, hk]
    rw [hdiff, arrangement_insert S a hl]
    exact regionSwap_comm _ _ a x

theorem measurePreserving_arrangement (F : Measure ℝ≥0) [IsProbabilityMeasure F] {κ : Type*}
    (S : κ → Set RCoord) (a : Vertex 1) (A : Finset κ) :
    MeasurePreserving (arrangement S a A) (pairLaw F) (pairLaw F) := by
  classical
  exact measurePreserving_regionSwap F {c | Odd (A.filter fun l => c ∈ S l).card} a

end FPPCurvature
