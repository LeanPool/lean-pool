/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface

public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface
public import LeanPool.BurnsideX.Proof.Turns.MarkedCore

/-! # Constructing the initial invariant with a chosen interaction overestimate -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The initial marked family can use any proved interaction overestimate.
Its graph laws are explicit; the protected cores and numerical stability
bounds are still constructed from the paper's interval [78,n−122]. -/
theorem exists_initial_rank_turn_family_of_graph {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1)) (S : Finset ι)
    (occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : ι → FreeGroup (Fin m))
    (hdata : ∀ j ∈ S, IsMaximalRankOccurrence n r A (occ j).1 (occ j).2.1 (occ j).2.2 ∧
      roots j ^ n ∈ relators n r ∧ ∃ K : ℕ,
        (occ j).2.1 <+: (List.replicate K (roots j).toWord).flatten ∧
          78 * (roots j).toWord.length ≤ (occ j).2.1.length ∧
          (occ j).2.1.length ≤ (n - 122) * (roots j).toWord.length)
    (hordered : StrictMonoOn (fun j => (occ j).1.length) (S : Set ι))
    (E : ι → ι → Prop) [DecidableRel E]
    (hsymmetric : ∀ i j, E i j → E j i)
    (hirrefl : ∀ i, ¬E i i)
    (hadjacent : ∀ i ∈ S, ∀ j ∈ S, E i j → ∀ k ∈ S, i < k → k < j → False)
    (hdegree : ∀ j ∈ S, (S.filter (E j)).card ≤ 2)
    (hseparated : ∀ i ∈ S, ∀ j ∈ S, i < j → ¬E i j →
      IsRankIsolatedToRight n r A (occ i) (occ j)) :
    ∃ cores : ι → List (Fin m × Bool), ∃ coreRoots : ι → FreeGroup (Fin m),
    ∃ occ' : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ roots' : ι → FreeGroup (Fin m), ∃ leftCaps rightCaps : ι → List (Fin m × Bool),
      RankTurnFamilyHypotheses m n r E S (fun j => (roots j).toWord.length)
        cores coreRoots A occ' roots' leftCaps rightCaps ∧
      ∀ j ∈ S, occ' j = occ j ∧ roots' j = roots j := by
  classical
  have hpoint : ∀ j, ∃ P w Q : List (Fin m × Bool), ∃ b : FreeGroup (Fin m),
      (j ∈ S → (occ j).2.1 = P ++ w ++ Q ∧ P.length = 31 * (roots j).toWord.length ∧
        Q.length = 31 * (roots j).toWord.length ∧ b ^ n ∈ relators n r ∧
        b.toWord.length = (roots j).toWord.length ∧
        (∃ K : ℕ, w <+: (List.replicate K b.toWord).flatten) ∧ 16 * (roots j).toWord.length ≤
            w.length) ∧
      (j ∉ S → P = [] ∧ Q = []) := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨_, hrel, K, hperiod, hlo, _⟩ := hdata j hj
      obtain ⟨P, w, Q, b, hcore⟩ := exists_rank_occurrence_protected_core m n hm hn hbound r hr
          hprev
        (roots j) hrel (occ j).2.1 K hperiod hlo
      exact ⟨P, w, Q, b, fun _ => hcore, fun hnot => False.elim (hnot hj)⟩
    · exact ⟨[], [], [], 1, fun hyes => False.elim (hj hyes), fun _ => ⟨rfl, rfl⟩⟩
  choose leftCaps cores rightCaps coreRoots hchosen using hpoint
  let occ' := fun j => if j ∈ S then occ j else ([], [], [])
  let roots' := fun j => if j ∈ S then roots j else 1
  have hOcc : ∀ j ∈ S, occ' j = occ j := fun j hj => ite_eq_left hj
  have hRoots : ∀ j ∈ S, roots' j = roots j := fun j hj => ite_eq_left hj
  have hcore := fun j hj => (hchosen j).1 hj
  refine ⟨cores, coreRoots, occ', roots', leftCaps, rightCaps, ?_, fun j hj => ⟨hOcc j hj,
      hRoots j hj⟩⟩
  refine {
    canonical := hA
    symmetric := hsymmetric
    irrefl := hirrefl
    adjacent := hadjacent
    degree_bound := hdegree
    maximal := ?_
    relator := ?_
    fractional := ?_
    period_length := ?_
    ordered := ?_
    separated := ?_
    lower := ?_
    upper := ?_
    core_relator := ?_
    core_period_length := ?_
    core_fractional := ?_
    core_long := ?_
    core_decomposition := ?_
    reserve_left := ?_
    reserve_right := ?_
    inactive := ?_ }
  · intro j hj
    change IsMaximalRankOccurrence n r A (occ' j).1 (occ' j).2.1 (occ' j).2.2
    simpa only [hOcc j hj] using (hdata j hj).1
  · intro j hj
    change roots' j ^ n ∈ relators n r
    simpa only [hRoots j hj] using (hdata j hj).2.1
  · intro j hj
    obtain ⟨K, hperiod, _, _⟩ := (hdata j hj).2.2
    exact ⟨K, by simpa only [hOcc j hj, hRoots j hj] using hperiod⟩
  · intro j hj
    rw [hRoots j hj]
  · intro i hi j hj hij
    simpa only [hOcc i hi, hOcc j hj] using hordered hi hj hij
  · intro i hi j hj hij hnot
    rw [hOcc i hi, hOcc j hj]
    exact hseparated i hi j hj hij hnot
  · intro j hj
    obtain ⟨_, _, _, _, hlo, hhi⟩ := hdata j hj
    simpa only [hOcc j hj] using
      (initial_rank_turn_stability_bounds n (S.filter (E j)).card (roots j).toWord.length
          (occ j).2.1.length
        (hdegree j hj) hlo hhi).1
  · intro j hj
    obtain ⟨_, _, _, _, hlo, hhi⟩ := hdata j hj
    simpa only [hOcc j hj] using
      (initial_rank_turn_stability_bounds n (S.filter (E j)).card (roots j).toWord.length
          (occ j).2.1.length
        (hdegree j hj) hlo hhi).2
  · intro j hj
    exact (hcore j hj).2.2.2.1
  · intro j hj
    exact (hcore j hj).2.2.2.2.1
  · intro j hj
    exact (hcore j hj).2.2.2.2.2.1
  · intro j hj
    exact (hcore j hj).2.2.2.2.2.2
  · intro j hj
    simpa only [hOcc j hj] using (hcore j hj).1
  · intro i _ j hj _ _
    exact (hcore j hj).2.1.ge
  · intro i _ j hj _ _
    exact (hcore j hj).2.2.1.ge
  · intro j hj
    exact ⟨ite_eq_right hj, ite_eq_right hj, ((hchosen j).2 hj).1, ((hchosen j).2 hj).2⟩

end BurnsideX.Proof
