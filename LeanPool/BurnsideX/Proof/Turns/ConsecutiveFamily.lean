/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ConsecutiveIsolation
public import LeanPool.BurnsideX.Proof.Turns.FamilyInitialGraphChoice

/-! # Initializing the turn family with the consecutive-label graph -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A complete finite ordered enumeration of the paper's [78,n−122]
occurrences supports the graph connecting consecutive labels. Its nonedges
are isolated by actual intermediate occurrences, and the constructed marked
family keeps the original occurrence and root functions unchanged. -/
theorem exists_initial_consecutive_rank_turn_family {ι : Type*} [LinearOrder ι] [Fintype ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : ι → FreeGroup (Fin m))
    (hdata : ∀ j, IsMaximalRankOccurrence n r A (occ j).1 (occ j).2.1 (occ j).2.2 ∧
      roots j ^ n ∈ relators n r ∧ ∃ K : ℕ,
        (occ j).2.1 <+: (List.replicate K (roots j).toWord).flatten ∧
          78 * (roots j).toWord.length ≤ (occ j).2.1.length ∧
          (occ j).2.1.length ≤ (n - 122) * (roots j).toWord.length)
    (hordered : StrictMono (fun j => (occ j).1.length))
    (E : ι → ι → Prop) [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) :
    ∃ cores : ι → List (Fin m × Bool), ∃ coreRoots : ι → FreeGroup (Fin m),
      ∃ leftCaps rightCaps : ι → List (Fin m × Bool),
        RankTurnFamilyHypotheses m n r E Finset.univ (fun j => (roots j).toWord.length)
          cores coreRoots A occ roots leftCaps rightCaps := by
  classical
  obtain ⟨hsymmetric, hirrefl, hadjacent, hdegree⟩ :=
    linear_order_cover_graph_bounds E hE Finset.univ
  have hseparated : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι),
      i < j → ¬E i j → IsRankIsolatedToRight n r A (occ i) (occ j) := by
    intro i _ j _ hij hnot
    apply rank_family_cover_graph_separated m n hm hn hbound r hr hprev A occ roots
      (fun k => ?_) hordered E hE i j hij hnot
    obtain ⟨hmax, hrel, K, hperiod, hlo, _⟩ := hdata k
    exact ⟨hmax, hrel, K, hperiod,
      (Nat.mul_le_mul_right (roots k).toWord.length (by omega : 47 ≤ 78)).trans hlo⟩
  obtain ⟨cores, coreRoots, occ', roots', leftCaps, rightCaps, hfamily, hsame⟩ :=
    exists_initial_rank_turn_family_of_graph m n hm hn hbound r hr hprev A hA Finset.univ
      occ roots (fun j _ => hdata j) (hordered.strictMonoOn _) E
      hsymmetric hirrefl (fun i _ j _ hij k _ hik hkj => hadjacent i j hij k hik hkj)
      (fun j _ => hdegree j) hseparated
  have hocc : occ' = occ := funext (fun j => (hsame j (Finset.mem_univ j)).1)
  have hroots : roots' = roots := funext (fun j => (hsame j (Finset.mem_univ j)).2)
  exact ⟨cores, coreRoots, leftCaps, rightCaps, by simpa only [hocc, hroots] using hfamily⟩

end BurnsideX.Proof
