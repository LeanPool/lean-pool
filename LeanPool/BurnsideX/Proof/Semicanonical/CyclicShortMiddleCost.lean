/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicBoundaryTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicShortMiddleSurcharge

/-! # Constructed threshold-47 accounting for a short replacement middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reserve the actual removed maximal occurrence. The constructed boundary
credits pay every affected target except for a total residual below 440.
The replacement is sixteen-power-free, including the exact fifteen-copy case. -/
theorem cyclic_affected_cost_bound_of_sixteen_free_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P D u E S Q : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ D ++ u ++ E ++ S)
    (hwordB : B.toWord = P ++ Q ++ S)
    (hturned : IsMaximalRankOccurrence n r A (P ++ D) u (E ++ S))
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hcounted : (47 : ℚ) * a.toWord.length ≤ u.length)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 16 b.toWord).flatten <:+: Q) :
    let weight := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => (p.1.2.1.length : ℚ) / p.2.toWord.length
    let old := (finite_maximal_rank_occurrences_at_least n r (by omega) hr A 47
        (by norm_num)).toFinset.filter
      (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧
        p.1.1.length ≤ P.length + (D ++ u ++ E).length)
    let fresh := (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 47
        (by norm_num)).toFinset.filter
      (fun p => P.length ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ P.length + Q.length)
    fresh.sum weight + (u.length : ℚ) / a.toWord.length < old.sum weight + 440 := by
  classical
  intro weight old fresh
  obtain ⟨cx, cz, hcharges, houtside, hbudget⟩ := exists_cyclic_boundary_transport_budget
    m n hm hn hbound r hr hprev A B P D u E S Q hwordA hwordB hturned a ha K hu hcounted
    fresh (fun _ hp => hp)
  have hdata (p) (hp : p ∈ fresh) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr B 47 (by norm_num)).mem_toFinset.mp
      (Finset.mem_filter.mp hp).1
  have hsurcharge := closed_short_middle_cyclic_boundary_surcharge_lt_440
    m n hm hn hbound r hr hprev B P Q S hwordB hfree fresh hdata cx cz
    (fun p hp => ⟨(hcharges p hp).1, (hcharges p hp).2.1⟩) houtside
  exact hbudget.trans_lt
    (add_lt_add_of_le_of_lt (le_refl (old.sum weight)) hsurcharge)

end BurnsideX.Proof
