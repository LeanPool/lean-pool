/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementPairPrefixClasses
public import LeanPool.BurnsideX.Proof.Turns.MarkedEndpointUniqueness

/-! # Recover original positioned cuts from actual complementary diagrams -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)

include hm hn hbound hr hprev in
/-- Higher: compare two forward diagrams with the SAME marked observer
and aligned root. Their actual reverse cut must recover the same original
maximal occurrence. The observer itself has no artificial upper bound. -/
theorem rank_marked_complement_pair_original_data_eq
    (A B : FreeGroup (Fin m))
    (x y observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a c b : FreeGroup (Fin m))
    (hx : RankMarkedComplementPairHypotheses m n r A B x observer a b)
    (hy : RankMarkedComplementPairHypotheses m n r A B y observer c b) :
    x = y ∧ a = c := by
  have hcoset := rank_marked_complement_source_prefix_class_eq m n hm hn hbound r hr hprev
    A B x observer y a b c hx (Or.inl hy)
  have hxword := ((isMaximalRankOccurrence_iff n r A x.1 x.2.1 x.2.2).mp hx.original_maximal).2.1
  have hyword := ((isMaximalRankOccurrence_iff n r A y.1 y.2.1 y.2.2).mp hy.original_maximal).2.1
  have hleft := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq A hx.source_canonical x.1 y.1
    ⟨x.2.1 ++ x.2.2, by simpa only [List.append_assoc] using hxword.symm⟩
    ⟨y.2.1 ++ y.2.2, by simpa only [List.append_assoc] using hyword.symm⟩ hcoset
  obtain ⟨K, hK⟩ := hx.original_fractional
  obtain ⟨J, hJ⟩ := hy.original_fractional
  exact maximal_rank_occurrence_data_eq_of_common_context n r (by omega) hr A x y a c K J
    hx.original_maximal hy.original_maximal hx.original_relator hy.original_relator
    hK hJ hx.original_lower (Or.inl hleft)

include hm hn hbound hr hprev in
/-- Higher: when the actual observer is itself a bounded original for a
reverse diagram, that reverse diagram recovers the original marked side
and aligned root. Only the two original-side bounds are used. -/
theorem rank_marked_complement_pair_inverse_data_eq
    (A B : FreeGroup (Fin m))
    (original observer recovered : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a b c : FreeGroup (Fin m))
    (hforward : RankMarkedComplementPairHypotheses m n r A B original observer a b)
    (hreverse : RankMarkedComplementPairHypotheses m n r B A observer recovered b c) :
    original = recovered ∧ a = c := by
  have hcoset := rank_marked_complement_source_prefix_class_eq m n hm hn hbound r hr hprev
    A B original observer recovered a b c hforward (Or.inr hreverse)
  have hxword := ((isMaximalRankOccurrence_iff n r A original.1 original.2.1 original.2.2).mp
    hforward.original_maximal).2.1
  have hyword := ((isMaximalRankOccurrence_iff n r A recovered.1 recovered.2.1 recovered.2.2).mp
    hreverse.observer_maximal).2.1
  have hleft := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq A hforward.source_canonical
    original.1 recovered.1
    ⟨original.2.1 ++ original.2.2, by simpa only [List.append_assoc] using hxword.symm⟩
    ⟨recovered.2.1 ++ recovered.2.2, by simpa only [List.append_assoc] using hyword.symm⟩ hcoset
  obtain ⟨K, hK⟩ := hforward.original_fractional
  obtain ⟨J, hJ⟩ := hreverse.observer_fractional
  exact maximal_rank_occurrence_data_eq_of_common_context n r (by omega) hr A
    original recovered a c K J hforward.original_maximal hreverse.observer_maximal
    hforward.original_relator hreverse.observer_relator hK hJ hforward.original_lower (Or.inl hleft)

end

end BurnsideX.Proof
