/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Construction

/-!
# Rank: Global

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The selected rank interface, obtained from the explicit realization theorem. -/
theorem rankHypotheses (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) :
    ∀ r, RankHypotheses m n r (selectedTriangles n) :=
  selectedTriangles_spec m n (exists_rankHypotheses m n hm hn hbound)

/-- Convenience view for completion arguments, after simultaneous realization.
The induction constructing the ranks must instead pass its already established
core laws explicitly, rather than use this global accessor. -/
theorem rankCoreHypotheses (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) :
    ∀ r, RankCoreHypotheses m n r (selectedTriangles n) :=
  fun r => (rankHypotheses m n hm hn hbound r).toRankCoreHypotheses

/-- Pairwise disjoint relator sets assign a relator to at most one rank. -/
theorem relator_rank_unique (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (x : FreeGroup (Fin m)) {i j : ℕ} (hi : x ∈ relators n i)
    (hj : x ∈ relators n j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (Set.disjoint_left.mp
      ((rankCoreHypotheses m n hm hn hbound j).rel_disjoint i hij) hi hj)
  · exact hij
  · exact False.elim (Set.disjoint_left.mp
      ((rankCoreHypotheses m n hm hn hbound i).rel_disjoint j hij) hj hi)

/-- An explicit fractional-power occurrence of measure greater
than a bound at least one has a nonempty period no longer than the ambient word.
This is derived from the explicit ratio characterization. -/
theorem HasLargeRankPower.exists_short_period {m n r : ℕ} {q : ℚ} (hq : 1 ≤ q)
    {x : FreeGroup (Fin m)} (hx : HasLargeRankPower n r q x) :
    ∃ a : FreeGroup (Fin m), a.toWord.length ≤ x.toWord.length ∧ a ^ n ∈ relators n r := by
  obtain ⟨a, _, _, hrel, k, u, _, hword, hlen⟩ := (hasLargeRankPower_iff n r q x).mp hx
  have hmeasure : (a.toWord.length : ℚ) ≤ q * (a.toWord.length : ℚ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg a.toWord.length)
  have hshort : a.toWord.length < u.length := Nat.cast_lt.mp (hmeasure.trans_lt hlen)
  exact ⟨a, hshort.le.trans hword.length_le, hrel⟩

/-- A fixed word has no large fractional-power occurrences at sufficiently high
ranks: only finitely many possible short periods can contribute, and each
relator belongs to at most one rank. -/
theorem exists_high_rank_power_bound (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m)) (q : ℚ) (hq : 1 ≤ q) :
    ∃ R, ∀ r, R ≤ r → ¬HasLargeRankPower n r q x := by
  let s : Set (FreeGroup (Fin m)) :=
    {a | a.toWord.length ≤ x.toWord.length ∧ ∃ r, a ^ n ∈ relators n r}
  have hs : s.Finite := (finite_freeGroup_length_le x.toWord.length).subset
    (fun _ ha => ha.1)
  obtain ⟨R, hR⟩ := exists_uniform_rank_bound hs
    (fun a r => a ^ n ∈ relators n r) (fun _ ha => ha.2)
  refine ⟨R, ?_⟩
  intro r hr hlarge
  obtain ⟨a, ha, har⟩ := hlarge.exists_short_period hq
  obtain ⟨i, hi, hai⟩ := hR a ⟨ha, r, har⟩
  have hir := relator_rank_unique m n hm hn hbound (a ^ n) hai har
  omega

/-- A constant rank sequence is a special case of the eventual-value rule. -/
theorem canonicalForm_eq_self_of_rank_fixed (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m))
    (hfix : ∀ r, rankCanonicalForm n r x = x) : canonicalForm n x = x := by
  rw [canonicalForm_eq_rank_of_stable m n hm hn hbound x 0
    (fun i _ => (hfix i).trans (hfix 0).symm), hfix 0]

end BurnsideX.Proof
