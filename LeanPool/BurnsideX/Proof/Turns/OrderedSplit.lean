/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CanonicalPrefixTurn
public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions

/-! # Splitting two ordered occurrences before canonicalizing the factors -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Cut immediately before the second occurrence. Only the actual overlap
is lost from the first one, so fewer than sixteen of its periods are lost.
If there is a genuine intervening gap, the entire first occurrence survives. -/
theorem exists_ordered_rank_occurrence_split (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b : FreeGroup (Fin m)) (L u R M z T : List (Fin m × Bool)) (K J : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten) (horder : L.length < M.length) :
    ∃ x y gap : List (Fin m × Bool), u = x ++ y ∧ M = L ++ x ++ gap ∧
      A.toWord = L ++ x ++ gap ++ z ++ T ∧
      u.length < x.length + 16 * a.toWord.length ∧ (gap ≠ [] → x = u) := by
  have hne : ¬(L = M ∧ u = z ∧ R = T) := by
    intro heq
    have := congrArg List.length heq.1
    omega
  have hmeet := (maximal_rank_occurrence_intersection_lt_sixteen
    m n hm hn hbound r hr hprev A L u R M z T hmaxU hmaxZ hne a b ha hb K J hu hz).1
  have hend : L.length + u.length < M.length + z.length := by
    by_contra hnot
    exact hne (hmaxU.eq_of_interval_containment A L u R M z T hmaxZ
      (by omega) (by omega))
  have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp hmaxU).2.1
  have hwordZ := ((isMaximalRankOccurrence_iff n r A M z T).mp hmaxZ).2.1
  let x := u.take (M.length - L.length)
  let y := u.drop (M.length - L.length)
  have hxy : u = x ++ y := (List.take_append_drop _ u).symm
  have hxlen : x.length = min (M.length - L.length) u.length := List.length_take
  have hprefix : L ++ x <+: A.toWord := by
    rw [hwordU, hxy]
    exact ⟨y ++ R, by simp only [List.append_assoc]⟩
  obtain ⟨gap, hgap⟩ := List.prefix_of_prefix_length_le hprefix
    (show M <+: A.toWord from ⟨z ++ T, by simpa only [List.append_assoc] using hwordZ.symm⟩)
    (by simp only [List.length_append]; omega)
  have hgaplen := congrArg List.length hgap
  simp only [List.length_append] at hgaplen
  refine ⟨x, y, gap, hxy, hgap.symm, ?_, ?_, ?_⟩
  · rw [hwordZ, ← hgap]
  · omega
  · intro hgapne
    have hgapPos : 0 < gap.length := List.length_pos_iff.mpr hgapne
    have hxEq : x.length = u.length := by omega
    exact (show x <+: u from ⟨y, hxy.symm⟩).eq_of_length hxEq

/-- The left factor of the second merging diagram is constructed at the
actual cut before the second occurrence. Its corresponding turn loses fewer
than 31 periods in total: fewer than 16 at the cut and 15 at normalization. -/
theorem exists_left_factor_turn_of_ordered_occurrences (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R M z T : List (Fin m × Bool)) (K J : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten) (horder : L.length < M.length)
    (hlong : 47 * a.toWord.length ≤ u.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    ∃ W : FreeGroup (Fin m), ∃ v S : List (Fin m × Bool), ∃ N : ℕ,
      IsMaximalRankOccurrence n r (rankCanonicalForm n (r - 1) (FreeGroup.mk M)) L v S ∧
      v <+: (List.replicate N a.toWord).flatten ∧
      u.length < v.length + 31 * a.toWord.length ∧
      W = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk S) ∧
      IsRankTurn n r (rankCanonicalForm n (r - 1) (FreeGroup.mk M)) W ∧
      A = rankCanonicalForm n (r - 1)
        (rankCanonicalForm n (r - 1) (FreeGroup.mk M) *
          rankCanonicalForm n (r - 1) (FreeGroup.mk (z ++ T))) ∧
      B = rankCanonicalForm n (r - 1)
        (W * rankCanonicalForm n (r - 1) (FreeGroup.mk (z ++ T))) := by
  obtain ⟨x, y, gap, hxy, hM, _, hloss, _⟩ := exists_ordered_rank_occurrence_split
    m n hm hn hbound r hr hprev A a b L u R M z T K J hmaxU hmaxZ ha hb hu hz horder
  have hwordZ := ((isMaximalRankOccurrence_iff n r A M z T).mp hmaxZ).2.1
  have hMword : (FreeGroup.mk M).toWord = M := by
    rw [FreeGroup.toWord_mk, hmaxZ.reduced_parts.1.reduce_eq]
  have hP : (FreeGroup.mk M).toWord <+: A.toWord := by
    rw [hMword, hwordZ]
    exact ⟨z ++ T, by simp only [List.append_assoc]⟩
  have hsplit : A = FreeGroup.mk M * FreeGroup.mk (z ++ T) := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, List.append_assoc] using
      congrArg FreeGroup.mk hwordZ
  obtain ⟨W, v, S, N, hmaxV, hv, hvloss, hW, hturn, hproduct, hdiagram⟩ :=
    exists_turn_in_canonical_prefix m n hm hn hbound r hr hprev A B (FreeGroup.mk M)
      (FreeGroup.mk (z ++ T)) a hA hP hsplit ha L x y R gap K
      (by simpa only [← hxy] using hmaxU) (by simpa only [← hxy] using hu)
      (by rw [hMword]; exact hM) (by omega) (by simpa only [← hxy] using hB)
  exact ⟨W, v, S, N, hmaxV, hv, by omega, hW, hturn, hproduct, hdiagram⟩

end BurnsideX.Proof
