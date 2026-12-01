/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MaximalSeam
public import LeanPool.BurnsideX.ART.Word.Replacement

/-!
# Literal free reduction after a maximal-occurrence complement

The complement is a group expression. Its displayed reduced word is justified
before it is inserted into the literal contexts. No canonicalization or new
rank-realization law is assumed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inverse reversal preserves literal reducedness. -/
theorem isReduced_invRev_of_isReduced {α : Type*}
    (w : List (α × Bool)) (hw : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced (FreeGroup.invRev w) := by
  classical
  apply FreeGroup.isReduced_iff_reduce_eq.mpr
  rw [FreeGroup.reduce_invRev, hw.reduce_eq]

/-- A periodic right continuation of a maximal occurrence cannot cancel after
it is inverse-reversed and placed against the occurrence's right context. -/
theorem IsMaximalRankOccurrence.isReduced_inv_right_context
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R w : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n j A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j) (K : ℕ)
    (hperiod : u ++ w <:+: (List.replicate K a.toWord).flatten)
    (hw : FreeGroup.IsReduced w) : FreeGroup.IsReduced (FreeGroup.invRev w ++ R) := by
  have hj := ((isMaximalRankOccurrence_iff n j A L u R).mp hmax).1
  have hR := hmax.reduced_parts.2.2
  cases w with
  | nil => simpa only [FreeGroup.invRev_empty, List.nil_append] using hR
  | cons c w =>
    cases R with
    | nil => simpa only [List.append_nil] using isReduced_invRev_of_isReduced (c :: w) hw
    | cons b R =>
      have hboundary : b ≠ c := by
        intro hb
        subst b
        have hsub : u ++ [c] <:+: u ++ c :: w :=
          ⟨[], w, by simp only [List.nil_append, List.append_assoc, List.singleton_append]⟩
        obtain ⟨d, N, hd, _, hext⟩ := exists_aligned_rank_period
          m n hm hn hbound j hj hprev a ha (u ++ [c]) K (hsub.trans hperiod)
        exact hmax.not_extend_right d N hd c hext R rfl
      apply List.isChain_append.mpr
      refine ⟨isReduced_invRev_of_isReduced (c :: w) hw, hR, ?_⟩
      intro x hx y hy hxy
      have hx' : x = (c.1, !c.2) := by
        rw [FreeGroup.invRev_cons] at hx
        simpa only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.getLast?_concat, Option.mem_def,
          Option.some.injEq] using hx.symm
      have hy' : y = b := by
        simpa only [List.head?_cons, Option.mem_def, Option.some.injEq] using hy.symm
      subst x
      subst y
      by_contra hbool
      apply hboundary
      refine Prod.ext (show b.1 = c.1 from hxy.symm) ?_
      simpa only [Bool.not_not] using congrArg Bool.not (Bool.eq_not.mpr hbool).symm

/-- If the chosen maximal occurrence is a prefix of one relator, its nontrivial
complement can be inserted literally without cancellation at either boundary. -/
theorem IsMaximalRankOccurrence.isReduced_complement_of_prefix_relator
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n j A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (hprefix : u <+: (List.replicate n a.toWord).flatten)
    (v : FreeGroup (Fin m)) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) (hvne : v ≠ 1) :
    FreeGroup.IsReduced (L ++ v.toWord ++ R) := by
  have hj := ((isMaximalRankOccurrence_iff n j A L u R).mp hmax).1
  have hacyc := (root_properties_of_pow_mem_relators n j (by omega) hj a ha).2
  obtain ⟨w, hw⟩ := hprefix
  have hwred : FreeGroup.IsReduced w := by
    apply (hacyc.flatten_replicate n).isReduced.infix
    exact ⟨u, [], by simpa only [List.append_nil] using hw⟩
  have hpow : a ^ n = FreeGroup.mk u * FreeGroup.mk w := by
    rw [FreeGroup.mul_mk, hw, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hvgroup : v = (FreeGroup.mk w)⁻¹ := by
    rw [hv, hpow, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hvword : v.toWord = FreeGroup.invRev w := by
    rw [hvgroup, FreeGroup.toWord_inv, FreeGroup.toWord_mk, hwred.reduce_eq]
  have hwne : w ≠ [] := by
    intro hwzero
    apply hvne
    rw [hvgroup, hwzero]
    rfl
  have htwice : (List.replicate (n + n) a.toWord).flatten =
      (u ++ w) ++ (u ++ w) := by
    rw [List.replicate_add, List.flatten_append, ← hw]
  have hperiodleft : w ++ u <:+: (List.replicate (n + n) a.toWord).flatten := by
    refine ⟨u, w, ?_⟩
    rw [htwice]
    simp only [List.append_assoc]
  have hmax' : IsMaximalRankOccurrence n j A (FreeGroup.invRev (FreeGroup.invRev L)) u R := by
    simpa only [FreeGroup.invRev_invRev] using hmax
  have hleftrev := IsMaximalRankOccurrence.isReduced_append_of_periodic_left_context
    m n hm hn hbound j hprev A (FreeGroup.invRev L) u R w hmax' a ha (n + n)
      hperiodleft hwred
  have hleft : FreeGroup.IsReduced (L ++ FreeGroup.invRev w) := by
    have h := isReduced_invRev_of_isReduced (w ++ FreeGroup.invRev L) hleftrev
    simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev] using h
  have hperiodright : u ++ w <:+: (List.replicate n a.toWord).flatten :=
    ⟨[], [], by simpa only [List.nil_append, List.append_nil] using hw⟩
  have hright := IsMaximalRankOccurrence.isReduced_inv_right_context
    m n hm hn hbound j hprev A L u R w hmax a ha n hperiodright hwred
  have hinvne : FreeGroup.invRev w ≠ [] := by
    intro hz
    have h := congrArg FreeGroup.invRev hz
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_empty] at h
    exact hwne h
  rw [hvword]
  exact FreeGroup.IsReduced.append_overlap hleft hright hinvne

/-- A nonidentity complement of any maximal rank occurrence is literally
reduced in its original contexts. The period remainder may be any prefix;
in particular this covers the proper-remainder convention and the
boundary k=n with a nonempty remainder. -/
theorem IsMaximalRankOccurrence.isReduced_complement
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n j A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (k : ℕ) (a₁ : List (Fin m × Bool)) (ha₁ : a₁ <+: a.toWord)
    (hu : u = (List.replicate k a.toWord).flatten ++ a₁)
    (v : FreeGroup (Fin m)) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) (hvne : v ≠ 1) :
    FreeGroup.IsReduced (L ++ v.toWord ++ R) := by
  by_cases hkn : n ≤ k
  · have hj := ((isMaximalRankOccurrence_iff n j A L u R).mp hmax).1
    have hacyc := (root_properties_of_pow_mem_relators n j (by omega) hj a ha).2
    have hsplitpow : (List.replicate k a.toWord).flatten =
        (List.replicate n a.toWord).flatten ++ (List.replicate (k - n) a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hkn]
    have hsplit : u = (List.replicate n a.toWord).flatten ++
        ((List.replicate (k - n) a.toWord).flatten ++ a₁) := by
      rw [hu, hsplitpow, List.append_assoc]
    have hremred : FreeGroup.IsReduced ((List.replicate (k - n) a.toWord).flatten ++ a₁) := by
      apply hmax.reduced_parts.2.1.infix
      exact ⟨(List.replicate n a.toWord).flatten, [],
        by simpa only [List.append_nil] using hsplit.symm⟩
    have humk : FreeGroup.mk u = a ^ n *
        FreeGroup.mk ((List.replicate (k - n) a.toWord).flatten ++ a₁) := by
      rw [hsplit, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    have hvword : v.toWord = (List.replicate (k - n) a.toWord).flatten ++ a₁ := by
      rw [hv, humk, inv_mul_cancel_left, FreeGroup.toWord_mk, hremred.reduce_eq]
    have hinput : FreeGroup.IsReduced
        (L ++ (List.replicate k a.toWord).flatten ++ a₁ ++ R) := by
      have hred : FreeGroup.IsReduced A.toWord := FreeGroup.isReduced_toWord
      rw [((isMaximalRankOccurrence_iff n j A L u R).mp hmax).2.1, hu] at hred
      simpa only [List.append_assoc] using hred
    rw [hvword]
    by_cases hpos : 0 < k - n
    · have hred := isReduced_change_positive_repetition L a.toWord (a₁ ++ R) k (k - n)
        (by omega) hpos hacyc (by simpa only [List.append_assoc] using hinput)
      simpa only [List.append_assoc] using hred
    · have hz : k - n = 0 := by omega
      have ha₁ne : a₁ ≠ [] := by
        intro ha₁zero
        apply hvne
        apply FreeGroup.toWord_eq_nil_iff.mp
        simpa only [hz, List.replicate_zero, List.flatten_nil, List.nil_append, ha₁zero] using
            hvword
      rw [hz, List.replicate_zero, List.flatten_nil, List.nil_append]
      exact isReduced_erase_repetitions_before_prefix L a.toWord a₁ R k
        (by omega) ha₁ ha₁ne hinput
  · have hprefix : u <+: (List.replicate n a.toWord).flatten := by
      have hp : u <+: (List.replicate (k + 1) a.toWord).flatten := by
        rw [hu, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        exact (List.prefix_append_right_inj _).mpr ha₁
      exact hp.trans (flatten_replicate_prefix a.toWord (by omega))
    exact IsMaximalRankOccurrence.isReduced_complement_of_prefix_relator m n hm hn hbound j hprev
      A L u R hmax a ha hprefix v hv hvne

end BurnsideX.Proof
