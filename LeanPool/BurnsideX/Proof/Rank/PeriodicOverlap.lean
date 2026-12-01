/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Stability
public import LeanPool.BurnsideX.ART.Word.PrimitiveOverlap

/-! # A new-rank trace meets fewer than two copies of an absent period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Absence through a rank is stable under rotation using only the earlier
Core laws. Stability at the last rank is derived from those laws. -/
theorem rotated_pow_not_mem_relators_upto_of_previous (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (k : ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉ (⋃ i ≤ s, relators n i) := by
  let c := FreeGroup.mk (a.toWord.rotate k)
  let W := (a ^ n).toWord
  have hWcyc : FreeGroup.IsCyclicallyReduced W := by
    rw [show W = (a ^ n).toWord from rfl, word_pow_of_cyclicallyReduced a hacyc n]
    exact hacyc.flatten_replicate n
  have hword : (c ^ n).toWord = W.rotate k := by
    rw [pow_mk_rotate_of_cyclicallyReduced a hacyc n k, FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate W hWcyc k).isReduced.reduce_eq]
  have hback : (W.rotate k).rotate (W.length - k % W.length) = W := by
    have h := (List.rotate_eq_iff (l := W) (l' := W.rotate k) (n := k)).mp rfl
    simpa only [List.length_rotate] using h.symm
  intro hearly
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
  obtain ⟨his, hci⟩ := Set.mem_iUnion.mp hi
  have hreturn : FreeGroup.mk ((c ^ n).toWord.rotate (W.length - k % W.length)) ∈ relators n i := by
    by_cases hi0 : i = 0
    · subst i
      rw [relators_zero, Set.mem_singleton_iff] at hci ⊢
      rw [hci, FreeGroup.toWord_one, List.rotate_nil]
      rfl
    · exact relators_rotate_of_core m n hm hn hbound i (by omega)
        (fun j hj => hprev j (by omega)) (c ^ n) hci _
  rw [hword, hback] at hreturn
  exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨his,
    by simpa only [W, FreeGroup.mk_toWord] using hreturn⟩⟩)

/-- Two full copies of a primitive old cyclic-canonical period cannot lie
in powers of a new-rank relator when the first period is absent through that
rank. The small-period case uses Fine--Wilf, the other case uses nesting. -/
theorem not_two_periods_in_new_relator_power (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (hb : b ^ n ∈ relators n s) (K : ℕ) :
    ¬(List.replicate 2 a.toWord).flatten <:+: (List.replicate K b.toWord).flatten := by
  intro hsub
  obtain ⟨hbprim, hbcyc⟩ := root_properties_of_pow_mem_relators n s (by omega) (by omega) b hb
  by_cases hlen : b.toWord.length ≤ a.toWord.length
  · obtain ⟨k, hak⟩ := exists_rotate_eq_of_long_power_infix a b ha hbprim
      hcan.cyclicallyReduced hbcyc 2 K (by omega) (by omega) hsub
    have hrel := relators_rotate_of_core m n hm hn hbound s (by omega) hprev (b ^ n) hb k
    rw [← pow_mk_rotate_of_cyclicallyReduced b hbcyc n k, ← hak] at hrel
    exact hnot (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨le_rfl, hrel⟩⟩)
  · have htransfer (c : FreeGroup (Fin m)) (hca : IsCyclicPowerSubword c a) :
        IsCyclicPowerSubword c b := by
      obtain ⟨k, hocc⟩ := (isCyclicPowerSubword_iff c a).mp hca
      have hsize := hocc.length_le
      rw [List.length_rotate] at hsize
      have hsub' : a.toWord ++ a.toWord <:+: (List.replicate K b.toWord).flatten := by
        simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil] using hsub
      exact isCyclicPowerSubword_of_infix_repetitions K
        (hca.power_isInfix_double.trans hsub') (hsize.trans (by omega))
    by_cases hs2 : s = 2
    · subst s
      obtain ⟨c, hc, hccyc, _, hca⟩ := exists_low_rank_relator_cyclicPowerSubword
        m n hm hn hbound (hprev 1 le_rfl) a ha hcan hnot
      obtain ⟨d, _, _, hpow, _, hperiods⟩ := (mem_relators_two_iff n (b ^ n)).mp hb
      have hbd : b = d := pow_left_injective (by omega : n ≠ 0) hpow
      rw [← hbd] at hperiods
      exact hperiods c hccyc hc.ne_one (htransfer c hca)
    · obtain ⟨c, _, _, hc, hca⟩ := exists_rank_relator_cyclicPowerSubword m n hm hn hbound
        s (by omega) (hprev (s - 1) le_rfl) a ha hcan hnot
      exact not_cyclicPowerSubword_of_same_relator_rank n s (by omega) (by omega)
        c b hc hb (htransfer c hca)

/-- The same strict two-copy bound for an arbitrarily phased shared factor.
Its actual cyclic cut is carried through the previous two-copy theorem. -/
theorem new_relator_overlap_lt_two_periods (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (hb : b ^ n ∈ relators n s)
    (N K : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate N a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten) : u.length < 2 * a.toWord.length := by
  by_contra hshort
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix a.toWord u N hua
  let d := FreeGroup.mk (a.toWord.rotate P.length)
  have hdword : d.toWord = Q ++ P := by
    rw [show d = FreeGroup.mk (a.toWord.rotate P.length) from rfl, FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate a.toWord hcan.cyclicallyReduced P.length).isReduced.reduce_eq,
      hcut, List.rotate_append_length_eq]
  have hdlen : d.toWord.length = a.toWord.length := by
    rw [hdword, hcut, List.length_append, List.length_append, Nat.add_comm]
  have hdnot := rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound s (by omega)
    hprev a hcan.cyclicallyReduced hnot P.length
  have hdcan := IsCyclicallyCanonical.rotate_of_core m n hm hn hbound (s - 1) hprev hcan P.length
  have hdpre : u <+: (List.replicate (N + 1) d.toWord).flatten := by
    rw [hdword]
    exact hpre
  have hcopies : (List.replicate 2 d.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix d.toWord (show 2 ≤ N + 3 by omega))
      (hdpre.trans
        (flatten_replicate_prefix d.toWord (show N + 1 ≤ N + 3 by omega)))
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hdlen] using le_of_not_gt hshort
  exact not_two_periods_in_new_relator_power m n hm hn hbound s hs hprev d b
    (ha.rotate P.length) hdcan hdnot hb K (hcopies.isInfix.trans hub)

end BurnsideX.Proof
