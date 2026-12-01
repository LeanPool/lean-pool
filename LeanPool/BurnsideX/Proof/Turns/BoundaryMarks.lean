/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.Proof.Turns.Inversion
public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection

/-! # End caps and the outermost maximal marks -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If a later positioned interval starts in the free prefix, then an earlier
interval consists of a short piece in the prefix and a short overlap. The
overlap may be empty. -/
theorem earlier_interval_length_lt_of_start_in_free_prefix {α : Type*}
    (A D X L u R M v S : List α) (d : ℕ)
    (hA : A = D ++ X) (hu : A = L ++ u ++ R) (hv : A = M ++ v ++ S)
    (hstart : L.length ≤ M.length) (hend : L.length + u.length ≤ M.length + v.length)
    (hcap : M.length ≤ D.length)
    (hfree : ∀ s, s <+: u → s <:+: D → s.length < 15 * d)
    (hoverlap : min (L.length + u.length) (M.length + v.length) -
      max L.length M.length < 16 * d) : u.length < 31 * d := by
  have hcombine (a b : ℕ) (ha : a < 15 * d) (hb : b < 16 * d) :
      a + b < 31 * d := by
    rw [show 31 = 15 + 16 from rfl, Nat.add_mul]
    exact Nat.add_lt_add ha hb
  by_cases hdisjoint : L.length + u.length ≤ M.length
  · have hfactor : u <:+: D := isInfix_of_literal_interval_containment
      A L u R [] D X hu (by simpa only [List.nil_append] using hA)
      (Nat.zero_le _) (by simpa only [List.length_nil, Nat.zero_add] using hdisjoint.trans hcap)
    calc
      u.length < 15 * d := hfree u (List.prefix_refl _) hfactor
      _ ≤ 31 * d := Nat.mul_le_mul_right d (Nat.le_add_right 15 16)
  · have hmeet : M.length ≤ L.length + u.length := (lt_of_not_ge hdisjoint).le
    obtain ⟨s, c, t, hM, hU, _, hR⟩ := exists_pieces_of_crossing_literal_intervals
      A L u R M v S hu hv hstart hend hmeet
    have hsword : A = L ++ s ++ (c ++ R) := by
      simpa only [hU, List.append_assoc] using hu
    have hsEnd : L.length + s.length ≤ D.length := by
      rw [← List.length_append, ← hM]
      exact hcap
    have hsfactor : s <:+: D := isInfix_of_literal_interval_containment
      A L s (c ++ R) [] D X hsword (by simpa only [List.nil_append] using hA)
      (Nat.zero_le _) (by simpa only [List.length_nil, Nat.zero_add] using hsEnd)
    have hsbound := hfree s ⟨c, hU.symm⟩ hsfactor
    have hcLo : c.length < 16 * d := by
      rw [min_eq_left hend, max_eq_right hstart, hU, hM, List.length_append,
        List.length_append, ← Nat.add_assoc, Nat.add_sub_cancel_left] at hoverlap
      exact hoverlap
    rw [hU, List.length_append]
    exact hcombine _ _ hsbound hcLo

variable {m n r : ℕ}
variable {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
  FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}

/-- A maximal occurrence meeting a 15-free prefix has no earlier maximal
mark of length at least 31 periods. The ordering uses the original source
coordinates and permits the two occurrences to overlap. -/
theorem free_prefix_length_le_start_of_earlier_rank_mark
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    (hprev : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (D X L u R M v S : List (Fin m × Bool))
    (hA : A.toWord = D ++ X)
    (hfree : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n r →
      ¬(List.replicate 15 a.toWord).flatten <:+: D)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v S) (hstart : L.length < M.length)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hlong : 31 * a.toWord.length ≤ u.length) : D.length ≤ M.length := by
  have hne : ¬(L = M ∧ u = v ∧ R = S) := fun h => (ne_of_lt hstart) (congrArg List.length h.1)
  have hend : L.length + u.length < M.length + v.length :=
    lt_of_not_ge fun hle => hne (huMax.eq_of_interval_containment A L u R M v S hvMax hstart.le hle)
  have hoverlap := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    A L u R M v S huMax hvMax hne a b ha hb K J hu hv).1
  have hwu := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
  have hwv := ((isMaximalRankOccurrence_iff n r A M v S).mp hvMax).2.1
  apply le_of_not_gt
  intro hcap
  exact (not_lt_of_ge hlong)
    (earlier_interval_length_lt_of_start_in_free_prefix A.toWord D X L u R M v S
      a.toWord.length hA hwu hwv hstart.le hend.le hcap.le
      (fun s hsu hsD => rank_fractional_infix_length_lt_of_rank_power_free
        m n hm hn hbound r hr hprev a ha 15 K D s hfree hsD (hsu.trans hu).isInfix) hoverlap)

/-- A maximal occurrence meeting a 15-free suffix has no later maximal
mark of length at least 31 periods. -/
theorem end_le_free_suffix_start_of_later_rank_mark
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    (hprev : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (X E L u R M v S : List (Fin m × Bool))
    (hA : A.toWord = X ++ E)
    (hfree : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n r →
      ¬(List.replicate 15 a.toWord).flatten <:+: E)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v S) (hstart : L.length < M.length)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hlong : 31 * b.toWord.length ≤ v.length) : L.length + u.length ≤ X.length := by
  have hne : ¬(L = M ∧ u = v ∧ R = S) := fun h => (ne_of_lt hstart) (congrArg List.length h.1)
  have hend : L.length + u.length < M.length + v.length :=
    lt_of_not_ge fun hle => hne (huMax.eq_of_interval_containment A L u R M v S hvMax hstart.le hle)
  have hwu := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
  have hwv := ((isMaximalRankOccurrence_iff n r A M v S).mp hvMax).2.1
  have htotal := congrArg List.length (hwv.symm.trans hwu)
  simp only [List.length_append] at htotal
  have hrevStart : S.length < R.length := by
    apply lt_of_not_ge
    intro hle
    exact (ne_of_lt (Nat.add_lt_add_of_lt_of_le hend hle)) htotal.symm
  have hnpos : 0 < n := (Nat.succ_pos 490).trans_le hbound
  have hfreeInv : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate 15 c.toWord).flatten <:+: FreeGroup.invRev E := by
    intro c hc hfactor
    have hinv : c⁻¹ ^ n ∈ relators n r := by
      simpa only [inv_pow] using relators_inv_of_core n r hnpos hr hprev (c ^ n) hc
    exact hfree c⁻¹ hinv (by
      simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
        using invRev_isInfix hfactor)
  obtain ⟨a', K', ha', _, hInvU⟩ :=
    exists_inverse_rank_fractional_prefix m n hm hn hbound r hr hprev a ha u K hu
  obtain ⟨b', J', hb', hblen, hInvV⟩ :=
    exists_inverse_rank_fractional_prefix m n hm hn hbound r hr hprev b hb v J hv
  have hAinv : (A⁻¹).toWord = FreeGroup.invRev E ++ FreeGroup.invRev X := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using congrArg FreeGroup.invRev hA
  have hE : E.length ≤ R.length := by
    simpa only [FreeGroup.invRev_length] using
      (free_prefix_length_le_start_of_earlier_rank_mark hm hn hbound hr hprev A⁻¹
        (FreeGroup.invRev E) (FreeGroup.invRev X)
        (FreeGroup.invRev S) (FreeGroup.invRev v) (FreeGroup.invRev M)
        (FreeGroup.invRev R) (FreeGroup.invRev u) (FreeGroup.invRev L)
        hAinv hfreeInv (hvMax.inv m n hm hn hbound r hprev) (huMax.inv m n hm hn hbound r hprev)
        (by simpa only [FreeGroup.invRev_length] using hrevStart)
        b' a' hb' ha' J' K' hInvV hInvU
        (by simpa only [FreeGroup.invRev_length, hblen] using hlong))
  have hlen := congrArg List.length (hwu.symm.trans hA)
  simp only [List.length_append] at hlen
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hE _).trans_eq hlen)

/-- If a marked body starts after the first free cap and ends before the
last free cap, all of it is a positioned factor of the periodic middle. -/
theorem rank_mark_middle_length_lt
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    (hprev : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (D mid E L u R : List (Fin m × Bool))
    (hA : A.toWord = D ++ mid ++ E)
    (hfree : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n r →
      ¬(List.replicate 165 a.toWord).flatten <:+: mid)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hstart : D.length ≤ L.length)
    (hend : L.length + u.length ≤ D.length + mid.length)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten) :
    u.length < 165 * a.toWord.length := by
  have hwu := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
  exact rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound r hr hprev
    a ha 165 K mid u hfree (isInfix_of_literal_interval_containment A.toWord L u R D mid E
      hwu hA hstart hend) hu.isInfix

end BurnsideX.Proof
