/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.TraceTransport

/-! # The unchanged endpoint of a long boundary trace -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Extending the same long prefix trace in a changed right context leaves
its left endpoint unchanged. Otherwise gluing the new left part to the old
occurrence would contradict the old occurrence's maximality. -/
theorem IsMaximalRankOccurrence.left_eq_of_shared_long_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L x y R T M v S : List (Fin m × Bool))
    (hmaxA : IsMaximalRankOccurrence n r A L (x ++ y) R)
    (hwordB : B.toWord = L ++ x ++ T)
    (hmaxB : IsMaximalRankOccurrence n r B M v S)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : x ++ y <+: (List.replicate K a.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ x.length)
    (hstart : M.length ≤ L.length)
    (hend : L.length + x.length ≤ M.length + v.length) : M = L := by
  have hAword := ((isMaximalRankOccurrence_iff n r A L (x ++ y) R).mp hmaxA).2.1
  have hBword := ((isMaximalRankOccurrence_iff n r B M v S).mp hmaxB).2.1
  obtain ⟨s, t, hL, _, hV⟩ := exists_pieces_of_literal_interval_containment
    B.toWord L x T M v S hwordB hBword hstart hend
  have hx : x <+: (List.replicate K a.toWord).flatten := (List.prefix_append x y).trans hu
  have hxv : x <:+: v := ⟨s, t, hV.symm⟩
  obtain ⟨b, J, hb, hv, hblen⟩ := hmaxB.exists_period_length_eq_of_long_infix
    m n hm hn hbound r hprev B M v S a ha x K hx hlong hxv
  have hp : s ++ x <+: (List.replicate J b.toWord).flatten :=
    (show s ++ x <+: v from ⟨t, hV.symm⟩).trans hv
  have hfirst := (hasPeriod_flatten_replicate b.toWord J).infix hp.isInfix
  have hsecond : List.HasPeriod (x ++ y) b.toWord.length := by
    simpa only [hblen] using (hasPeriod_flatten_replicate a.toWord K).infix hu.isInfix
  have hall := hasPeriod_append_of_overlap s x y b.toWord.length hfirst hsecond (by
    rw [hblen]
    omega)
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hJ : 1 ≤ J := by
    have hsize := hp.length_le
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsize
    by_contra hz
    have hzero : J = 0 := by omega
    rw [hzero, zero_mul] at hsize
    omega
  have hbbase : b.toWord <+: (List.replicate J b.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using flatten_replicate_prefix
        b.toWord hJ
  have hbprefix : b.toWord <+: s ++ x := List.prefix_of_prefix_length_le hbbase hp (by
    rw [hblen]
    simp only [List.length_append]
    omega)
  obtain ⟨N, hfull⟩ := exists_replicate_prefix_of_hasPeriod b.toWord (s ++ x ++ y)
    (List.length_pos_iff.mp (by rw [hblen]; exact hapos))
    (hbprefix.trans (List.prefix_append _ _)) hall
  have hcandidate : A.toWord = M ++ (s ++ x ++ y) ++ R := by
    rw [hAword, hL]
    simp only [List.append_assoc]
  have hLlen := congrArg List.length hL
  simp only [List.length_append] at hLlen
  have hbound' := ((isMaximalRankOccurrence_iff n r A L (x ++ y) R).mp hmaxA).2.2.2
    M (s ++ x ++ y) R hcandidate ⟨b, N, hb, hfull⟩ hstart (by
      simp only [List.length_append]
      omega)
  have hs : s = [] := List.length_eq_zero_iff.mp (by
    simp only [List.length_append] at hbound'
    omega)
  simpa only [hs, List.append_nil] using hL.symm

end BurnsideX.Proof
