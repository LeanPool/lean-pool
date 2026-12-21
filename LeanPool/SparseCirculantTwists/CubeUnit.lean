/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.CubeSlice

/-! At equality, every slice has the same size. Moving a window by one
forces the far endpoint to be attained, yielding an explicit inverse. -/

@[expose] public section

namespace Twist.Slice
open Lower Finset

theorem saturated_unit {n : ℕ} [NeZero n] {h : ℕ} (hn : n + 1 = 4 * h)
    (s : Finset (ZMod n)) (hs : Fits s univ) (hc : 3 * n = 2 * 4 ^ s.card + 1)
    (a : ZMod n) (ha : a ∈ s) : IsUnit a := by
  have hn0 := NeZero.pos n
  have hh : n / 4 + 1 = h := by omega
  have he : Fits (insert a (s.erase a)) univ := by rwa [insert_erase ha]
  have hc' : 3 * n = 2 * (4 ^ (s.erase a).card * 4) + 1 := by
    have hc₁ : s.card = (s.erase a).card + 1 := (card_erase_add_one ha).symm
    rwa [hc₁, pow_succ] at hc
  have hle (x : ZMod n) : (sliceAt univ a x).card ≤ h := by
    have := strict_packing (inherited he x)
    omega
  have heq (x : ZMod n) : (sliceAt univ a x).card = h := by
    refine (hle x).eq_or_lt.resolve_right fun hlt => ?_
    have hsum : (∑ y, (sliceAt univ a y).card) < ∑ _y : ZMod n, h :=
      sum_lt_sum (fun y _ => hle y) ⟨x, mem_univ _, hlt⟩
    simp only [size_sum, hh, sum_const, smul_eq_mul, lt_self_iff_false] at hsum
  have hadd (p : ZMod n) (hp : p ∈ sliceAt univ a (-1)) :
      (p * a).val = (-1 + p * a).val + 1 := by
    have hv := (mem_filter.mp hp).2
    have ht : (-1 + p * a).val + 1 < n := by omega
    have heq' := ZMod.val_natCast_of_lt ht
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, neg_add_cancel_comm] at heq'
    exact heq'
  have hex : ∃ p : ZMod n, (p * a).val = h := by
    by_contra! hmiss
    have hsub : sliceAt univ a (-1) ⊂ sliceAt univ a 0 := by
      constructor
      · intro p hp
        have hlt := (mem_filter.mp hp).2
        have hstep := hadd p hp
        have := hmiss p
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [zero_add]
        omega
      · intro hsub
        have hzero : (0 : ZMod n) ∈ sliceAt univ a 0 := by simp [sliceAt]
        have hstep := hadd 0 (hsub hzero)
        simp at hstep
    have bad := card_lt_card hsub
    rw [heq, heq] at bad
    exact (lt_irrefl h) bad
  obtain ⟨p, hp⟩ := hex
  have hpa : p * a = (h : ZMod n) := by rw [← hp, ZMod.natCast_zmod_val]
  refine isUnit_iff_exists_inv.mpr ⟨4 * p, ?_⟩
  rw [mul_comm a]
  rw [mul_assoc, hpa]
  have hcast := congrArg (fun k : ℕ => (k : ZMod n)) hn.symm
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
    zero_add] using hcast

end Twist.Slice
