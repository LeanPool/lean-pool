/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicPrefixes
public import LeanPool.BurnsideX.ART.Word.Inverse

/-!
# Exact length and inverse-period prefix of a short complement

These statements use only existing free groups and literal words. Maximality,
canonical forms, and deferred paper predicates are unnecessary.
-/

@[expose] public section

namespace ART

/-- A prefix of one cyclically reduced relator has a complementary suffix,
whose inverse reversal is exactly the reduced word of the group complement.
This is the generic suffix algebra used in the maximal-complement proof. -/
theorem exists_complement_suffix {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (n : ℕ) (u : List (α × Bool))
    (hprefix : u <+: (List.replicate n a.toWord).flatten)
    (v : FreeGroup α) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    ∃ w : List (α × Bool), u ++ w = (List.replicate n a.toWord).flatten ∧
      v.toWord = FreeGroup.invRev w := by
  obtain ⟨w, hw⟩ := hprefix
  have hwred : FreeGroup.IsReduced w := by
    apply (hacyc.flatten_replicate n).isReduced.infix
    exact ⟨u, [], by simpa only [List.append_nil] using hw⟩
  have hpow : a ^ n = FreeGroup.mk u * FreeGroup.mk w := by
    rw [FreeGroup.mul_mk, hw, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  refine ⟨w, hw, ?_⟩
  rw [hv, hpow, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
    FreeGroup.toWord_inv, FreeGroup.toWord_mk, hwred.reduce_eq]

/-- If a fractional prefix has at most n periods, its complement begins a
power of the inverse period and its length is exactly the remaining length. -/
theorem complement_prefix_and_length {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (n : ℕ) (u : List (α × Bool)) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlen : u.length ≤ n * a.toWord.length)
    (v : FreeGroup α) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    v.toWord <+: (List.replicate n a⁻¹.toWord).flatten ∧
      u.length + v.toWord.length = n * a.toWord.length := by
  have hprefix := prefix_replicate_of_prefix_length_le a.toWord u K n hu hlen
  obtain ⟨w, hw, hvword⟩ := exists_complement_suffix a hacyc n u hprefix v hv
  constructor
  · have hwsuffix : w <:+ (List.replicate n a.toWord).flatten := ⟨u, hw⟩
    have hinv := invRev_isSuffix hwsuffix
    simpa only [hvword, FreeGroup.toWord_inv, invRev_flatten_replicate] using hinv
  · rw [hvword, FreeGroup.invRev_length]
    have hlength := congrArg List.length hw
    simpa only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id] using hlength

/-- Appending the inverse of the chosen period remainder to the literal
complement restores exactly n−k whole inverse periods. No free reduction is
implicit in this list equality, including the k=n endpoint. -/
theorem complement_word_append_inverse_remainder {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (n k : ℕ) (hkn : k ≤ n) (b u : List (α × Bool)) (hb : b <+: a.toWord)
    (hu : u = (List.replicate k a.toWord).flatten ++ b)
    (hlen : u.length ≤ n * a.toWord.length)
    (v : FreeGroup α) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    v.toWord ++ FreeGroup.invRev b = (List.replicate (n - k) a⁻¹.toWord).flatten := by
  have hprefix : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hu, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have hprefixn := prefix_replicate_of_prefix_length_le a.toWord u (k + 1) n hprefix hlen
  obtain ⟨w, hw, hvword⟩ := exists_complement_suffix a hacyc n u hprefixn v hv
  have hsplit : (List.replicate n a.toWord).flatten =
      (List.replicate k a.toWord).flatten ++ (List.replicate (n - k) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hkn]
  have hremain : b ++ w = (List.replicate (n - k) a.toWord).flatten := by
    apply List.append_cancel_left (as := (List.replicate k a.toWord).flatten)
    calc
      (List.replicate k a.toWord).flatten ++ (b ++ w) = u ++ w := by
        rw [hu, List.append_assoc]
      _ = (List.replicate n a.toWord).flatten := hw
      _ = (List.replicate k a.toWord).flatten ++
          (List.replicate (n - k) a.toWord).flatten := hsplit
  have hinv := congrArg FreeGroup.invRev hremain
  simpa only [hvword, FreeGroup.invRev_append, invRev_flatten_replicate,
    FreeGroup.toWord_inv] using hinv

/-- The paper's interior Type-2 input range leaves a nonempty complement of
at least thirty periods and at most n−15 periods. Nonemptiness of the period
is explicit, and follows from a relator root in the application. -/
theorem complement_bounds_of_type_two_range {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hane : a.toWord ≠ []) (n : ℕ) (u : List (α × Bool)) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 15 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 30) * a.toWord.length)
    (v : FreeGroup α) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    v.toWord <+: (List.replicate n a⁻¹.toWord).flatten ∧
      u.length + v.toWord.length = n * a.toWord.length ∧
      30 * a.toWord.length ≤ v.toWord.length ∧
      v.toWord.length ≤ (n - 15) * a.toWord.length ∧ v ≠ 1 := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr hane
  have hn30 : 30 ≤ n := by
    by_contra hsmall
    have hz : n - 30 = 0 := by omega
    rw [hz, zero_mul] at hhi
    have hmul : 0 < 15 * a.toWord.length := Nat.mul_pos (by omega) hapos
    omega
  have hlen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 30))
  obtain ⟨hpref, hsum⟩ := complement_prefix_and_length a hacyc n u K hu hlen v hv
  have hn30mul : (n - 30) * a.toWord.length + 30 * a.toWord.length = n * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hn30]
  have hn15mul : (n - 15) * a.toWord.length + 15 * a.toWord.length = n * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 15 ≤ n)]
  have hvlo : 30 * a.toWord.length ≤ v.toWord.length := by omega
  have hvhi : v.toWord.length ≤ (n - 15) * a.toWord.length := by omega
  refine ⟨hpref, hsum, hvlo, hvhi, ?_⟩
  intro hvone
  rw [hvone, FreeGroup.toWord_one, List.length_nil] at hvlo
  have hmul : 0 < 30 * a.toWord.length := Nat.mul_pos (by omega) hapos
  omega

end ART
