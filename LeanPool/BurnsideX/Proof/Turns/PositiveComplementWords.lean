/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Unchanged
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # The literal positive complement and its unchanged endpoint phases -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem positive_complement_word_prefix_and_deletion {m : ℕ}
    (a : FreeGroup (Fin m)) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hane : a.toWord ≠ []) (n K : ℕ) (u : List (Fin m × Bool))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlen : n * a.toWord.length ≤ u.length)
    (v : FreeGroup (Fin m)) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    ∃ J : ℕ, v.toWord <+: (List.replicate J a.toWord).flatten ∧
      u = (List.replicate n a.toWord).flatten ++ v.toWord ∧ v.toWord <+: u := by
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ :=
    PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  have hulen := congrArg List.length hdecomp
  rw [List.length_append, PowerRemainder.length_flatten_replicate] at hulen
  have hkn : n ≤ k := by
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ n by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hrawpre : (List.replicate (k - n) a.toWord).flatten ++ b <+:
      (List.replicate (k - n + 1) a.toWord).flatten := by
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have hrawred : FreeGroup.IsReduced ((List.replicate (k - n) a.toWord).flatten ++ b) :=
    (hacyc.flatten_replicate (k - n + 1)).isReduced.infix hrawpre.isInfix
  have hrawgroup : FreeGroup.mk ((List.replicate (k - n) a.toWord).flatten ++ b) =
      a ^ (k - n) * FreeGroup.mk b := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hvgroup : v = a ^ (k - n) * FreeGroup.mk b :=
    hv.trans (complement_eq_power_sub_mul_remainder a n k hkn u b hdecomp)
  have hvword : v.toWord = (List.replicate (k - n) a.toWord).flatten ++ b := by
    rw [hvgroup, ← hrawgroup, FreeGroup.toWord_mk, hrawred.reduce_eq]
  have hdelete : u = (List.replicate n a.toWord).flatten ++ v.toWord := by
    rw [hvword, hdecomp, ← List.append_assoc, ← List.flatten_append, ← List.replicate_add,
      show n + (k - n) = k by omega]
  have hvpre : v.toWord <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hvword]
    exact hrawpre.trans (flatten_replicate_prefix a.toWord (by omega))
  have hupre : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hdecomp, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have hvlen : v.toWord.length ≤ u.length := by
    rw [hdelete, List.length_append]
    omega
  exact ⟨k + 1, hvpre, hdelete, List.prefix_of_prefix_length_le hvpre hupre hvlen⟩

end BurnsideX.Proof
