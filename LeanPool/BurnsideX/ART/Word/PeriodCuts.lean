/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.RotationPowers
public import LeanPool.BurnsideX.ART.Word.PowerRemainder
public import LeanPool.BurnsideX.ART.Group.Complements

/-! # The period and conjugation determined by an explicit cut -/

@[expose] public section

namespace ART

/-- A periodic prefix can be continued by a prefix of the period at its
actual endpoint. The whole concatenation retains the original phase. -/
theorem append_prefix_rotated_power_of_prefix_power {α : Type*}
    (a w z : List α) (ha : a ≠ []) (K J : ℕ)
    (hw : w <+: (List.replicate K a).flatten)
    (hz : z <+: (List.replicate J (a.rotate w.length)).flatten) :
    ∃ T : ℕ, w ++ z <+: (List.replicate T a).flatten := by
  obtain ⟨q, p, hp, hpshort, hwform⟩ := PowerRemainder.exists_of_prefix_power a w ha K hw
  obtain ⟨t, hcut⟩ := hp
  have hwlen : w.length = q * a.length + p.length := by
    rw [hwform, List.length_append, PowerRemainder.length_flatten_replicate]
  have hmod : w.length % a.length = p.length := by
    rw [hwlen, Nat.add_mod]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
      Nat.mod_eq_of_lt hpshort]
  have hrotate : a.rotate w.length = t ++ p := by
    rw [← List.rotate_mod a w.length, hmod, ← hcut, List.rotate_append_length_eq]
  have hpz : p ++ z <+: (List.replicate J a).flatten ++ p := by
    have h : p ++ z <+: p ++ (List.replicate J (t ++ p)).flatten :=
      (List.prefix_append_right_inj p).mpr (by simpa only [hrotate] using hz)
    rw [append_flatten_replicate_swap, hcut] at h
    exact h
  have htail : (List.replicate J a).flatten ++ p <+:
      (List.replicate (J + 1) a).flatten := by
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr ⟨t, hcut⟩
  refine ⟨q + (J + 1), ?_⟩
  rw [hwform, List.append_assoc, List.replicate_add, List.flatten_append]
  exact (List.prefix_append_right_inj _).mpr (hpz.trans htail)

/-- Removing an explicit prefix rotates the aligned period by that prefix's
length. The occurrence's position is retained, even when its word repeats. -/
theorem prefix_rotated_period_after_cut {α : Type*} (a L u : List α) (K : ℕ)
    (h : L ++ u <+: (List.replicate K a).flatten) :
    u <+: (List.replicate K (a.rotate L.length)).flatten := by
  have hdrop : u <+: ((List.replicate K a).flatten).drop L.length := by
    simpa only [List.drop_left] using h.drop L.length
  have hlen := h.length_le
  simp only [List.length_append] at hlen
  have hrotate : ((List.replicate K a).flatten).drop L.length <+:
      ((List.replicate K a).flatten).rotate L.length := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    exact List.prefix_append _ _
  have hresult := hdrop.trans hrotate
  simpa only [rotate_flatten_replicate] using hresult

/-- Conjugating by an actual periodic prefix gives the root rotated at
that precise cut, for every power. The root need not be cyclically reduced
for this group identity. -/
theorem conjugate_pow_by_periodic_prefix {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (ha : a.toWord ≠ []) (L : List (α × Bool)) (K : ℕ)
    (hL : L <+: (List.replicate K a.toWord).flatten) (N : ℕ) :
    (FreeGroup.mk L)⁻¹ * a ^ N * FreeGroup.mk L =
      (FreeGroup.mk (a.toWord.rotate L.length)) ^ N := by
  obtain ⟨k, p, hp, hpshort, hwordL⟩ := PowerRemainder.exists_of_prefix_power a.toWord L ha K hL
  obtain ⟨q, hcut⟩ := hp
  have hlen : L.length = k * a.toWord.length + p.length := by
    rw [hwordL, List.length_append, PowerRemainder.length_flatten_replicate]
  have hmod : L.length % a.toWord.length = p.length := by
    rw [hlen, Nat.add_mod]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
      Nat.mod_eq_of_lt hpshort]
  have hrotate : a.toWord.rotate L.length = q ++ p := by
    rw [← List.rotate_mod a.toWord L.length, hmod, ← hcut, List.rotate_append_length_eq]
  have hmkL : FreeGroup.mk L = a ^ k * FreeGroup.mk p := by
    rw [hwordL, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hasplit : a = FreeGroup.mk p * FreeGroup.mk q := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hcut.symm
  have hcycle : (a ^ k)⁻¹ * a ^ N * a ^ k = a ^ N := by
    rw [(Commute.pow_pow_self a k N).inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
  calc
    _ = (FreeGroup.mk p)⁻¹ * ((a ^ k)⁻¹ * a ^ N * a ^ k) * FreeGroup.mk p := by
      rw [hmkL, mul_inv_rev]
      simp only [mul_assoc]
    _ = (FreeGroup.mk p)⁻¹ * a ^ N * FreeGroup.mk p := by rw [hcycle]
    _ = (FreeGroup.mk q * FreeGroup.mk p) ^ N := by
      rw [hasplit]
      exact conjugate_split_period_pow _ _ _
    _ = _ := by rw [hrotate, ← FreeGroup.mul_mk]

end ART
