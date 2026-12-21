/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Search

/-! # The rational inequality established by the cubic search -/

public section
namespace LiebAll.Rank
open Finset

theorem cubic_full_bound {S : Finset ℕ} {q r D u v : ℕ}
    (hc : cubicFull q r D u v = true) (hr : 0 < r) (hD : 0 < D)
    (hi : S.card = q) (hb : ∀ x ∈ S, q - r ≤ x ∧ x ≤ 2 * q - 2) :
    let H := (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q -
      (∏ x ∈ S, (x : ℚ)) / down q q
    0 ≤ H ∨ ∃ m a b : ℕ, Tips (2*q-2) m a b S ∧
      cost q u v (poly q S) / D ≤ H +
        ((reward q u v m a b : ℚ) / 2 *
          ∏ x ∈ S, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) / D := by
  dsimp only
  have hu := up_pos hr q
  have hd := down_pos (le_refl q)
  have h := search_sound (by omega : 0 < r+q) hi hb
    (T := ∅) (m := 0) (a := 0) (b := 0) (j := Jet.unit) (D := D) (u := u) (v := v)
    (by simp) (by simp [Tips]) (by simpa [poly] using Jet.models_unit)
    (by simpa only [cubicFull, raw, low, num, den, prod_empty, mul_one] using hc)
  rw [empty_union] at h
  rcases h with h | ⟨m, a, b, j, hg, hj, h⟩
  · left
    rw [sub_nonneg, div_le_div_iff₀ hd hu]
    have h' := Nat.cast_le (α := ℚ) |>.mpr h
    unfold low raw at h'
    push_cast at h'
    simpa only [Nat.cast_add, mul_comm] using h'
  · right
    refine ⟨m,a,b,hg,?_⟩
    have hv : 0 < ∏ x ∈ S, ((2*q-2+1-x : ℕ) : ℚ) := by
      refine prod_pos fun x hx => Nat.cast_pos.mpr ?_
      have := (hb x hx).2
      omega
    have h' := Nat.cast_le (α := ℚ) |>.mpr h
    unfold low raw num den at h'
    push_cast at h'
    have he : cost q u v (poly q S) ≤ ((j.price q u v).toNat : ℚ) := by
      rw [cost, ← hj.price]
      exact_mod_cast Int.self_le_toNat _
    apply le_trans (div_le_div_of_nonneg_right he (Nat.cast_nonneg _))
    rw [prod_div_distrib]
    simp only [Nat.cast_add]
    field_simp
    linarith only [h']

end LiebAll.Rank
