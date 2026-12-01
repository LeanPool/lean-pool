/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Basic

/-!
# Proper remainders of literal fractional powers

The remainder convention uses a proper prefix of the period,
with the empty prefix allowed. The quotient and remainder below are existing
natural-number operations; no fractional-power predicate is defined here.
-/

@[expose] public section

namespace ART.PowerRemainder

/-- The length of a literal repeated word. -/
theorem length_flatten_replicate {α : Type*} (a : List α) (k : ℕ) :
    (List.replicate k a).flatten.length = k * a.length := by
  induction k with
  | zero => simp only [List.replicate_zero, List.flatten_nil, List.length_nil, Nat.zero_mul]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    omega

/-- A prefix of a power of a nonempty word has a decomposition into whole
periods followed by a proper prefix of one period. -/
theorem exists_of_prefix_power {α : Type*} (a u : List α) (ha : a ≠ []) (K : ℕ)
    (hu : u <+: (List.replicate K a).flatten) :
    ∃ k : ℕ, ∃ b : List α, b <+: a ∧ b.length < a.length ∧
      u = (List.replicate k a).flatten ++ b := by
  induction K generalizing u with
  | zero =>
    have huempty : u = [] := by simpa only [List.replicate_zero, List.flatten_nil,
      List.prefix_nil] using hu
    subst u
    exact ⟨0, [], List.nil_prefix, List.length_pos_iff.mpr ha, rfl⟩
  | succ K ih =>
    have hfirst : a <+: (List.replicate (K + 1) a).flatten := by
      refine ⟨(List.replicate K a).flatten, ?_⟩
      rw [List.replicate_succ, List.flatten_cons]
    by_cases hshort : u.length < a.length
    · exact ⟨0, u, List.prefix_of_prefix_length_le hu hfirst (by omega), hshort, rfl⟩
    · have hau : a <+: u := List.prefix_of_prefix_length_le hfirst hu (by omega)
      obtain ⟨v, hav⟩ := hau
      have hv : v <+: (List.replicate K a).flatten := by
        rw [← hav, List.replicate_succ, List.flatten_cons,
          List.prefix_append_right_inj] at hu
        exact hu
      obtain ⟨k, b, hba, hblen, hword⟩ := ih v hv
      refine ⟨k + 1, b, hba, hblen, ?_⟩
      rw [← hav, hword, List.replicate_succ, List.flatten_cons, List.append_assoc]

/-- The whole-period count is forced by the length quotient when the remaining
prefix is proper. -/
theorem quotient_eq_of_decomposition {α : Type*} (a u b : List α) (ha : a ≠ [])
    (k : ℕ) (hb : b.length < a.length)
    (hword : u = (List.replicate k a).flatten ++ b) : u.length / a.length = k := by
  have hpos : 0 < a.length := List.length_pos_iff.mpr ha
  rw [hword, List.length_append, length_flatten_replicate, Nat.add_comm,
    Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, Nat.zero_add]

end ART.PowerRemainder
