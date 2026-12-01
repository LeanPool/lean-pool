/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodCuts
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # A short periodic factor at its actual cut in four original copies -/

@[expose] public section

namespace ART

/-- Keep the supplied source cut: its prefix is q whole copies and one
proper prefix p of the period. A factor of length at most k periods then
occurs after p in k+1 original copies, with that SAME phase. -/
theorem exists_positioned_factor_in_successor_periods {α : Type*}
    (a P u S : List α) (N k : ℕ) (ha : a ≠ [])
    (hword : (List.replicate N a).flatten = P ++ u ++ S)
    (hshort : u.length ≤ k * a.length) :
    ∃ q : ℕ, ∃ p V : List α, p <+: a ∧ p.length < a.length ∧
      P = (List.replicate q a).flatten ++ p ∧
      (List.replicate (k + 1) a).flatten = p ++ u ++ V := by
  have hP : P <+: (List.replicate N a).flatten :=
    ⟨u ++ S, by simpa only [List.append_assoc] using hword.symm⟩
  obtain ⟨q, p, hp, hpshort, hPword⟩ := PowerRemainder.exists_of_prefix_power a P ha N hP
  obtain ⟨r, hroot⟩ := hp
  have hmod : P.length % a.length = p.length := by
    rw [hPword, List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mod]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
      Nat.mod_eq_of_lt hpshort]
  have hrotate : a.rotate P.length = r ++ p := by
    rw [← List.rotate_mod a P.length, hmod, ← hroot, List.rotate_append_length_eq]
  have hu : u <+: (List.replicate N (r ++ p)).flatten := by
    rw [← hrotate]
    exact prefix_rotated_period_after_cut a P u N ⟨S, hword.symm⟩
  have hlength : (r ++ p).length = a.length := by
    rw [← hroot, List.length_append, List.length_append, Nat.add_comm]
  have huk : u <+: (List.replicate k (r ++ p)).flatten := by
    apply List.prefix_of_prefix_length_le
      (hu.trans (flatten_replicate_prefix _ (show N ≤ N + k by omega)))
      (flatten_replicate_prefix _ (show k ≤ N + k by omega))
    simpa only [PowerRemainder.length_flatten_replicate, hlength] using hshort
  obtain ⟨V, hV⟩ := huk
  refine ⟨q, p, V ++ r, ⟨r, hroot⟩, hpshort, hPword, ?_⟩
  calc
    (List.replicate (k + 1) a).flatten = p ++ (List.replicate k (r ++ p)).flatten ++ r := by
      rw [append_flatten_replicate_swap, List.append_assoc, hroot,
        List.replicate_succ', List.flatten_append, List.flatten_singleton]
    _ = p ++ u ++ (V ++ r) := by
      rw [← hV]
      simp only [List.append_assoc]

/-- The four-copy instance retains the supplied actual cut, rather than
choosing an arbitrary occurrence of the same literal factor. -/
theorem exists_positioned_factor_in_four_periods {α : Type*}
    (a P u S : List α) (N : ℕ) (ha : a ≠ [])
    (hword : (List.replicate N a).flatten = P ++ u ++ S)
    (hshort : u.length ≤ 3 * a.length) :
    ∃ q : ℕ, ∃ p V : List α, p <+: a ∧ p.length < a.length ∧
      P = (List.replicate q a).flatten ++ p ∧
      (List.replicate 4 a).flatten = p ++ u ++ V := by
  exact exists_positioned_factor_in_successor_periods a P u S N 3 ha hword hshort

end ART
