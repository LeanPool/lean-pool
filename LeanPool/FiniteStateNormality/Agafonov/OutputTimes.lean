/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.StreamExistence

/-!
# Output Times
-/

@[expose] public section

namespace Agafonov.Selector
variable {α : Type u} {Q : Type v}

/-- One input symbol increases the selected length by at most one. -/
theorem select_prefix_length_succ_le (M : Selector α Q) (q : Q) (x : Nat → α) (n : Nat) :
    (M.select q (prefixList x (n + 1))).length ≤
      (M.select q (prefixList x n)).length + 1 := by
  rw [prefix_add, select_append, List.length_append]
  have h := M.select_length_le (M.run q (prefixList x n))
    (prefixList (fun i => x (n + i)) 1)
  simpa using Nat.add_le_add_left h (M.select q (prefixList x n)).length

/-- Every intermediate output length is attained at an input prefix. -/
theorem exists_prefix_output_length (M : Selector α Q) (q : Q) (x : Nat → α)
    (k n : Nat) (h : k ≤ (M.select q (prefixList x n)).length) :
    ∃ m, m ≤ n ∧ (M.select q (prefixList x m)).length = k := by
  induction n with
  | zero =>
    have hk : k = 0 := by simpa [select] using h
    exact ⟨0, Nat.le_refl 0, by simp [hk]⟩
  | succ n ih =>
    by_cases hn : k ≤ (M.select q (prefixList x n)).length
    · obtain ⟨m, hm, he⟩ := ih hn
      exact ⟨m, by omega, he⟩
    · have hj := M.select_prefix_length_succ_le q x n
      exact ⟨n + 1, Nat.le_refl _, by omega⟩

/-- Infinite output realizes every finite selected prefix length exactly. -/
theorem InfiniteOutput.exists_exact_length {M : Selector α Q} {x : Nat → α}
    (h : M.InfiniteOutput x) (k : Nat) :
    ∃ n, (M.select M.start (prefixList x n)).length = k := by
  obtain ⟨n, hn⟩ := h k
  obtain ⟨m, _, hm⟩ := M.exists_prefix_output_length M.start x k n hn
  exact ⟨m, hm⟩

end Agafonov.Selector
