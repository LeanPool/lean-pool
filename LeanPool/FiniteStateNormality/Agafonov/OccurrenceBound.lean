/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.UniformSelectionWord

/-!
# Occurrence Bound
-/

@[expose] public section

namespace Agafonov
variable {α : Type u} [BEq α]

/-- Sliding occurrences wholly contained in a finite word, counted by start position. -/
def wordOccurrences (u : List α) : List α → Nat
  | [] => 0
  | a :: w => (if u.isPrefixOf (a :: w) then 1 else 0) + wordOccurrences u w

/-- Discarding an initial word can remove at most its length many starting positions. -/
theorem wordOccurrences_append_le (u v w : List α) :
    wordOccurrences u (v ++ w) ≤ v.length + wordOccurrences u w := by
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.cons_append, wordOccurrences, List.length_cons]
    split <;> omega

namespace Selector
variable {Q : Type v} [LawfulBEq α]

/-- A word forcing at least one selection charges at most its length many occurrences
per selected symbol. This is a finite counting bound, without a density assumption. -/
theorem wordOccurrences_le_length_mul_select (M : Selector α Q) (root : Q)
    (u : List α) (hu : 0 < u.length)
    (hforce : ∀ p, M.Reaches root p → 0 < (M.select p u).length)
    (p : Q) (hp : M.Reaches root p) (w : List α) :
    wordOccurrences u w ≤ u.length * (M.select p w).length := by
  have helper : ∀ n : Nat, ∀ w : List α, w.length = n → ∀ p,
      M.Reaches root p → wordOccurrences u w ≤ u.length * (M.select p w).length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw p hp
      cases w with
      | nil => simp [wordOccurrences, select]
      | cons a w =>
        by_cases hpre : u.isPrefixOf (a :: w) = true
        · obtain ⟨v, hv⟩ := List.isPrefixOf_iff_prefix.mp hpre
          have hvn : v.length < n := by
            have he := congrArg List.length hv
            simp only [List.length_append, List.length_cons] at he hw
            omega
          have hiv := ih v.length hvn v rfl (M.run p u) (hp.trans ⟨u, rfl⟩)
          have hpos := hforce p hp
          rw [← hv, select_append, List.length_append]
          calc
            wordOccurrences u (u ++ v) ≤ u.length + wordOccurrences u v :=
              wordOccurrences_append_le u u v
            _ ≤ u.length + u.length * (M.select (M.run p u) v).length :=
              Nat.add_le_add_left hiv _
            _ ≤ u.length * (M.select p u).length +
                u.length * (M.select (M.run p u) v).length := by
              apply Nat.add_le_add_right
              simpa only [Nat.mul_one] using Nat.mul_le_mul_left u.length hpos
            _ = u.length * ((M.select p u).length +
                (M.select (M.run p u) v).length) := (Nat.mul_add _ _ _).symm
        · have hwn : w.length < n := by simp only [List.length_cons] at hw; omega
          have hiw := ih w.length hwn w rfl (M.step p a)
            (hp.trans ⟨[a], rfl⟩)
          rw [wordOccurrences, ite_eq_right hpre, Nat.zero_add]
          have hlen : (M.select (M.step p a) w).length ≤ (M.select p (a :: w)).length := by
            cases hkeep : M.keep p <;> simp [select, hkeep]
          exact Nat.le_trans hiw (Nat.mul_le_mul_left u.length hlen)
  exact helper w.length w rfl p hp

end Selector
end Agafonov
