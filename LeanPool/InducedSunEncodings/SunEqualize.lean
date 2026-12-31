/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunFormula
public import LeanPool.InducedSunEncodings.SunLength

/-!
# Two tautological clauses with constant combined endpoint count

For each signed triple (a,b,c) append (a,¬b,¬a) and (a,¬a,¬c).
The three blocks use the same assignment type. Every original row
retains its index value and order. No distinctness hypothesis is needed
on the literal occurrences, their variables or their signs.

The final identity counts selected endpoints in the actual three lists
of nine ban records. The local arithmetic works for every assignment.
Only models are claimed to give compatible choices.
-/

@[expose] public section
namespace SunEqualize
open SunFormula SunLength

variable {q r : Nat}

/-- The literal on the same variable with the opposite required Boolean value. -/
def flipLiteral (x : Literal q) : Literal q := ⟨x.idx, !x.value⟩

/-- The ordered clause with literals x, y and z in positions zero, one and two. -/
def triple (x y z : Literal q) : Clause q :=
  fun i => if i = 0 then x else if i = 1 then y else z

/-- The triple formed from the first literal, the negated second and the negated first. -/
def T (c : Clause q) : Clause q := triple (c 0) (flipLiteral (c 1)) (flipLiteral (c 0))
/-- The triple formed from the first literal, the negated first and the negated third. -/
def U (c : Clause q) : Clause q := triple (c 0) (flipLiteral (c 0)) (flipLiteral (c 2))

theorem T_true (a : Assignment q) (c : Clause q) : ∃ i, TrueAt a (T c) i := by
  by_cases h : TrueAt a c 0
  · exact ⟨0, h⟩
  · exact ⟨2, (by decide : ∀ x y : Bool, x ≠ y → x = (!y)) (a (c 0).idx) (c 0).value h⟩

theorem U_true (a : Assignment q) (c : Clause q) : ∃ i, TrueAt a (U c) i := by
  by_cases h : TrueAt a c 0
  · exact ⟨0, h⟩
  · exact ⟨1, (by decide : ∀ x y : Bool, x ≠ y → x = (!y)) (a (c 0).idx) (c 0).value h⟩

/-! ## The three consecutive blocks, including the empty case -/

/-- The index of original clause j in the first block of the padded formula. -/
def origIndex (j : Fin r) : Fin (3 * r) := ⟨j.val, by omega⟩
/-- The index r + j of the tautology T for clause j in the second block. -/
def tIndex (j : Fin r) : Fin (3 * r) := ⟨r + j.val, by omega⟩
/-- The index 2 * r + j of the tautology U for clause j in the third block. -/
def uIndex (j : Fin r) : Fin (3 * r) := ⟨2 * r + j.val, by omega⟩

/-- The clauses of F followed by their T and U blocks, each in the original row order. -/
def padded (F : Formula q r) : Formula q (3 * r) :=
  fun i =>
    if h : i.val < r then F ⟨i.val, h⟩
    else if k : i.val < 2 * r then T (F ⟨i.val - r, by omega⟩)
    else U (F ⟨i.val - 2 * r, by omega⟩)

theorem padded_orig (F : Formula q r) (j : Fin r) : padded F (origIndex j) = F j := by
  have h : (origIndex j).val < r := j.isLt
  rw [padded, dite_eq_left h] <;> rfl

theorem padded_t (F : Formula q r) (j : Fin r) : padded F (tIndex j) = T (F j) := by
  have h : ¬ (tIndex j).val < r := by change ¬ r + j.val < r; omega
  have k : (tIndex j).val < 2 * r := by change r + j.val < 2 * r; omega
  have e : (⟨(tIndex j).val - r, by omega⟩ : Fin r) = j := by
    apply Fin.ext
    change r + j.val - r = j.val
    omega
  rw [padded, dite_eq_right h, dite_eq_left k, e]

theorem padded_u (F : Formula q r) (j : Fin r) : padded F (uIndex j) = U (F j) := by
  have h : ¬ (uIndex j).val < r := by change ¬ 2 * r + j.val < r; omega
  have k : ¬ (uIndex j).val < 2 * r := by change ¬ 2 * r + j.val < 2 * r; omega
  have e : (⟨(uIndex j).val - 2 * r, by omega⟩ : Fin r) = j := by
    apply Fin.ext
    change 2 * r + j.val - 2 * r = j.val
    omega
  rw [padded, dite_eq_right h, dite_eq_right k, e]

theorem index_cases (i : Fin (3 * r)) :
    (∃ j : Fin r, i = origIndex j) ∨ (∃ j : Fin r, i = tIndex j) ∨
    (∃ j : Fin r, i = uIndex j) := by
  by_cases h : i.val < r
  · exact Or.inl ⟨⟨i.val, h⟩, rfl⟩
  by_cases k : i.val < 2 * r
  · refine Or.inr (Or.inl ⟨⟨i.val - r, by omega⟩, ?_⟩)
    apply Fin.ext
    change i.val = r + (i.val - r)
    omega
  · refine Or.inr (Or.inr ⟨⟨i.val - 2 * r, by omega⟩, ?_⟩)
    apply Fin.ext
    change i.val = 2 * r + (i.val - 2 * r)
    omega

theorem satisfies_iff (F : Formula q r) (a : Assignment q) :
    Satisfies (padded F) a ↔ Satisfies F a := by
  constructor
  · intro hs j
    have h := hs (origIndex j)
    rw [padded_orig] at h
    exact h
  · intro hs i
    rcases index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [padded_orig]
      exact hs j
    · rw [padded_t]
      exact T_true a (F j)
    · rw [padded_u]
      exact U_true a (F j)

theorem same_models (F : Formula q r) : Satisfies (padded F) = Satisfies F :=
  funext fun a => propext (satisfies_iff F a)

theorem canonical_orig (F : Formula q r) (a : Assignment q) (j : Fin r) :
    canonical (padded F) a (origIndex j) = canonical F a j := by
  change firstTrue a (padded F (origIndex j)) = firstTrue a (F j)
  rw [padded_orig]

/-- There is no multiplicity from choosing a true literal in an added clause. -/
theorem compatible_padded_iff (F : Formula q r) (a : Assignment q) (p : Picks (3 * r)) :
    Compatible (padded F) a p ↔ Satisfies F a ∧ p = canonical (padded F) a := by
  rw [compatible_iff, satisfies_iff]

/-! ## The set of variables that occur is also unchanged -/

/-- Some literal position in some clause of F uses variable x. -/
def Occurs (F : Formula q r) (x : Fin q) : Prop := ∃ j i, (F j i).idx = x

theorem T_source (c : Clause q) (i : Pos) : ∃ k, (T c i).idx = (c k).idx := by
  rcases (by decide : ∀ p : Pos, p = 0 ∨ p = 1 ∨ p = 2) i with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

theorem U_source (c : Clause q) (i : Pos) : ∃ k, (U c i).idx = (c k).idx := by
  rcases (by decide : ∀ p : Pos, p = 0 ∨ p = 1 ∨ p = 2) i with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

theorem occurs_iff (F : Formula q r) (x : Fin q) : Occurs (padded F) x ↔ Occurs F x := by
  constructor
  · rintro ⟨i, p, hp⟩
    rcases index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [padded_orig] at hp
      exact ⟨j, p, hp⟩
    · rw [padded_t] at hp
      obtain ⟨k, hk⟩ := T_source (F j) p
      exact ⟨j, k, hk.symm.trans hp⟩
    · rw [padded_u] at hp
      obtain ⟨k, hk⟩ := U_source (F j) p
      exact ⟨j, k, hk.symm.trans hp⟩
  · rintro ⟨j, p, hp⟩
    exact ⟨origIndex j, p, by rw [padded_orig, hp]⟩

/-! ## Local costs from SunLength, including the all-false valuation -/

theorem neg_truth (a : Assignment q) (c : Clause q) (i : Pos) :
    decide (a (c i).idx = (!(c i).value)) = (!(truth a c i)) :=
  (by decide : ∀ x y : Bool, decide (x = (!y)) = (!(decide (x = y))))
    (a (c i).idx) (c i).value

theorem T_cost (a : Assignment q) (c : Clause q) :
    clauseCost a (T c) = cost (truth a c 0) (!(truth a c 1)) (!(truth a c 0)) := by
  change cost (truth a c 0) (decide (a (c 1).idx = (!(c 1).value)))
    (decide (a (c 0).idx = (!(c 0).value))) = _
  rw [neg_truth a c 1, neg_truth a c 0]

theorem U_cost (a : Assignment q) (c : Clause q) :
    clauseCost a (U c) = cost (truth a c 0) (!(truth a c 0)) (!(truth a c 2)) := by
  change cost (truth a c 0) (decide (a (c 0).idx = (!(c 0).value)))
    (decide (a (c 2).idx = (!(c 2).value))) = _
  rw [neg_truth a c 0, neg_truth a c 2]

theorem cost_table_three (x y z : Bool) :
    cost x y z + cost x (!y) (!x) + cost x (!x) (!z) = 20 := by
  cases x <;> cases y <;> cases z <;> rfl

theorem triple_cost (a : Assignment q) (c : Clause q) :
    clauseCost a c + clauseCost a (T c) + clauseCost a (U c) = 20 := by
  rw [T_cost, U_cost]
  exact cost_table_three (truth a c 0) (truth a c 1) (truth a c 2)

/-- The three summands use the same cost function as SunLength.length_local. -/
theorem padded_cost (F : Formula q r) (a : Assignment q) (j : Fin r) :
    clauseCost a (padded F (origIndex j)) + clauseCost a (padded F (tIndex j)) +
      clauseCost a (padded F (uIndex j)) = 20 := by
  rw [padded_orig, padded_t, padded_u]
  exact triple_cost a (F j)

/-- All 27 records are counted with multiplicity. For a model, this
is exactly the local contribution to SunLength.occurrences_by_row. -/
theorem grouped_contribution (F : Formula q r) (a : Assignment q) (j : Fin r) :
    tally (contribution (padded F) a) (clauseBans q (origIndex j)) +
    tally (contribution (padded F) a) (clauseBans q (tIndex j)) +
    tally (contribution (padded F) a) (clauseBans q (uIndex j)) = 20 := by
  rw [clause_contribution, clause_contribution, clause_contribution]
  exact padded_cost F a j

end SunEqualize
end
