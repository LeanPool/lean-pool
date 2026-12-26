/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.BinaryTree
public import LeanPool.FactorComparisons.PhaseResidues

/-!
# Separating binary prefixes by divisibility

The starting addresses are binary 10 and 11 followed by `r + s` zeros. When `r ≥ t`, the
two factors are equal exactly when none of the cycle lengths divides `r + s`.
-/

@[expose] public section

namespace FactorBound.Binary

variable {t : ℕ} (p : Fin t → ℕ)

/-- The all-zero binary column. -/
def blank : Col 2 := (fun _ => 0, 0)

/-- The two leading columns and the prescribed number of blanks. -/
def input (r : ℕ) : List (Col 2) :=
  [(fun _ => 1, 0), (fun b => if b then 1 else 0, 1)] ++ List.replicate r blank

/-- The comparison of two adjacent blocks of length 2 to the power r. -/
def testAt (r : ℕ) : Query :=
  ⟨fun b => (if b then 3 else 2) * 2 ^ r, 2 ^ r⟩

lemma read_input (r : ℕ) : (input r).foldl extend initial = testAt r := by
  induction r with
  | zero =>
    simp only [input, List.replicate_zero, List.append_nil, List.foldl_cons, List.foldl_nil,
      initial, extend, testAt, pow_zero]
    congr 1
    funext b
    cases b <;> rfl
  | succ r ih =>
    rw [input, List.replicate_succ', ← List.append_assoc]
    rw [List.foldl_append]
    change extend ((input r).foldl extend initial) blank = _
    rw [ih]
    simp only [testAt, extend, blank, Fin.val_zero, Nat.add_zero, Nat.mul_assoc, pow_succ]

lemma accepts_iff (r s : ℕ) (hr : t ≤ r) :
    equalAt (seq p) ((input r ++ List.replicate s blank).foldl extend initial) ↔
    ∀ i, (r : ZMod (p i)) + (s : ZMod (p i)) ≠ 0 := by
  have e : input r ++ List.replicate s blank = input (r + s) := by
    rw [input, input, List.replicate_add, List.append_assoc]
  rw [e, read_input]
  simpa only [equalAt, testAt, Bool.false_eq_true, ite_false, ite_true, Nat.cast_add]
    using binary_test p (r + s) (by omega)

lemma nonzero_one (hp : ∀ i, 2 ≤ p i) (i : Fin t) : (1 : ZMod (p i)) ≠ 0 := by
  intro e
  have h : (↑(1 : ℕ) : ZMod (p i)) = ↑(0 : ℕ) := by simpa using e
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have := hp i
  exact Nat.one_ne_zero (hh.eq_of_lt_of_lt (by omega) (by omega))

lemma lanes (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    ∃ v : Phases p → List (Col 2),
      (∀ x, ∃ w, equalAt (seq p) ((v x ++ w).foldl extend initial)) ∧
      (∀ x y, x ≠ y → ∃ w, ¬ equalAt (seq p) ((v x ++ w).foldl extend initial) ∧
        equalAt (seq p) ((v y ++ w).foldl extend initial)) := by
  have pick (x : Phases p) : ∃ r : ℕ, t ≤ r ∧ ∀ i, (r : ZMod (p i)) = x i := by
    obtain ⟨s, hs⟩ := crt p hp cop (fun i => x i - t)
    exact ⟨s + t, by omega, fun i => by rw [Nat.cast_add, hs, sub_add_cancel]⟩
  let r (x : Phases p) := Classical.choose (pick x)
  have spec (x : Phases p) : t ≤ r x ∧ ∀ i, (r x : ZMod (p i)) = x i :=
    Classical.choose_spec (pick x)
  have test (x : Phases p) (s : ℕ) :
      equalAt (seq p) ((input (r x) ++ List.replicate s blank).foldl extend initial) ↔
      ∀ i, x i + (s : ZMod (p i)) ≠ 0 := by
    rw [accepts_iff p _ _ (spec x).1]
    simp only [(spec x).2]
  refine ⟨fun x => input (r x), ?_, ?_⟩
  · intro x
    obtain ⟨s, hs⟩ := crt p hp cop (fun i => 1 - x i)
    refine ⟨List.replicate s blank, (test x s).mpr (fun i => ?_)⟩
    rw [hs, add_comm, sub_add_cancel]
    exact nonzero_one p hp i
  · intro x y diff
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact diff (funext h)
    obtain ⟨s, hs⟩ := crt p hp cop (fun j => if j = i then -x j else 1 - y j)
    refine ⟨List.replicate s blank, fun h => ?_, (test y s).mpr (fun j => ?_)⟩
    · exact ((test x s).mp h i) (by rw [hs, ite_eq_left rfl, add_neg_cancel])
    · rw [hs]
      by_cases e : j = i
      · subst j
        rw [ite_eq_left rfl, ← sub_eq_add_neg]
        exact sub_ne_zero.mpr (Ne.symm hi)
      · rw [ite_eq_right e, add_comm, sub_add_cancel]
        exact nonzero_one p hp j

end FactorBound.Binary
