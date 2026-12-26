/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sigma

/-!
# Choosing simultaneous cycle positions

A common depth selects one residue in each row. The explicit periods in the last two lemmas
give a coprime family for the factorial bound.
-/

@[expose] public section

namespace FactorBound.Many
variable {I : Type}

theorem common [Finite I] (p a : I → ℕ)
    (co : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    ∃ r, ∀ i, r ≡ a i [MOD p i] := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ r, ∀ i ∈ s, r ≡ a i [MOD p i] := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i s hi ih =>
      obtain ⟨r, hr⟩ := ih
      have multi (t : Finset I) (h : i ∉ t) : (p i).Coprime (∏ j ∈ t, p j) := by
        clear hr r
        induction t using Finset.induction_on with
        | empty => simp
        | insert j t hj ih' =>
          simp only [Finset.mem_insert, not_or] at h
          rw [Finset.prod_insert hj]
          exact (co i j h.1).mul_right (ih' h.2)
      obtain ⟨n, h1, h2⟩ := Nat.chineseRemainder (multi s hi) (a i) r
      refine ⟨n, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with e | e
      · exact e.symm ▸ h1
      exact (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem p e) h2).trans (hr _ e)
  simpa using aux Finset.univ

variable {l : ℕ}

/-- Number the reference row first and the permuted rows after it. -/
def row : Option (Fin l) → ℕ
  | none => 0
  | some j => j.val + 1

lemma row_le (i : Option (Fin l)) : row i ≤ l := by
  cases i <;> simp [row]

lemma unique_row : Function.Injective (row (l := l)) := by
  rintro (_ | i) (_ | j) <;> simp [row, Fin.ext_iff]

/-- Periods for the explicit factorial construction. -/
def sizes (l a : ℕ) (i : Option (Fin l)) := 1 + l.factorial * (a + row i)

lemma spaced (a : ℕ) (i j : Option (Fin l)) (ne : i ≠ j) :
    (sizes l a i).Coprime (sizes l a j) := by
  have step (x y : Option (Fin l)) (h : row x < row y) :
      (sizes l a x).Coprime (sizes l a y) := by
    have c : (sizes l a x).Coprime l.factorial :=
      (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
    have f : (row y - row x) ∣ l.factorial :=
      Nat.dvd_factorial (by omega) (by have := row_le y; omega)
    have e : sizes l a y = sizes l a x + l.factorial * (row y - row x) := by
      unfold sizes
      rw [Nat.add_assoc 1, ← Nat.mul_add, Nat.add_assoc, Nat.add_sub_of_le h.le]
    rw [e, Nat.coprime_self_add_right]
    exact c.mul_right (c.of_dvd_right f)
  rcases lt_or_gt_of_ne (show row i ≠ row j from fun e => ne (unique_row e)) with h | h
  · exact step i j h
  exact (step j i h).symm

end FactorBound.Many
