/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.SmallCounts

/-!
# Two coordinates for the smallest shifts

One legal digit updates the active coordinate. An adjacent pair of ones kills
both coordinates. On legal shifts at least two the natural output is at least four.
-/

@[expose] public section

namespace FibShift.Over

/-- Transition that doubles the active magnitude after a one followed by a zero. -/
def tinyStep (b : Bool) : Fin 2 → Fin 2 → ℕ :=
  if b then ![![0, 0], ![1, 0]] else ![![1, 2], ![0, 0]]

/-- State after reading the stored word from the most significant end. -/
def tinyVec (w : Word) : Fin 2 → ℕ := applyDigits tinyStep ![1, 0] w

lemma tiny_cons (b : Bool) (w : Word) :
    tinyVec (b :: w) = if b then ![0, tinyVec w 0] else ![tinyVec w 0 + 2 * tinyVec w 1, 0] := by
  funext i
  cases b <;> fin_cases i <;> simp [tinyVec, tinyStep, applyDigits, Fin.sum_univ_two]

lemma tiny_legal (w : Word) (ok : OK w) :
    ∃ a : ℕ, tinyVec w = (if last w then ![0, a] else ![a, 0]) ∧
      (value w = 0 → a = 1 ∧ last w = false) ∧
      (value w = 1 → a = 1 ∧ last w = true) ∧
      (2 ≤ value w → 2 ≤ a) := by
  induction w with
  | nil => exact ⟨1, rfl, fun _ => ⟨rfl, rfl⟩, by decide, by decide⟩
  | cons b w ih =>
    obtain ⟨a, g, u, v, z⟩ := ih ok.1
    obtain ⟨t, h⟩ := raise_class ok.1 b
    have q := ok.2
    rw [tiny_cons, g, show last (b :: w) = b from rfl]
    rcases (show value w = 0 ∨ value w = 1 ∨ 2 ≤ value w by omega) with f | f | f
    · obtain ⟨rfl, l⟩ := u f
      refine ⟨1, ?_⟩
      rw [t f, l]
      cases b <;> simp [digit]
    · obtain ⟨rfl, l⟩ := v f
      have m := h (by omega)
      have e : b = false := by cases b <;> simp_all
      refine ⟨2, ?_⟩
      subst b
      simp [l, show value (false :: w) ≠ 0 by omega, show value (false :: w) ≠ 1 by omega]
    · have m := h (by omega)
      have p := z f
      cases b with
      | true =>
        refine ⟨a, ?_⟩
        simp [q rfl, show value (true :: w) ≠ 0 by omega, show value (true :: w) ≠ 1 by omega, p]
      | false =>
        refine ⟨if last w then 2 * a else a, ?_⟩
        cases l : last w <;>
          simp [show value (false :: w) ≠ 0 by omega,
            show value (false :: w) ≠ 1 by omega] <;> omega

lemma tiny_bad (w : Word) (bad : ¬ OK w) : tinyVec w = ![0, 0] := by
  induction w with
  | nil => exact (bad trivial).elim
  | cons b w ih =>
    rw [tiny_cons]
    by_cases h : OK w
    · obtain ⟨a, g, _⟩ := tiny_legal w h
      simp only [OK, h, true_and, not_forall, exists_prop] at bad
      rcases bad with ⟨rfl, l⟩
      simp [g, show last w = true by cases he : last w <;> simp_all]
    · rw [ih h]
      cases b <;> rfl

variable {R : Type*} [CommSemiring R]

/-- The two-coordinate transition with coefficients cast to the target semiring. -/
def read2 (R : Type*) [CommSemiring R] (b : Bool) (i j : Fin 2) := (tinyStep b i j : R)

lemma score2 (R : Type*) [CommSemiring R] (w : Word) :
    score (read2 R) ![1, 0] ![2, 3] w = ((2 * tinyVec w 0 + 3 * tinyVec w 1 : ℕ) : R) := by
  have e := cast_score R tinyStep ![1, 0] ![2, 3] w
  have c : (fun j => ((![1, 0] j : ℕ) : R)) = ![1, 0] := by funext j; fin_cases j <;> simp
  have d : (fun j => ((![2, 3] j : ℕ) : R)) = ![2, 3] := by funext j; fin_cases j <;> simp
  rw [c, d] at e
  unfold read2
  rw [e]
  simp [score, tinyVec, Fin.sum_univ_two]

end FibShift.Over
