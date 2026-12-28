/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Small

/-!
# Parity and the floor recurrence

A comparison with the rotation boundary tracks the parity used to update the
orbit sizes when reading a digit of the shift.
-/

@[expose] public section

namespace FibShift
noncomputable section
/-- Relation to the separating point of the two parity classes. -/
def Side (s : ℕ) (p : Bool) : Prop :=
  if p then 1 - B < x s else x s < 1 - B

lemma parity {w : Word} {b p : Bool} (o : OK (b :: w)) (a : Side (value w) p) :
    Side (value (b :: w)) (b || !p) := by
  unfold Side at *
  rw [child o]
  cases b
  · rw [H0]
    cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.false_or,
      Bool.not_false, Bool.not_true] at a ⊢
    · linarith [mul_lt_mul_of_pos_left a bp, bs]
    · linarith [mul_lt_mul_of_pos_left a bp, bs]
  · rw [H1]
    simp only [Bool.true_or, ite_true]
    linarith [mul_lt_mul_of_pos_left (rangeX (value w)).2 bp]

lemma shifted_floor (w : Word) (o : OK w) (h : 0 < value w) (p : Bool) (a : Side (value w) p) :
    value w < raise w ∧
    T (raise w - 1) = value w - 1 ∧
    T (raise w) = (if p then value w else value w - 1) ∧
    T (raise w + 1) = value w := by
  have e : (raise w : ℝ) * B = value w + B * (x (value w) - (1 - B)) := by
    rw [coord o]
    unfold raw
    linarith only [congrArg (fun z : ℝ => (value w : ℝ) * z) bs]
  obtain ⟨l, u⟩ := rangeX (value w)
  have V := mul_pos bp l
  have U := mul_lt_mul_of_pos_left u bp
  have pos : 0 < raise w := by
    have hn : (1 : ℝ) ≤ value w := by exact_mod_cast h
    by_contra! f
    rw [show raise w = 0 by omega, Nat.cast_zero] at e
    linarith [bs, bu]
  have r : T (raise w + 1) = value w := by
    apply floor_of <;> push_cast <;> linarith [bs, bu]
  have step : value w < raise w := by
    have k := coord o
    unfold x cut raw at k
    have e' : (raise w : ℝ) = T (value w + 1) + (value w : ℝ) := by linarith
    have eq : raise w = T (value w + 1) + value w := by exact_mod_cast e'
    have d := posT (value w + 1) (by omega)
    omega
  refine ⟨step, ?_, ?_, r⟩
  · apply floor_of <;> rw [Nat.cast_sub (by omega : 1 ≤ raise w),
      Nat.cast_sub (by omega : 1 ≤ value w)] <;>
      push_cast <;> linarith [bs, bp, bu, b2, show B + B - 1 < 1 - B by nlinarith [bs, bp, bu]]
  · unfold Side at a
    cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true] at a ⊢
    · apply floor_of <;> rw [Nat.cast_sub (by omega : 1 ≤ value w)] <;>
        push_cast <;> linarith [bs, bu, mul_lt_mul_of_pos_left a bp]
    · apply floor_of <;> linarith [bs, bu, bp, mul_lt_mul_of_pos_left a bp]

end
end FibShift
