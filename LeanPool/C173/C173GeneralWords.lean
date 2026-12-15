/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173OperatorWords
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-! From alternating observable blocks to arbitrary shared noncommutative polynomials. -/

@[expose] public section

namespace C173OperatorWords

open Function

variable {E : Type*}

/-- A word is written in execution order, from rightmost to leftmost. `false` selects
`H`, and `true` selects the readout multiplier `M`. -/
def evalLetterWord (H M : E → E) : List Bool → E → E
  | [], v => v
  | b :: bs, v => evalLetterWord H M bs (if b then M v else H v)

/-- One generator block for each letter, ordered from right to left. -/
def letterDerivativeOrders (bs : List Bool) : List ℕ := bs.map fun b ↦ if b then 0 else 1

/-- Readout powers indexed from the left. Each selected readout letter contributes
one multiplication, and each generator letter contributes a zero power. -/
def letterMultiplicationOrders : List Bool → ℕ → ℕ
  | [], _ => 0
  | b :: bs, j => if j = bs.length then (if b then 1 else 0) else letterMultiplicationOrders bs j

private theorem coreWord_congr_multipliers (H : E → E) (m m' : ℕ → E → E)
    (rs : List ℕ) (v : E) (h : ∀ j < rs.length, m j = m' j) :
    coreWord H m 0 rs v = coreWord H m' 0 rs v := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih =>
    simp only [coreWord, Nat.zero_add]
    have hlast := h rs.length (by simp)
    rw [hlast]
    apply ih
    intro j hj
    exact h j (by simp only [List.length_cons]; exact Nat.lt_succ_of_lt hj)

/-- Every word in the two operators is an allowed alternating block word. A generator
letter uses readout exponent zero, and a readout letter uses generator exponent zero. -/
theorem coreWord_letterOrders (H M : E → E) (bs : List Bool) (v : E) :
    coreWord H (fun j ↦ M^[letterMultiplicationOrders bs j]) 0 (letterDerivativeOrders bs) v =
      evalLetterWord H M bs v := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    have horders : letterDerivativeOrders (b :: bs) =
        (if b then 0 else 1) :: letterDerivativeOrders bs := rfl
    have hm : ∀ j < (letterDerivativeOrders bs).length,
        M^[letterMultiplicationOrders (b :: bs) j] =
          M^[letterMultiplicationOrders bs j] := by
      intro j hj
      have hj' : j < bs.length := by simpa only [letterDerivativeOrders, List.length_map] using hj
      rw [letterMultiplicationOrders, ite_eq_right hj'.ne]
    rw [horders, coreWord, Nat.zero_add, coreWord_congr_multipliers H _ _ _ _ hm, ih]
    simp only [letterDerivativeOrders, List.length_map, letterMultiplicationOrders]
    cases b <;> simp [evalLetterWord]

/-- The encoding sets the terminal readout power to zero, so the observed-word
extractor can use the constant-one terminal polynomial. -/
theorem letterMultiplicationOrders_eq_zero_of_length_le (bs : List Bool) {j : ℕ}
    (hj : bs.length ≤ j) : letterMultiplicationOrders bs j = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlt : bs.length < j := (Nat.lt_succ_self _).trans_le hj
    rw [letterMultiplicationOrders, ite_eq_right hlt.ne']
    exact ih hlt.le

/-- Noncommutative polynomials in the generator and readout multiplier. -/
abbrev ObservablePolynomial := MonoidAlgebra ℝ (FreeMonoid Bool)

variable [AddCommMonoid E] [Module ℝ E]

/-- Interpret a shared noncommutative polynomial in the model's two linear operators. -/
noncomputable def evalObservablePolynomial (H M : Module.End ℝ E) :
    ObservablePolynomial →ₐ[ℝ] Module.End ℝ E :=
  MonoidAlgebra.lift ℝ (Module.End ℝ E) (FreeMonoid Bool)
    (FreeMonoid.lift fun b ↦ if b then M else H)

/-- Evaluate an individual shared generator. -/
theorem evalObservablePolynomial_letter (H M : Module.End ℝ E) (b : Bool) :
    evalObservablePolynomial H M (MonoidAlgebra.of ℝ (FreeMonoid Bool) (FreeMonoid.of b)) =
      if b then M else H := by
  rw [evalObservablePolynomial, MonoidAlgebra.lift_of, FreeMonoid.lift_eval_of]

/-- In the standard monoid algebra, a word in algebraic order evaluates in the
reverse execution order. -/
theorem evalObservablePolynomial_word (H M : Module.End ℝ E) (bs : List Bool) (v : E) :
    evalObservablePolynomial H M (MonoidAlgebra.of ℝ (FreeMonoid Bool)
      (FreeMonoid.ofList bs.reverse)) v = evalLetterWord H M bs v := by
  rw [evalObservablePolynomial, MonoidAlgebra.lift_of]
  induction bs generalizing v with
  | nil => simp [evalLetterWord]
  | cons b bs ih =>
    rw [List.reverse_cons, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton,
      map_mul, mul_apply_eq_comp, FreeMonoid.lift_eval_of, ih]
    cases b <;> rfl

variable {E' : Type*} [AddCommMonoid E'] [Module ℝ E']

/-- Equality of alternating block expectations implies equality for every shared
noncommutative polynomial, using arbitrary real linear expectations and initial vectors. -/
theorem expectation_evalObservablePolynomial_eq_of_coreWords
    (H M : Module.End ℝ E) (H' M' : Module.End ℝ E')
    (φ : E →ₗ[ℝ] ℝ) (φ' : E' →ₗ[ℝ] ℝ) (v : E) (v' : E')
    (h : ∀ (ms : ℕ → ℕ) (rs : List ℕ), ms rs.length = 0 →
      φ (coreWord H (fun j ↦ M^[ms j]) 0 rs v) =
        φ' (coreWord H' (fun j ↦ M'^[ms j]) 0 rs v'))
    (p : ObservablePolynomial) :
    φ (evalObservablePolynomial H M p v) = φ' (evalObservablePolynomial H' M' p v') := by
  have hletter (bs : List Bool) : φ (evalLetterWord H M bs v) =
      φ' (evalLetterWord H' M' bs v') := by
    rw [← coreWord_letterOrders, ← coreWord_letterOrders]
    exact h (letterMultiplicationOrders bs) (letterDerivativeOrders bs)
      (letterMultiplicationOrders_eq_zero_of_length_le bs (by simp [letterDerivativeOrders]))
  refine MonoidAlgebra.induction_on (motive := fun q ↦
    φ (evalObservablePolynomial H M q v) = φ' (evalObservablePolynomial H' M' q v')) p ?_ ?_ ?_
  · intro w
    have hw : FreeMonoid.ofList w.toList.reverse.reverse = w := by simp
    rw [← hw, evalObservablePolynomial_word, evalObservablePolynomial_word]
    exact hletter w.toList.reverse
  · intro p q hp hq
    simp only [map_add, LinearMap.add_apply, hp, hq]
  · intro a p hp
    simp only [map_smul, LinearMap.smul_apply, hp]

end C173OperatorWords
