/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.ParityRank
public import LeanPool.FibonacciShifts.OverRing

/-!
# Linear dimensions over commutative semirings separating consecutive numerals

The two Hankel blocks have integer right inverses. Their permutation sums give
lower bounds without an additive cancellation assumption on the target semiring.
-/

@[expose] public section

namespace FibShift.Over

variable {R : Type*} [CommSemiring R] {m d : ℕ}

/-- Row acting on a prefix vector after the remaining input has been read. -/
def observe (M : Bool → Fin m → Fin m → R) (t : Fin m → R) : Word → Fin m → R
  | [] => t
  | b :: w => observe M (fun j => ∑ i, t i * M b i j) w

lemma pairing (M : Bool → Fin m → Fin m → R) (v t : Fin m → R)
    (u w : Word) : score M v t (u ++ w) =
      ∑ j, applyDigits M v w j * observe M t u j := by
  induction u generalizing t with
  | nil => simp [score, observe, mul_comm]
  | cons b u ih =>
    rw [observe, ← ih]
    simp only [score, List.cons_append, applyDigits, List.foldr_cons,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

lemma sample (M : Bool → Fin m → Fin m → R) (v t : Fin m → R) (h : Represents M v t)
    (w : Word) (hw : OK w) {n : ℕ}
    (hn : IsLeast {k : ℕ | ∃ A : Machine k, Generates A (value w)} n) :
    score M v t w = (n : R) := by
  obtain ⟨s, hs, e⟩ := h w hw
  exact e.trans (congrArg (fun k : ℕ => (k : R)) (hs.unique hn))

lemma rank_block (M : Bool → Fin m → Fin m → R) (v t : Fin m → R)
    (lead trail : Fin d → Word) (A : Fin d → Fin d → ℕ) (C : Fin d → Fin d → ℤ)
    (sep : ∀ z : ℕ, ((z + 1 : ℕ) : R) ≠ (z : R))
    (hs : ∀ i j, score M v t (trail j ++ lead i) = (A i j : R))
    (hi : ∀ i j, ∑ l, (A i l : ℤ) * C l j = if i = j then 1 else 0) : d ≤ m := by
  apply FibShift.ParityRank.full A C hi (fun i => applyDigits M v (lead i))
    (fun l j => observe M t (trail j) l) _ sep
  intro i j
  rw [← hs, pairing]

open ZeroExtension in
theorem zero_separated (R : Type*) [CommSemiring R]
    (sep : ∀ z : ℕ, ((z + 1 : ℕ) : R) ≠ (z : R)) :
    IsLeast (ZeroDimensions R) 9 := by
  refine ⟨nine_possible R, ?_⟩
  rintro m ⟨M, v, t, h, hz⟩
  refine rank_block M v t leading trailing table recoveryInt sep ?_ right_inverse_int
  intro i j
  rw [← values]
  by_cases ok : OK (trailing j ++ leading i)
  · exact sample M v t h _ ok (correct _ ok)
  · rw [hz _ ok, answer, illegal _ ok]
    exact Nat.cast_zero.symm

open LegalSeries in
theorem legal_separated (R : Type*) [CommSemiring R]
    (sep : ∀ z : ℕ, ((z + 1 : ℕ) : R) ≠ (z : R)) :
    IsLeast (LegalDimensions R) 6 := by
  refine ⟨six_possible R, ?_⟩
  rintro m ⟨M, v, t, h⟩
  refine rank_block M v t leading trailing table recoveryInt sep ?_ right_inverse_int
  intro i j
  rw [← values]
  exact sample M v t h _ (rectangle i j) (correct _ (rectangle i j))

end FibShift.Over
