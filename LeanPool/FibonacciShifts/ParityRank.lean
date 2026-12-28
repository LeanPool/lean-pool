/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Permutation sums and rectangular factorizations

For a product over a commutative semiring with smaller inner dimension, switching two
columns with the same intermediate index pairs even and odd terms. Compare Matrix.det_mul_aux
in Mathlib by K. Lau, C. Hughes and A. Baanen, and the transfer principle of Akian,
Gaubert and Guterman (Theorem 3.3 and Example 3.7). Subtraction is used only in ℤ.
-/

@[expose] public section

namespace FibShift.ParityRank
open Finset Equiv Equiv.Perm

variable {n m : ℕ} {R : Type*} [CommSemiring R]

/-- Sum separately over the two permutation signs. -/
def part (A : Fin n → Fin n → R) (e : ℤˣ) : R :=
  ∑ σ : Perm (Fin n), if sign σ = e then ∏ j, A (σ j) j else 0

private lemma expand (A : Fin n → Fin m → R) (B : Fin m → Fin n → R) (e : ℤˣ) :
    part (fun i j => ∑ l, A i l * B l j) e =
      ∑ p : Fin n → Fin m, ∑ σ : Perm (Fin n),
       if sign σ = e then ∏ j, A (σ j) (p j) * B (p j) j else 0 := by
  unfold part
  rw [sum_comm (f := fun (p : Fin n → Fin m) (σ : Perm (Fin n)) =>
    if sign σ = e then ∏ j, A (σ j) (p j) * B (p j) j else 0)]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : sign σ = e <;> simp [h, prod_univ_sum]

theorem collision (A : Fin n → Fin m → R) (B : Fin m → Fin n → R) (h : m < n) :
    part (fun i j => ∑ l, A i l * B l j) 1 =
    part (fun i j => ∑ l, A i l * B l j) (-1) := by
  rw [expand, expand]
  refine sum_congr rfl fun p _ => ?_
  have bad : ¬ Function.Injective p := by
    intro hi
    have := Fintype.card_le_of_injective p hi
    simp only [Fintype.card_fin] at this
    exact h.not_ge this
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i, j, eq, ne⟩ := bad
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j : Perm (Fin n))) _ _ ?_
  intro σ
  let τ : Perm (Fin n) := swap i j
  have fix (x : Fin n) : p (τ x) = p x := apply_swap_eq_self eq x
  have reindex : (∏ j, A ((σ * τ) j) (p j)) = ∏ j, A (σ j) (p j) := by
    let term (j : Fin n) := A (σ j) (p j)
    calc
      _ = ∏ j, term (τ j) := by
        apply prod_congr rfl
        intro j _
        dsimp [term]
        rw [fix]
      _ = ∏ j, term j := Equiv.prod_comp τ term
  have toggle : sign (σ * τ) = -sign σ := by
    rw [map_mul, show sign τ = -1 from sign_swap ne, mul_neg_one]
  change (if sign σ = 1 then _ else (0 : R)) =
    (if sign (σ * τ) = -1 then ∏ j, A ((σ * τ) j) (p j) * B (p j) j else 0)
  simp only [toggle, neg_inj, prod_mul_distrib, reindex]

lemma cast_part (R : Type*) [CommSemiring R] (A : Fin n → Fin n → ℕ) (e : ℤˣ) :
    part (fun i j => (A i j : R)) e = (part (R := ℕ) A e : R) := by
  simp [part, Nat.cast_ite]

lemma split_det (A : Fin n → Fin n → ℕ) :
    (Matrix.of (fun i j => (A i j : ℤ))).det =
      (part (R := ℕ) A 1 : ℤ) - (part (R := ℕ) A (-1) : ℤ) := by
  rw [Matrix.det_apply', ← cast_part, ← cast_part]
  unfold part
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (sign σ) with e | e <;> simp [e]

/-- A natural matrix with a right inverse over the integers needs its
full inner dimension whenever successive natural numbers stay distinct. -/
theorem full (H : Fin n → Fin n → ℕ) (C : Fin n → Fin n → ℤ)
    (right : ∀ i j, ∑ l, (H i l : ℤ) * C l j = if i = j then 1 else 0)
    (A : Fin n → Fin m → R) (B : Fin m → Fin n → R)
    (factor : ∀ i j, ∑ l, A i l * B l j = (H i j : R))
    (sep : ∀ t : ℕ, ((t + 1 : ℕ) : R) ≠ (t : R)) : n ≤ m := by
  by_contra! small
  let D := Matrix.of (fun i j => (H i j : ℤ))
  have inv : D * Matrix.of C = 1 := by
    ext i j
    simpa only [D, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using right i j
  have u : IsUnit D.det := IsUnit.of_mul_eq_one (Matrix.of C).det (by
    rw [← Matrix.det_mul, inv, Matrix.det_one])
  have hu := Int.isUnit_iff.mp u
  unfold D at hu
  rw [split_det] at hu
  have e := collision A B small
  simp_rw [factor, cast_part] at e
  rcases hu with hu | hu
  · have eq : part H 1 = part H (-1) + 1 := by omega
    rw [eq] at e
    exact sep _ e
  · have eq : part H (-1) = part H 1 + 1 := by omega
    rw [eq] at e
    exact sep _ e.symm

end FibShift.ParityRank
