/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Newton

/-! # Integer evaluation of linear combinations of the first and third Newton prices -/

public section
namespace LiebAll.Rank
open Polynomial Finset

/-- The degree-one, degree-two and degree-three coefficients of a product with unit constant term. -/
structure Jet where
  /-- The coefficient of degree one. -/
  e₁ : ℕ
  /-- The coefficient of degree two. -/
  e₂ : ℕ
  /-- The coefficient of degree three. -/
  e₃ : ℕ

namespace Jet

/-- The coefficient data of the constant polynomial one. -/
@[expose] def unit : Jet := ⟨0,0,0⟩

/-- Updates the first three coefficients after multiplication by a unit-constant linear factor. -/
@[expose] def push (j : Jet) (v : ℕ) : Jet :=
  ⟨j.e₁+v, j.e₂+v*j.e₁, j.e₃+v*j.e₂⟩

/-- The low-degree data of the product indexed by an initial segment. -/
@[expose] def indices (f : ℕ → ℕ) : ℕ → Jet
  | 0 => unit
  | i+1 => (indices f i).push (f i)

/-- The integer price calculated from the first three coefficients relative to the base product. -/
@[expose] def price (i u v : ℕ) (j : Jet) : ℤ :=
  let b := indices id i
  let a1 := (j.e₁ : ℤ) - b.e₁
  let a2 := (j.e₂ : ℤ) - b.e₂ - b.e₁*a1
  let a3 := (j.e₃ : ℤ) - b.e₃ - b.e₂*a1 - ((b.e₁ : ℤ)-1)*a2
  u*a1 + v*a3

/-- Relates stored coefficient data to the constant and first three coefficients of a polynomial. -/
@[expose] def Models (j : Jet) (P : Polynomial ℚ) : Prop :=
  P.coeff 0 = 1 ∧ P.coeff 1 = j.e₁ ∧ P.coeff 2 = j.e₂ ∧ P.coeff 3 = j.e₃

theorem models_unit : unit.Models 1 := by
  norm_num [Models, unit, coeff_one]

theorem Models.push {j : Jet} {P : Polynomial ℚ} (h : j.Models P) (v : ℕ) :
    (j.push v).Models (P * lin v) := by
  rcases h with ⟨h0,h1,h2,h3⟩
  simp only [Models, Jet.push, lin, mul_add, mul_one, ← mul_assoc, coeff_add,
    coeff_mul_X_zero, coeff_mul_X, coeff_mul_C, h0, h1, h2, h3, Nat.cast_add, Nat.cast_mul]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem models_indices (f : ℕ → ℕ) (i : ℕ) :
    (indices f i).Models (∏ j ∈ range i, lin (f j)) := by
  induction i with
  | zero => simpa [indices] using models_unit
  | succ i ih => rw [indices, prod_range_succ]; exact ih.push _

theorem Models.price {j : Jet} {P : Polynomial ℚ} (h : j.Models P) (i u v : ℕ) :
    (j.price i u v : ℚ) = (u : ℚ) * first i P + (v : ℚ) * third i P := by
  have hb : (indices id i).Models (base i) := models_indices id i
  obtain ⟨-, hp1, hp2, hp3⟩ := h
  obtain ⟨-, hb1, hb2, hb3⟩ := hb
  simp only [Jet.price, third, second, first, hp1, hp2, hp3, hb1, hb2, hb3,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one]

end Jet

/-- The combined first and corrected third coefficient charges. -/
@[expose] noncomputable def cost (i u v : ℕ) (P : Polynomial ℚ) :=
  (u : ℚ) * first i P + (v : ℚ) * third i P

theorem cost_affine (i u v q lo x hi : ℕ) (P : Polynomial ℚ) :
    ((hi : ℚ) - lo) * cost i u v (P * lin (q+x)) =
    ((hi : ℚ) - x) * cost i u v (P * lin (q+lo)) +
    ((x : ℚ) - lo) * cost i u v (P * lin (q+hi)) := by
  have lin_aff (k : ℕ) :
      ((hi : ℚ) - lo) * (P * lin (q+x)).coeff k =
      ((hi : ℚ) - x) * (P * lin (q+lo)).coeff k +
      ((x : ℚ) - lo) * (P * lin (q+hi)).coeff k := by
    simp only [lin, mul_add, mul_one, mul_left_comm P (C _), coeff_add, coeff_C_mul, Nat.cast_add]
    ring
  have first_aff : ((hi : ℚ) - lo) * first i (P * lin (q+x)) =
      ((hi : ℚ) - x) * first i (P * lin (q+lo)) +
      ((x : ℚ) - lo) * first i (P * lin (q+hi)) := by
    unfold first
    linear_combination lin_aff 1
  have second_aff : ((hi : ℚ) - lo) * second i (P * lin (q+x)) =
      ((hi : ℚ) - x) * second i (P * lin (q+lo)) +
      ((x : ℚ) - lo) * second i (P * lin (q+hi)) := by
    unfold second
    linear_combination lin_aff 2 - (base i).coeff 1 * first_aff
  have third_aff : ((hi : ℚ) - lo) * third i (P * lin (q+x)) =
      ((hi : ℚ) - x) * third i (P * lin (q+lo)) +
      ((x : ℚ) - lo) * third i (P * lin (q+hi)) := by
    unfold third
    linear_combination lin_aff 3 - (base i).coeff 2 * first_aff -
      ((base i).coeff 1 - 1) * second_aff
  unfold cost
  linear_combination (u : ℚ) * first_aff + (v : ℚ) * third_aff

end LiebAll.Rank
