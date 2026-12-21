/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LinearForms.VonNeumann
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent

/-! # The two-variable generalized von Neumann inequality

The direction version works already over finite commutative rings. Over a
field the directions are supplied by the nonzero cross determinants.
-/

@[expose] public section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

section Ring

variable {R : Type*} [CommRing R] [Fintype R]

/-- Each direction has value one under the distinguished form and zero
    under the corresponding test form. -/
theorem of_directions {k : ℕ} (hk : 0 < k) (A B : R) (a b u v : Fin k → R)
    (hL : ∀ i, A * u i + B * v i = 1) (hM : ∀ i, a i * u i + b i * v i = 0)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let T : Fin k → R →+ R × R := fun i =>
    { toFun := fun h => (u i * h, v i * h)
      map_zero' := by simp
      map_add' := by intro h t; exact Prod.ext (mul_add _ _ _) (mul_add _ _ _) }
  let L : R × R → R := fun z => A * z.1 + B * z.2
  let C : Fin k → R × R → ℂ := fun i z => g i (a i * z.1 + b i * z.2)
  have h₁ (i : Fin k) (z : R × R) (h : R) : L (z + T i h) = L z + h := by
    change A * (z.1 + u i * h) + B * (z.2 + v i * h) = A * z.1 + B * z.2 + h
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hL, one_mul]
  have h₂ (i : Fin k) (z : R × R) (h : R) : C i (z + T i h) = C i z := by
    change g i (a i * (z.1 + u i * h) + b i * (z.2 + v i * h)) =
      g i (a i * z.1 + b i * z.2)
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hM, zero_mul, add_zero]
  have h := invariant_bound hk L f T C h₁ (fun i z => hg i _) h₂
  simpa only [← Finset.univ_product_univ, Finset.expect_product, L, C] using h

/-- Distinguished variable p in the forms p and v + hᵢ p.
    The slopes may coincide. No field inverses or bound on f are needed. -/
theorem progression_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_directions hk 1 0 h (fun _ => 1) (fun _ => 1) (fun i => -h i)
    (by simp) (by simp) f g hg
  simpa only [one_mul, zero_mul, add_zero, add_comm (_ * _)] using he

end Ring

section Field

variable {K : Type*} [Field K] [Fintype K]

/-- Generalized von Neumann inequality for nonproportional forms over a
    finite field. Only the determinants with the distinguished form occur. -/
theorem of_determinants {k : ℕ} (hk : 0 < k) (A B : K) (a b : Fin k → K)
    (hd : ∀ i, A * b i - B * a i ≠ 0)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let D := fun i => A * b i - B * a i
  apply of_directions hk A B a b (fun i => b i / D i) (fun i => -a i / D i) _ _ f g hg
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, ← sub_eq_add_neg]
    exact div_self (hd i)
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm (b i), add_neg_cancel,
      zero_div]

/-- Choose any distinguished index in a family of at least two forms.
    Nonproportionality and boundedness are required only relative to d. -/
theorem generalized_von_neumann {k : ℕ} (hk : 0 < k)
    (a b : Fin (k + 1) → K) (d : Fin (k + 1))
    (hd : ∀ i, i ≠ d → a d * b i - b d * a i ≠ 0)
    (g : Fin (k + 1) → K → ℂ) (hg : ∀ i, i ≠ d → ∀ x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, ∏ i, g i (a i * x + b i * y)‖ ≤ gowersNorm k (g d) := by
  have he (x y : K) := Fin.prod_univ_succAbove (fun i => g i (a i * x + b i * y)) d
  simp only [he]
  exact of_determinants hk (a d) (b d) (fun i => a (d.succAbove i))
    (fun i => b (d.succAbove i)) (fun i => hd _ (d.succAbove_ne i))
    (g d) (fun i => g (d.succAbove i)) (fun i => hg _ (d.succAbove_ne i))

/-- Distinguish v + r p after removing the separate function of p.
    The special case r = 0 distinguishes the starting value v. -/
theorem progression_start_bound {k : ℕ} (hk : 0 < k) (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f (v + r * p) * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_determinants hk r 1 h (fun _ => 1)
    (fun i => by simpa only [mul_one, one_mul] using sub_ne_zero.mpr (hr i)) f g hg
  simpa only [one_mul, add_comm (_ * _)] using he

/-- Distinguish v + r p when the factor depending on p is still present.
    Here k may be zero, corresponding to the two forms p and v + r p. -/
theorem progression_weighted_bound {k : ℕ} (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i) (f w : K → ℂ) (g : Fin k → K → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, w p * (f (v + r * p) * ∏ i, g i (v + h i * p))‖ ≤
      gowersNorm (k + 1) f := by
  let a : Fin (k + 1) → K := Fin.cons 1 h
  let b : Fin (k + 1) → K := Fin.cons 0 (fun _ => 1)
  let G : Fin (k + 1) → K → ℂ := Fin.cons w g
  have hd (i : Fin (k + 1)) : r * b i - 1 * a i ≠ 0 := by
    cases i using Fin.cases with
    | zero => simp [a, b]
    | succ i => simpa [a, b] using sub_ne_zero.mpr (hr i)
  have hG (i : Fin (k + 1)) (x : K) : ‖G i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact hw x
    | succ i => exact hg i x
  have he := of_determinants (Nat.succ_pos k) r 1 a b hd f G hG
  have hprod (p v : K) :
      (∏ i, G i (a i * p + b i * v)) = w p * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [a, b, G, Fin.cons_zero, Fin.cons_succ, one_mul, zero_mul, add_zero,
      add_comm (_ * _)]
  have hpoint (p v : K) :
      w p * (f (v + r * p) * ∏ i, g i (v + h i * p)) =
        f (r * p + 1 * v) * ∏ i, G i (a i * p + b i * v) := by
    rw [hprod, one_mul, add_comm (r * p), mul_left_comm]
  simp only [hpoint]
  exact he

end Field

/-- Prime-field instance for the prime variable in the ordinary Chowla argument. -/
theorem zmod_progression_bound {q k : ℕ} [Fact q.Prime] (hk : 0 < k)
    (h : Fin k → ZMod q) (f : ZMod q → ℂ) (g : Fin k → ZMod q → ℂ)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f :=
  progression_bound hk h f g hg

end Chowla.LinearForms
