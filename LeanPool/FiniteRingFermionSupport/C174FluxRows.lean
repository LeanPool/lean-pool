/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174FluxWeight
import Mathlib.Tactic

/-! The physical derivative rows represent the two signs of the Fourier
polynomials in ordinary Gram form, with the density weight absorbed in
each entry. -/

@[expose] public section

noncomputable section

namespace C174Flux

open Matrix
open scoped BigOperators

variable {n : Type*} {ι : Type*} {r : ℕ}

theorem weightedSquare_smul [Fintype n] (ρ X : M n) (z : ℂ) :
    weightedSquare ρ (z • X) = (Complex.normSq z : ℂ) * weightedSquare ρ X := by
  have hadj : (z • X)ᴴ = star z • Xᴴ := by
    ext1 i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul]
    exact mul_comm _ _
  simp only [weightedSquare, hadj, Matrix.smul_mul, Matrix.mul_smul, expected_smul]
  rw [← mul_assoc]
  congr 1
  simpa only [starRingEnd_apply, mul_comm] using Complex.mul_conj z

theorem weightedSquare_smul_re [Fintype n] (ρ X : M n) (z : ℂ) :
    (weightedSquare ρ (z • X)).re = Complex.normSq z * (weightedSquare ρ X).re := by
  rw [weightedSquare_smul, Complex.re_ofReal_mul]

/-- Conjugating the derivative coefficient realizes the negative Fourier sign
when the row is evaluated at a vector of positive powers. -/
def signed (negative : Bool) (z : ℂ) : ℂ := if negative then star z else z

@[simp] theorem signed_false (z : ℂ) : signed false z = z := rfl

@[simp] theorem signed_true (z : ℂ) : signed true z = star z := rfl

/-- Input index `i` carries the diagonal density weight. -/
def derivativeRows (negative : Bool) (w : n → ℝ) (D : ι → Fin r → M n) :
    Matrix (ι × n × n) (Fin r) ℂ :=
  fun row s => (Real.sqrt (w row.2.1) : ℂ) * signed negative (D row.1 s row.2.2 row.2.1)

private theorem norm_signed_sum (negative : Bool) (z : ℂ) (g : Fin r → ℂ) :
    ‖∑ s, signed negative (g s) * z ^ s.val‖ =
      ‖∑ s, signed negative (z ^ s.val) * g s‖ := by
  cases negative
  · dsimp [signed]
    congr 1
    exact Finset.sum_congr rfl (fun s _ => mul_comm (g s) (z ^ s.val))
  · dsimp [signed]
    have hconj : (∑ s : Fin r, star (g s) * z ^ s.val) =
        star (∑ s : Fin r, star (z ^ s.val) * g s) := by
      change _ = (starRingEnd ℂ) (∑ s : Fin r, star (z ^ s.val) * g s)
      rw [map_sum]
      simp only [starRingEnd_apply, star_mul, star_star]
    simpa only [starRingEnd_apply, norm_star] using congrArg (fun x : ℂ => ‖x‖) hconj

private theorem sq_norm_signed_row (negative : Bool) (z : ℂ) (w : ℝ)
    (hw : 0 ≤ w) (g : Fin r → ℂ) :
    ‖∑ s, ((Real.sqrt w : ℂ) * signed negative (g s)) * z ^ s.val‖ ^ 2 =
      w * Complex.normSq (∑ s, signed negative (z ^ s.val) * g s) := by
  have hfactor : (∑ s, ((Real.sqrt w : ℂ) * signed negative (g s)) * z ^ s.val) =
      (Real.sqrt w : ℂ) * ∑ s, signed negative (g s) * z ^ s.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => mul_assoc _ _ _)
  rw [hfactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw, norm_signed_sum,
    Complex.normSq_eq_norm_sq]

/-- The sum of physical weighted squares equals the row rate for both
choices of Fourier exponent. -/
theorem derivativeRows_sum [Fintype n] [DecidableEq n] [Fintype ι] (negative : Bool) (w : n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D : ι → Fin r → M n) (z : ℂ) :
    (∑ l, ‖(derivativeRows negative w D *ᵥ fun s => z ^ s.val) l‖ ^ 2) =
      ∑ t, (weightedSquare (diagonal fun i => (w i : ℂ))
        (∑ s, signed negative (z ^ s.val) • D t s)).re := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [weightedSquare_diagonal, Complex.ofReal_re, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.mulVec, dotProduct, derivativeRows, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact sq_norm_signed_row negative z (w i) (hw i) (fun s => D t s j i)

theorem derivativeRows_entry_ne_zero (negative : Bool) (w : n → ℝ) (D : ι → Fin r → M n)
    (t : ι) (i j : n) (s : Fin r) (hw : 0 < w i) (hD : D t s j i ≠ 0) :
    derivativeRows negative w D (t, i, j) s ≠ 0 := by
  change (Real.sqrt (w i) : ℂ) * signed negative (D t s j i) ≠ 0
  apply mul_ne_zero
  · exact_mod_cast (Real.sqrt_pos.2 hw).ne'
  · cases negative <;> simpa [signed] using hD

end C174Flux

end

end
