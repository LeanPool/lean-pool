/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The Laplacian of polynomials

The Laplacian `Δ f = ∑ᵢ ∂ᵢ² f` of polynomials with coefficients in a commutative ring
(`SoS.Reznick.lap`), with its iterates `Δ^ℓ = lap ^ ℓ`, and the squared norm
`|x|² = ∑ᵢ xᵢ²` (`SoS.Reznick.normSq`):

* it is `R`-linear, commutes with the partial derivatives and with coefficient maps, and lowers
  the degree of a form by `2`;
* for real coefficients, `‖Δ f‖₁ ≤ e (e - 1) ‖f‖₁` for a form `f` of degree `e`, so
  `‖Δ^ℓ f‖₁ ≤ (e)_{2ℓ} ‖f‖₁` (`SoS.Reznick.coeffNorm1_lap_pow_le`), since
  `Δ x^α = ∑ᵢ αᵢ (αᵢ - 1) x^{α - 2eᵢ}` and `∑ᵢ αᵢ (αᵢ - 1) ≤ |α| (|α| - 1)`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Reznick

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- The squared norm `|x|² = ∑ᵢ xᵢ²`. -/
noncomputable def normSq : MvPolynomial ι R := ∑ i, X i ^ 2

/-- `|x|²` is a form of degree `2`. -/
theorem isHomogeneous_normSq : (normSq : MvPolynomial ι R).IsHomogeneous 2 :=
  isHomogeneous_sum_X_sq

/-- Coefficient maps fix `|x|²`. -/
theorem map_normSq {S : Type*} [CommRing S] (f : R →+* S) :
    (normSq : MvPolynomial ι R).map f = normSq := by
  simp [normSq]

/-- The **Laplacian** `Δ f = ∑ᵢ ∂ᵢ² f` of a polynomial. -/
noncomputable def lap : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

/-- `Δ f = ∑ᵢ ∂ᵢ (∂ᵢ f)`. -/
theorem lap_apply (f : MvPolynomial ι R) : lap f = ∑ i, pderiv i (pderiv i f) := by
  rw [lap, LinearMap.sum_apply]
  rfl

/-- The partial derivatives commute with the Laplacian, `∂ᵢ Δ f = Δ ∂ᵢ f`. -/
theorem pderiv_lap (i : ι) (f : MvPolynomial ι R) : pderiv i (lap f) = lap (pderiv i f) := by
  simp only [lap_apply, map_sum]
  exact sum_congr rfl fun j _ ↦ by rw [pderiv_comm i j, pderiv_comm i j]

/-- The partial derivatives commute with the iterated Laplacian, `∂ᵢ Δ^ℓ f = Δ^ℓ ∂ᵢ f`. -/
theorem pderiv_lap_pow (i : ι) (l : ℕ) (f : MvPolynomial ι R) :
    pderiv i ((lap ^ l) f) = (lap ^ l) (pderiv i f) := by
  induction l generalizing f with
  | zero => rw [pow_zero, one_apply_eq_self, one_apply_eq_self]
  | succ l ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, pderiv_lap, ih]

/-- Coefficient maps commute with the Laplacian. -/
theorem map_lap {S : Type*} [CommRing S] (φ : R →+* S) (f : MvPolynomial ι R) :
    (lap f).map φ = lap (f.map φ) := by
  simp only [lap_apply, map_sum, pderiv_map]

/-- Coefficient maps commute with the iterated Laplacian. -/
theorem map_lap_pow {S : Type*} [CommRing S] (φ : R →+* S) (l : ℕ) (f : MvPolynomial ι R) :
    ((lap ^ l) f).map φ = (lap ^ l) (f.map φ) := by
  induction l generalizing f with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ l ih => simp only [pow_succ', mul_apply_eq_comp, map_lap, ih]

/-- The Laplacian of a form of degree `e` is a form of degree `e - 2`. -/
theorem isHomogeneous_lap {f : MvPolynomial ι R} {e : ℕ} (hf : f.IsHomogeneous e) :
    (lap f).IsHomogeneous (e - 2) := by
  rw [lap_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  convert (hf.pderiv (i := i)).pderiv (i := i) using 1

/-- `Δ^ℓ f` is a form of degree `e - 2ℓ` for a form `f` of degree `e`. -/
theorem isHomogeneous_lap_pow {f : MvPolynomial ι R} {e : ℕ} (hf : f.IsHomogeneous e) (l : ℕ) :
    ((lap ^ l) f).IsHomogeneous (e - 2 * l) := by
  induction l with
  | zero => rwa [pow_zero, one_apply_eq_self, mul_zero, Nat.sub_zero]
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp]
    convert isHomogeneous_lap ih using 1

/-- `Δ (c x^α) = ∑ᵢ c αᵢ (αᵢ - 1) x^{α - 2eᵢ}`. -/
private theorem lap_monomial (α : ι →₀ ℕ) (c : R) :
    lap (monomial α c) = ∑ i, monomial (α - Finsupp.single i 1 - Finsupp.single i 1)
      (c * (α i : R) * ((α i - 1 : ℕ) : R)) := by
  rw [lap_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_monomial, pderiv_monomial, Finsupp.tsub_apply, Finsupp.single_eq_same]

/-- `∑ᵢ αᵢ (αᵢ - 1) ≤ |α| (|α| - 1)`. -/
private theorem sum_mul_sub_one_le (α : ι →₀ ℕ) :
    ∑ i, α i * (α i - 1) ≤ α.degree * (α.degree - 1) := by
  rw [Finsupp.degree_eq_sum, sum_mul]
  refine sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ?_ 1)
  exact single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (mem_univ i)

/-- `‖Δ f‖₁ ≤ e (e - 1) ‖f‖₁` for a real form `f` of degree `e`. -/
theorem coeffNorm1_lap_le {f : MvPolynomial ι ℝ} {e : ℕ} (hf : f.IsHomogeneous e) :
    coeffNorm1 (lap f) ≤ ((e * (e - 1) : ℕ) : ℝ) * coeffNorm1 f := by
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [coeffNorm1, mul_sum]
  refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun α hα ↦ ?_)
  have hdeg : α.degree = e := by
    rw [Finsupp.degree_apply]
    exact (hf.degree_eq_sum_deg_support hα).symm
  have hle : ((∑ i, α i * (α i - 1) : ℕ) : ℝ) ≤ ((e * (e - 1) : ℕ) : ℝ) := by
    rw [← hdeg]
    exact_mod_cast sum_mul_sub_one_le α
  rw [lap_monomial]
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ i, coeffNorm1 (monomial (α - Finsupp.single i 1 - Finsupp.single i 1)
        (f.coeff α * (α i : ℝ) * ((α i - 1 : ℕ) : ℝ)))
      = |f.coeff α| * ((∑ i, α i * (α i - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [coeffNorm1_monomial, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Nat.cast_mul,
          mul_assoc]
    _ ≤ ((e * (e - 1) : ℕ) : ℝ) * |f.coeff α| := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- `‖Δ^ℓ f‖₁ ≤ (e)_{2ℓ} ‖f‖₁` for a real form `f` of degree `e`. -/
theorem coeffNorm1_lap_pow_le {f : MvPolynomial ι ℝ} {e : ℕ} (hf : f.IsHomogeneous e) (l : ℕ) :
    coeffNorm1 ((lap ^ l) f) ≤ (e.descFactorial (2 * l) : ℝ) * coeffNorm1 f := by
  induction l with
  | zero => rw [pow_zero, one_apply_eq_self, mul_zero, Nat.descFactorial_zero, Nat.cast_one,
      one_mul]
  | succ l ih =>
    have hd : e.descFactorial (2 * (l + 1)) =
        (e - 2 * l) * (e - 2 * l - 1) * e.descFactorial (2 * l) := by
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Nat.descFactorial_succ,
        Nat.descFactorial_succ, Nat.sub_sub]
      ring
    rw [pow_succ', mul_apply_eq_comp, hd, Nat.cast_mul, mul_assoc]
    exact (coeffNorm1_lap_le (isHomogeneous_lap_pow hf l)).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

end Reznick

end SoS
