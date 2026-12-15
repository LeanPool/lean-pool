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

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Integral
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic

/-!
# Gaussian moments against a nonnegative weight

* `SoS.Reznick.isSumSq_expect_mul_sq`: if `F(y) ≥ 0` for every `y ∈ ℝ^ι`, then
  `E_g[F(g) H(g)²]` is a sum of squares, for every polynomial `H` in `g` whose coefficients are
  polynomials in other indeterminates `x`.

**Proof.** Write `H = ∑_β H_β(x) g^β`. Then `E_g[F H²] = ∑_{β,γ} K_{βγ} H_β H_γ` with the real
kernel `K_{βγ} = E_g[F(g) g^{β + γ}]`, which is nonnegative since
`∑_{β,γ} K_{βγ} c_β c_γ = E_g[F(g) (∑_β c_β g^β)²] = ∫ F (∑_β c_β y^β)² dγ(y) ≥ 0`
(`SoS.Gaussian.expect_eq_integral`); a nonnegative kernel at polynomials is a sum of squares
(`SoS.isSumSq_kernel`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Reznick

variable {ι : Type*}

/-- `E[F (∑ₖ aₖ mₖ)²] = ∑ₖ ∑ₗ E[F mₖ mₗ] aₖ aₗ` for real polynomials `F, mₖ` and coefficients `aₖ`
in an `ℝ`-algebra. -/
private theorem expect_map_mul_sum_sq {R κ : Type*} [CommRing R] [Algebra ℝ R] [Fintype κ]
    (F : MvPolynomial ι ℝ) (m : κ → MvPolynomial ι ℝ) (a : κ → R) :
    Gaussian.expect (F.map (algebraMap ℝ R) * (∑ k, C (a k) * (m k).map (algebraMap ℝ R)) ^ 2) =
      ∑ k, ∑ l, algebraMap ℝ R (Gaussian.expect (F * m k * m l)) * a k * a l := by
  rw [sq, sum_mul_sum, mul_sum, Gaussian.expect_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum, Gaussian.expect_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have e : F.map (algebraMap ℝ R) * (C (a k) * (m k).map (algebraMap ℝ R) *
      (C (a l) * (m l).map (algebraMap ℝ R))) =
      C (a k * a l) * (F * m k * m l).map (algebraMap ℝ R) := by
    simp only [map_mul]
    ring
  rw [e, Gaussian.expect_C_mul, Gaussian.expect_map]
  ring

variable [Finite ι]

/-- If `F ≥ 0` everywhere, then `E_g[F(g) H(g)²]` is a sum of squares in the coefficients' own
indeterminates. -/
theorem isSumSq_expect_mul_sq {σ : Type*} {F : MvPolynomial ι ℝ} (hF : ∀ y, 0 ≤ eval y F)
    (H : MvPolynomial ι (MvPolynomial σ ℝ)) :
    IsSumSq (Gaussian.expect (F.map (algebraMap ℝ (MvPolynomial σ ℝ)) * H ^ 2)) := by
  classical
  have := Fintype.ofFinite ι
  let m : H.support → MvPolynomial ι ℝ := fun β ↦ monomial β.val 1
  let h : H.support → MvPolynomial σ ℝ := fun β ↦ H.coeff β.val
  let K : H.support → H.support → ℝ := fun β γ ↦ Gaussian.expect (F * m β * m γ)
  have hH : H = ∑ β, C (h β) * (m β).map (algebraMap ℝ (MvPolynomial σ ℝ)) := by
    conv_lhs => rw [H.as_sum]
    rw [← sum_coe_sort]
    refine sum_congr rfl fun β _ ↦ ?_
    simp [m, h, map_monomial, C_mul_monomial]
  have hK : ∀ β γ, K β γ = K γ β := fun β γ ↦ by simp only [K, mul_right_comm F]
  have hN : ∀ x : H.support → ℝ, 0 ≤ ∑ β, ∑ γ, K β γ * (x β * x γ) := fun x ↦ by
    have e := expect_map_mul_sum_sq F m x
    simp only [Algebra.algebraMap_self, map_id, RingHom.id_apply] at e
    have : ∑ β, ∑ γ, K β γ * (x β * x γ) = ∑ β, ∑ γ, Gaussian.expect (F * m β * m γ) * x β * x γ :=
      sum_congr rfl fun β _ ↦ sum_congr rfl fun γ _ ↦ by ring
    rw [this, ← e, Gaussian.expect_eq_integral]
    exact MeasureTheory.integral_nonneg fun y ↦ by
      simp only [map_mul, map_pow]
      exact mul_nonneg (hF y) (sq_nonneg _)
  have e : Gaussian.expect (F.map (algebraMap ℝ (MvPolynomial σ ℝ)) * H ^ 2) =
      ∑ β, ∑ γ, C (K β γ) * (h β * h γ) := by
    conv_lhs => rw [hH, expect_map_mul_sum_sq]
    refine sum_congr rfl fun β _ ↦ sum_congr rfl fun γ _ ↦ ?_
    rw [MvPolynomial.algebraMap_eq]
    ring
  rw [e]
  exact isSumSq_kernel hK hN h

end Reznick

end SoS
