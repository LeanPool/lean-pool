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

public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments.Basic

/-!
# Sizes for moments of polynomials

Size bounds for expectations `E[F]` (`SoS.momentExpect`) of polynomials `F` in `x` with
coefficients in `ℝ[a]`, in the norm `‖F‖₁ = ∑_β ‖F_β‖₁` (`SoS.iterCoeffNorm1`):

* `SoS.coeffNorm1_momentExpect_le`: `‖E F‖₁ ≤ B ‖F‖₁` when `|M β| ≤ B` on the monomials of `F`.
* `SoS.iterCoeffNorm1_iterPderiv_le`: `‖∂_I F‖₁ ≤ d^k ‖F‖₁` for `I : [k] → ι` and `F` of degree
  at most `d` in `x` (`SoS.iterPderiv`).
* `SoS.genericPoly A`: the polynomial `p = ∑_{α ∈ A} p_α x^α` with indeterminate coefficients
  `p_α = X α`, with `‖p‖₁ ≤ |A|`, and `‖E[(p - E p)^m]‖₁ ≤ B (|A| (1 + B))^m` when `|M β| ≤ B` for
  `|β| ≤ d m`, `|α| ≤ d` on `A` (`SoS.coeffNorm1_momentExpect_genericPoly_sub_pow_le`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} {M : (ι →₀ ℕ) → ℝ}

/-! ### Expectations and derivatives -/

/-- `‖E F‖₁ ≤ B ‖F‖₁` for `F` of degree at most `D` in `x`, when `|M β| ≤ B` for `|β| ≤ D`. -/
theorem coeffNorm1_momentExpect_le {σ : Type*} {B : ℝ} {D : ℕ}
    (hB : ∀ β : ι →₀ ℕ, β.degree ≤ D → |M β| ≤ B) {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    (hF : F.totalDegree ≤ D) : coeffNorm1 (momentExpect M F) ≤ B * iterCoeffNorm1 F := by
  rw [momentExpect, iterCoeffNorm1, mul_sum]
  refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun β hβ ↦ ?_)
  rw [coeffNorm1_smul]
  exact mul_le_mul_of_nonneg_right (hB β ((le_totalDegree hβ).trans hF)) (coeffNorm1_nonneg _)

/-- Iterated partial derivatives do not raise the degree. -/
theorem totalDegree_iterPderiv_le {R : Type*} [CommSemiring R] {d : ℕ} :
    ∀ {k : ℕ} (I : Fin k → ι) {F : MvPolynomial ι R}, F.totalDegree ≤ d →
      (iterPderiv I F).totalDegree ≤ d
  | 0, _, _, hF => hF
  | _ + 1, I, _, hF =>
    totalDegree_iterPderiv_le (Fin.tail I)
      (((totalDegree_pderiv_le _ _).trans tsub_le_self).trans hF)

/-- Iterated partial derivatives keep degree bounds on the coefficients. -/
theorem totalDegree_coeff_iterPderiv_le {σ R : Type*} [CommSemiring R] {a : ℕ} :
    ∀ {k : ℕ} (I : Fin k → ι) {F : MvPolynomial ι (MvPolynomial σ R)},
      (∀ β, (F.coeff β).totalDegree ≤ a) → ∀ β, ((iterPderiv I F).coeff β).totalDegree ≤ a
  | 0, _, _, hF => hF
  | _ + 1, I, _, hF =>
    totalDegree_coeff_iterPderiv_le (Fin.tail I) (totalDegree_coeff_pderiv_le hF _)

/-- `‖∂_I F‖₁ ≤ d^k ‖F‖₁` for `I : [k] → ι` and `F` of degree at most `d` in `x`. -/
theorem iterCoeffNorm1_iterPderiv_le {σ : Type*} {d : ℕ} :
    ∀ {k : ℕ} (I : Fin k → ι) {F : MvPolynomial ι (MvPolynomial σ ℝ)}, F.totalDegree ≤ d →
      iterCoeffNorm1 (iterPderiv I F) ≤ d ^ k * iterCoeffNorm1 F
  | 0, _, F, _ => (one_mul (iterCoeffNorm1 F)).symm.le
  | k + 1, I, F, hF => by
    refine (iterCoeffNorm1_iterPderiv_le (Fin.tail I)
      (((totalDegree_pderiv_le _ _).trans tsub_le_self).trans hF)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (iterCoeffNorm1_pderiv_le hF _) (by positivity)

/-! ### Polynomials with indeterminate coefficients -/

/-- The polynomial `∑_{α ∈ A} p_α x^α` with indeterminate coefficients `p_α = X α`. -/
noncomputable def genericPoly (A : Finset (ι →₀ ℕ)) : MvPolynomial ι (MvPolynomial (ι →₀ ℕ) ℝ) :=
  ∑ α ∈ A, monomial α (X α)

variable {A : Finset (ι →₀ ℕ)}

/-- `∑_{α ∈ A} p_α x^α` has degree at most `d` in `x` when every `|α| ≤ d`. -/
theorem totalDegree_genericPoly_le {d : ℕ} (hA : ∀ α ∈ A, α.degree ≤ d) :
    (genericPoly A).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun α hα ↦ (totalDegree_monomial_le _ _).trans (hA α hα)

/-- The coefficients of `∑_{α ∈ A} p_α x^α` have degree at most `1` in the indeterminates. -/
theorem totalDegree_coeff_genericPoly_le (A : Finset (ι →₀ ℕ)) (β : ι →₀ ℕ) :
    ((genericPoly A).coeff β).totalDegree ≤ 1 := by
  classical
  rw [genericPoly, coeff_sum]
  refine totalDegree_finsetSum_le fun α _ ↦ ?_
  rw [coeff_monomial]
  split_ifs
  · exact (totalDegree_X _).le
  · simp

/-- `‖∑_{α ∈ A} p_α x^α‖₁ ≤ |A|`. -/
theorem iterCoeffNorm1_genericPoly_le (A : Finset (ι →₀ ℕ)) :
    iterCoeffNorm1 (genericPoly A) ≤ A.card :=
  (iterCoeffNorm1_sum_le_card_mul _ _ (b := 1) fun α _ ↦ by
    rw [iterCoeffNorm1_monomial, coeffNorm1_X]).trans_eq (mul_one _)

/-- The coefficients of `p - E p` have degree at most `1`, for `p = ∑_{α ∈ A} p_α x^α`. -/
private theorem totalDegree_coeff_genericPoly_sub_le (β : ι →₀ ℕ) :
    ((genericPoly A - C (momentExpect M (genericPoly A))).coeff β).totalDegree ≤ 1 := by
  classical
  rw [← lcoeff_apply, map_sub, lcoeff_apply, lcoeff_apply, coeff_C]
  refine (totalDegree_sub_le_of_le (totalDegree_coeff_genericPoly_le A β) ?_).trans_eq
    (max_self 1)
  split_ifs
  · exact totalDegree_momentExpect_le (totalDegree_coeff_genericPoly_le A)
  · simp

/-- `E[(p - E p)^m]` has degree at most `m`, for `p = ∑_{α ∈ A} p_α x^α`. -/
theorem totalDegree_momentExpect_genericPoly_sub_pow_le (A : Finset (ι →₀ ℕ)) (m : ℕ) :
    (momentExpect M ((genericPoly A - C (momentExpect M (genericPoly A))) ^ m)).totalDegree ≤
      m :=
  totalDegree_momentExpect_le fun β ↦ (totalDegree_coeff_pow_le
    totalDegree_coeff_genericPoly_sub_le m β).trans_eq (mul_one m)

/-- `‖E[(p - E p)^m]‖₁ ≤ B (|A| (1 + B))^m` for `p = ∑_{α ∈ A} p_α x^α` with every `|α| ≤ d`,
when `|M β| ≤ B` for `|β| ≤ D` and `d m ≤ D`. -/
theorem coeffNorm1_momentExpect_genericPoly_sub_pow_le {d : ℕ} (hA : ∀ α ∈ A, α.degree ≤ d)
    {B : ℝ} {D m : ℕ} (hB : ∀ β : ι →₀ ℕ, β.degree ≤ D → |M β| ≤ B) (hm : d * m ≤ D) :
    coeffNorm1 (momentExpect M ((genericPoly A - C (momentExpect M (genericPoly A))) ^ m)) ≤
      B * (A.card * (1 + B)) ^ m := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  obtain _ | m := m
  · rw [pow_zero, pow_zero, mul_one, momentExpect_one, algebraMap_eq, coeffNorm1_C]
    exact hB 0 (by simp)
  have hp := totalDegree_genericPoly_le hA
  have hE : coeffNorm1 (momentExpect M (genericPoly A)) ≤ B * A.card :=
    (coeffNorm1_momentExpect_le hB
      (hp.trans ((Nat.le_mul_of_pos_right d m.succ_pos).trans hm))).trans
      (mul_le_mul_of_nonneg_left (iterCoeffNorm1_genericPoly_le A) hB0)
  have hU : iterCoeffNorm1 (genericPoly A - C (momentExpect M (genericPoly A))) ≤
      A.card * (1 + B) :=
    (iterCoeffNorm1_sub_le_of_le (iterCoeffNorm1_genericPoly_le A)
      ((iterCoeffNorm1_C _).trans_le hE)).trans_eq (by ring)
  exact (coeffNorm1_momentExpect_le hB ((totalDegree_pow_le_of_le _
    ((totalDegree_sub_C_le _ _).trans hp)).trans ((Nat.mul_comm _ _).trans_le hm))).trans
    (mul_le_mul_of_nonneg_left (iterCoeffNorm1_pow_le_of_le hU _) hB0)

end SoS
