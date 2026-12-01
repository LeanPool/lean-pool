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

public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Defs
public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentComparison

/-!
# Degrees and sizes for the product Bonami bound

For `s` multilinear `f_j(x) = ∑_S f̂_{j,S} ∏_{i ∈ S} xᵢ` with indeterminates `f̂_{j,S} = X (j, S)`:

* `∏_j W_c(f_j)` has degree `2s` and size at most `(1 + c)^{sn}`, `n = |ι|`.
* `E[∏_j f_j²]` has degree at most `2s` and size at most `4^{sn} ∏ᵢ bᵢ` when `|m i r| ≤ bᵢ` for
  `r ≤ 2s`.
-/

@[expose] public section

namespace SoS

namespace ProductBonami

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] {s : ℕ}

/-- `∏_j ∑_S c^{|S|} f̂_{j,S}²` has degree at most `2s`. -/
theorem totalDegree_prod_sum_C_mul_X_sq_le (c : ℝ) :
    (∏ j : Fin s, ∑ S : Finset ι, C (c ^ #S) * X (j, S) ^ 2 :
      MvPolynomial (Fin s × Finset ι) ℝ).totalDegree ≤ 2 * s := by
  refine (totalDegree_prod_le_of_le univ fun j _ ↦ totalDegree_finsetSum_le fun S _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow _ 2).le).trans_eq ?_
  rw [card_univ, Fintype.card_fin, mul_comm]

/-- `‖∏_j ∑_S c^{|S|} f̂_{j,S}²‖₁ ≤ (1 + c)^{sn}` for `c ≥ 0`, `n = |ι|`. -/
theorem coeffNorm1_prod_sum_C_mul_X_sq_le {c : ℝ} (hc : 0 ≤ c) :
    coeffNorm1 (∏ j : Fin s, ∑ S : Finset ι, C (c ^ #S) * X (j, S) ^ 2 :
      MvPolynomial (Fin s × Finset ι) ℝ) ≤ (1 + c) ^ (s * Fintype.card ι) := by
  have hsum : ∑ S : Finset ι, c ^ #S = (1 + c) ^ Fintype.card ι := by
    have := Finset.sum_pow_mul_eq_add_pow c 1 (univ : Finset ι)
    simp only [one_pow, mul_one, powerset_univ, card_univ] at this
    rw [this, add_comm]
  have hj : ∀ j : Fin s, coeffNorm1 (∑ S : Finset ι, C (c ^ #S) * X (j, S) ^ 2 :
      MvPolynomial (Fin s × Finset ι) ℝ) ≤ (1 + c) ^ Fintype.card ι := fun j ↦ by
    refine (coeffNorm1_sum_le _ _).trans (le_of_eq ?_)
    rw [← hsum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (pow_nonneg hc _)]
  refine (coeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun j _ ↦ coeffNorm1_nonneg _)
    fun j _ ↦ hj j).trans_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

omit [Fintype ι] in
/-- The polynomials `f_j = ∑_S f̂_{j,S} ∏_{i ∈ S} xᵢ`. -/
private noncomputable abbrev genF (j : Fin s) :
    MvPolynomial ι (MvPolynomial (Fin s × Finset ι) ℝ) :=
  ∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i

/-- `E[∏_j f_j²]` has degree at most `2s`. -/
theorem totalDegree_indepExpect_prod_sq_le (m : ι → ℕ → ℝ) :
    (indepExpect m (∏ j : Fin s, (∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i) ^ 2 :
      MvPolynomial ι (MvPolynomial (Fin s × Finset ι) ℝ))).totalDegree ≤ 2 * s := by
  have hf : ∀ (j : Fin s) β, ((genF (ι := ι) j).coeff β).totalDegree ≤ 1 := fun j β ↦ by
    classical
    rw [genF, coeff_sum]
    refine totalDegree_finsetSum_le fun S _ ↦ ?_
    rw [coeff_C_mul, prod_X_eq_monomial S fun i ↦ i, coeff_monomial]
    split_ifs
    · rw [mul_one]
      exact (totalDegree_X _).le
    · simp
  have hG := totalDegree_coeff_prod_le univ (F := fun j : Fin s ↦ genF (ι := ι) j ^ 2)
    (a := fun _ ↦ 2 * 1) fun j _ β ↦ totalDegree_coeff_pow_le (hf j) 2 β
  rw [indepExpect]
  refine totalDegree_finsetSum_le fun β _ ↦ (totalDegree_smul_le _ _).trans ((hG β).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_comm]

/-- `‖E[∏_j f_j²]‖₁ ≤ 4^{sn} ∏ᵢ bᵢ` when `|m i r| ≤ bᵢ` for `r ≤ 2s`, `n = |ι|`. -/
theorem coeffNorm1_indepExpect_prod_sq_le {m : ι → ℕ → ℝ} {b : ι → ℝ}
    (hb : ∀ i r, r ≤ 2 * s → |m i r| ≤ b i) :
    coeffNorm1 (indepExpect m (∏ j : Fin s, (∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i) ^ 2 :
      MvPolynomial ι (MvPolynomial (Fin s × Finset ι) ℝ))) ≤
        4 ^ (s * Fintype.card ι) * ∏ i, b i := by
  set G := ∏ j : Fin s, genF (ι := ι) j ^ 2
  have hdeg : ∀ β ∈ G.support, ∀ i, β i ≤ 2 * s := fun β hβ i ↦ by
    refine (le_degreeOf_of_mem_support i hβ).trans ((degreeOf_prod_le _ _ _).trans ?_)
    refine (sum_le_sum fun j _ ↦ (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left 2
      (degreeOf_le_iff.2 fun γ hγ ↦ le_one_of_mem_support_sum_C_mul_prod_X _ _ hγ i))).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_comm]
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ (abs_nonneg _).trans (hb i 0 (Nat.zero_le _))
  have hG : iterCoeffNorm1 G ≤ 4 ^ (s * Fintype.card ι) := by
    have hf : ∀ j : Fin s, iterCoeffNorm1 (genF (ι := ι) j) ≤ 2 ^ Fintype.card ι := fun j ↦ by
      refine (iterCoeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ ?_).trans_eq ?_
      · rw [prod_X_eq_monomial S fun i ↦ i, C_mul_monomial, mul_one, iterCoeffNorm1_monomial,
          coeffNorm1_X]
      · rw [card_univ, Fintype.card_finset, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    refine (iterCoeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun j _ ↦ iterCoeffNorm1_nonneg _)
      fun j _ ↦ iterCoeffNorm1_pow_le_of_le (hf j) 2).trans_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by
      norm_num, ← pow_mul]
    ring_nf
  rw [indepExpect]
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ β ∈ G.support, coeffNorm1 ((∏ i, m i (β i)) • G.coeff β)
      ≤ ∑ β ∈ G.support, (∏ i, b i) * coeffNorm1 (G.coeff β) := sum_le_sum fun β hβ ↦ by
        rw [coeffNorm1_smul, abs_prod]
        exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
          fun i _ ↦ hb i _ (hdeg β hβ i)) (coeffNorm1_nonneg _)
    _ = (∏ i, b i) * iterCoeffNorm1 G := by rw [iterCoeffNorm1, mul_sum]
    _ ≤ 4 ^ (s * Fintype.card ι) * ∏ i, b i := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hG (prod_nonneg fun i _ ↦ hb0 i)

end ProductBonami

end SoS
