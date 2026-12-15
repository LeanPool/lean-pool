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

public import LeanPool.SumOfSquares.Toolkit.Product.Space

/-!
# Substituting noise, degrees and sizes

For a finite probability space `(Ω, μ)` (`SoS.FinProb`) and the truth table `f(w) = X w`:

* `SoS.FinProb.sum_kT_mul_kT`: `T_a T_b = T_{ab}` on one coordinate, so substituting `T_η f` for
  `f` in `T_ρ f` gives `T_{ρη} f` (`SoS.FinProb.aeval_noise`).
* `SoS.FinProb.aeval_expect`: substitution commutes with averages.
* Degrees and sizes: `op k p` is linear with `‖op k p‖₁ ≤ ∏ᵢ ∑_w |kᵢ(pᵢ, w)|`
  (`SoS.Product.totalDegree_op_le`, `SoS.Product.coeffNorm1_op_le`), and averages with weights
  summing to `1` do not increase degrees or sizes (`SoS.FinProb.totalDegree_expect_le`,
  `SoS.FinProb.coeffNorm1_expect_le`).
* `Q`, `Q_E`, `A_{S,z}`, and `A_{S,z}(T_η f)` are quadratic forms, and the first three are sums
  of squares (`SoS.FinProb.isSumSq_normSq`, `SoS.FinProb.totalDegree_derivSq_noise_le`, …).
* The rows of `Eᵢ`, `I`, and `T_ρ` (`0 ≤ ρ ≤ 1`) have absolute sum `1`, and those of `Lᵢ` at
  most `2`. So `‖Q‖₁ ≤ 1`, `‖T_ρ f(x)‖₁ ≤ 1`, `‖L_S f(x)‖₁ ≤ 2^{|S|}`, `‖A_{S,z}‖₁ ≤ 4^{|S|}`, and
  `‖Q_E‖₁ ≤ 4^{|E|}` (`SoS.FinProb.coeffNorm1_normSq_le`, `SoS.FinProb.coeffNorm1_noise_le`,
  `SoS.FinProb.coeffNorm1_deriv_le`, `SoS.FinProb.coeffNorm1_derivSq_le`,
  `SoS.FinProb.coeffNorm1_esSq_le`). Since `Lᵢ T_η = η Lᵢ`, after substituting `T_η f` for `f`,
  `‖A_{S,z}(T_η f)‖₁ ≤ (4 η²)^{|S|}` for `0 ≤ η ≤ 1` (`SoS.FinProb.coeffNorm1_derivSq_noise_le`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Product

variable {ι Ω α : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

theorem totalDegree_op_le (k : ι → α → Ω → ℝ) (p : ι → α) : (op k p).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_C_mul_le _ _).trans_eq (totalDegree_X _)

theorem coeffNorm1_op_le (k : ι → α → Ω → ℝ) (p : ι → α) :
    coeffNorm1 (op k p) ≤ ∏ i, ∑ w, |k i (p i) w| := by
  refine (coeffNorm1_sum_le _ _).trans (le_of_eq ?_)
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_prod]

/-- `‖op k p‖₁ ≤ c^{|S|}` when the rows of the kernels have absolute sums at most `c` on `S` and
at most `1` off `S`. -/
theorem coeffNorm1_op_le_pow (k : ι → α → Ω → ℝ) (p : ι → α) (S : Finset ι) {c : ℝ}
    (hS : ∀ i ∈ S, ∑ w, |k i (p i) w| ≤ c) (hSc : ∀ i ∉ S, ∑ w, |k i (p i) w| ≤ 1) :
    coeffNorm1 (op k p) ≤ c ^ S.card := by
  refine (coeffNorm1_op_le k p).trans ?_
  calc ∏ i, ∑ w, |k i (p i) w| ≤ ∏ i, (if i ∈ S then c else 1) :=
        prod_le_prod₀ (fun i _ ↦ sum_nonneg fun w _ ↦ abs_nonneg _) fun i _ ↦ by
          split_ifs with hi
          · exact hS i hi
          · exact hSc i hi
    _ = c ^ S.card := by rw [prod_ite_mem, univ_inter, prod_const]

omit [DecidableEq ι] in
/-- `∑_S x^{|S|} = (1 + x)^n` over the subsets `S` of `ι`, `n = |ι|`. -/
theorem sum_pow_card (x : ℝ) : ∑ S : Finset ι, x ^ S.card = (1 + x) ^ Fintype.card ι := by
  have h := Fintype.sum_pow_mul_eq_add_pow ι x 1
  simp only [one_pow, mul_one] at h
  rw [h, add_comm]

end Product

namespace FinProb

open Product

variable {Ω ι σ τ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-- `T_a T_b = T_{ab}` on one coordinate. -/
theorem sum_kT_mul_kT (a b : ℝ) (x w : Ω) :
    ∑ v, P.kT a x v * P.kT b v w = P.kT (a * b) x w := by
  simp only [kT, kAvg, kL, kId, mul_add, add_mul, sum_add_distrib, mul_sub, sub_mul,
    sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, ← mul_sum, P.sum_eq_one]
  ring

/-- **Composing noise**: substituting `T_η f` for `f` in `T_ρ f` gives `T_{ρη} f`. -/
theorem aeval_noise (ρ η : ℝ) (x : ι → Ω) :
    aeval (fun w ↦ P.noise η w) (P.noise ρ x) = P.noise (ρ * η) x := by
  unfold noise
  rw [aeval_op]
  congr 1
  funext i a w
  exact P.sum_kT_mul_kT ρ η a w

omit [DecidableEq Ω] in
/-- Substitution commutes with averages. -/
theorem aeval_expect (φ : σ → MvPolynomial τ ℝ) (F : (ι → Ω) → MvPolynomial σ ℝ) :
    aeval φ (P.expect F) = P.expect (fun x ↦ aeval φ (F x)) := by
  simp only [expect, avg, map_sum, map_mul, aeval_C, algebraMap_eq]

omit [DecidableEq Ω] in
theorem totalDegree_expect_le {F : (ι → Ω) → MvPolynomial σ ℝ} {d : ℕ}
    (h : ∀ x, (F x).totalDegree ≤ d) : (P.expect F).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun x _ ↦ (totalDegree_C_mul_le _ _).trans (h x)

omit [DecidableEq Ω] in
theorem coeffNorm1_expect_le {F : (ι → Ω) → MvPolynomial σ ℝ} {Z : ℝ}
    (h : ∀ x, coeffNorm1 (F x) ≤ Z) : coeffNorm1 (P.expect F) ≤ Z := by
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ x : ι → Ω, coeffNorm1 (C (∏ i, P.μ (x i)) * F x)
      ≤ ∑ x : ι → Ω, (∏ i, P.μ (x i)) * Z := sum_le_sum fun x _ ↦ by
        rw [coeffNorm1_C_mul, abs_of_nonneg (prod_nonneg fun i _ ↦ P.nonneg _)]
        exact mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun i _ ↦ P.nonneg _)
    _ = Z := by rw [← sum_mul, P.sum_prod_μ, one_mul]

/-- Each noise kernel row has absolute sum `1`, for `0 ≤ ρ ≤ 1`. -/
theorem sum_abs_kT {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : Ω) : ∑ w, |P.kT ρ x w| = 1 := by
  have hnn : ∀ w, 0 ≤ P.kT ρ x w := fun w ↦ by
    simp only [kT, kAvg, kL, kId]
    split_ifs <;> nlinarith [P.nonneg w]
  simp only [abs_of_nonneg (hnn _)]
  simp only [kT, kAvg, kL, kId, sum_add_distrib, mul_sub, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, P.sum_eq_one]
  ring

/-- `‖T_ρ f(x)‖₁ ≤ 1` for `0 ≤ ρ ≤ 1`. -/
theorem coeffNorm1_noise_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : ι → Ω) :
    coeffNorm1 (P.noise ρ x) ≤ 1 :=
  (coeffNorm1_op_le _ _).trans (le_of_eq (by simp [P.sum_abs_kT h0 h1]))

/-! ### Degrees and sums of squares -/

omit [DecidableEq Ω] in
theorem isSumSq_normSq : IsSumSq (P.normSq (ι := ι)) :=
  isSumSq_avg _ P.nonneg fun _ ↦ IsSumSq.sq _

theorem isSumSq_esSq (E : Finset ι) : IsSumSq (P.esSq E) :=
  isSumSq_avg _ P.nonneg fun _ ↦ IsSumSq.sq _

theorem isSumSq_derivSq (S : Finset ι) (z : ι → Ω) : IsSumSq (P.derivSq S z) :=
  isSumSq_avg _ P.nonneg fun _ ↦ IsSumSq.sq _

theorem totalDegree_noise_le (ρ : ℝ) (x : ι → Ω) : (P.noise ρ x).totalDegree ≤ 1 :=
  totalDegree_op_le _ x

theorem totalDegree_deriv_le (S : Finset ι) (x : ι → Ω) : (P.deriv S x).totalDegree ≤ 1 :=
  totalDegree_op_le _ x

omit [DecidableEq Ω] in
theorem totalDegree_normSq_le : (P.normSq (ι := ι)).totalDegree ≤ 2 :=
  P.totalDegree_expect_le fun x ↦ (totalDegree_X_pow x 2).le

theorem totalDegree_esSq_le (E : Finset ι) : (P.esSq E).totalDegree ≤ 2 :=
  P.totalDegree_expect_le fun x ↦ totalDegree_pow_le_of_le 2 (totalDegree_op_le _ x)

theorem totalDegree_derivSq_le (S : Finset ι) (z : ι → Ω) : (P.derivSq S z).totalDegree ≤ 2 :=
  P.totalDegree_expect_le fun _ ↦ totalDegree_pow_le_of_le 2 (P.totalDegree_deriv_le S _)

/-- `A_{S,z}(T_η f)` is a quadratic form. -/
theorem totalDegree_derivSq_noise_le (η : ℝ) (S : Finset ι) (z : ι → Ω) :
    (aeval (fun w ↦ P.noise η w) (P.derivSq S z)).totalDegree ≤ 2 := by
  rw [derivSq, P.aeval_expect]
  refine P.totalDegree_expect_le fun y ↦ ?_
  rw [map_pow, deriv]
  unfold noise
  rw [aeval_op]
  exact totalDegree_pow_le_of_le 2 (totalDegree_op_le _ _)

/-! ### Sizes -/

theorem sum_abs_kId (a : Ω) : ∑ w, |(kId a w : ℝ)| = 1 := by
  simp only [kId, apply_ite abs, abs_one, abs_zero, sum_ite_eq, mem_univ, ↓reduceIte]

omit [DecidableEq Ω] in
theorem sum_abs_kAvg (a : Ω) : ∑ w, |P.kAvg a w| = 1 := by
  simp only [kAvg, abs_of_nonneg (P.nonneg _), P.sum_eq_one]

/-- Each row of the kernel of `Lᵢ = I - Eᵢ` has absolute sum at most `2`. -/
theorem sum_abs_kL_le (a : Ω) : ∑ w, |P.kL a w| ≤ 2 :=
  calc ∑ w, |P.kL a w| ≤ ∑ w, (|kId a w| + |P.kAvg a w|) := sum_le_sum fun w _ ↦ abs_sub _ _
    _ = 2 := by rw [sum_add_distrib, sum_abs_kId, P.sum_abs_kAvg]; norm_num

/-- `Lᵢ T_ρ = ρ Lᵢ` on one coordinate. -/
theorem sum_kL_mul_kT (ρ : ℝ) (a w : Ω) : ∑ v, P.kL a v * P.kT ρ v w = ρ * P.kL a w := by
  have h : ∀ v, P.kL a v * P.kT ρ v w = P.kT 1 a v * P.kT ρ v w - P.kT 0 a v * P.kT ρ v w :=
    fun v ↦ by simp only [kT, kAvg]; ring
  rw [sum_congr rfl fun v _ ↦ h v, sum_sub_distrib, P.sum_kT_mul_kT, P.sum_kT_mul_kT]
  simp only [kT, kAvg]
  ring

omit [DecidableEq Ω] in
theorem coeffNorm1_normSq_le : coeffNorm1 (P.normSq (ι := ι)) ≤ 1 :=
  P.coeffNorm1_expect_le fun _ ↦ (coeffNorm1_X_pow _ 2).le

/-- `‖L_S f(x)‖₁ ≤ 2^{|S|}`. -/
theorem coeffNorm1_deriv_le (S : Finset ι) (x : ι → Ω) : coeffNorm1 (P.deriv S x) ≤ 2 ^ S.card :=
  coeffNorm1_op_le_pow _ x S (fun i hi ↦ by simp only [hi, ↓reduceIte]; exact P.sum_abs_kL_le _)
    fun i hi ↦ by simp only [hi, ↓reduceIte]; exact (sum_abs_kId _).le

/-- `‖f^{=E}(x)‖₁ ≤ 2^{|E|}`. -/
theorem coeffNorm1_esPart_le (E : Finset ι) (x : ι → Ω) :
    coeffNorm1 (P.esPart E x) ≤ 2 ^ E.card :=
  coeffNorm1_op_le_pow _ x E (fun i hi ↦ by simp only [hi, ↓reduceIte]; exact P.sum_abs_kL_le _)
    fun i hi ↦ by simp only [hi, ↓reduceIte]; exact (P.sum_abs_kAvg _).le

/-- `‖A_{S,z}‖₁ ≤ 4^{|S|}`. -/
theorem coeffNorm1_derivSq_le (S : Finset ι) (z : ι → Ω) :
    coeffNorm1 (P.derivSq S z) ≤ 4 ^ S.card :=
  P.coeffNorm1_expect_le fun _ ↦ (coeffNorm1_pow_le_of_le (P.coeffNorm1_deriv_le S _) 2).trans_eq
    (by rw [pow_right_comm]; norm_num)

/-- `‖Q_E‖₁ ≤ 4^{|E|}`. -/
theorem coeffNorm1_esSq_le (E : Finset ι) : coeffNorm1 (P.esSq E) ≤ 4 ^ E.card :=
  P.coeffNorm1_expect_le fun _ ↦ (coeffNorm1_pow_le_of_le (P.coeffNorm1_esPart_le E _) 2).trans_eq
    (by rw [pow_right_comm]; norm_num)

/-- `‖(L_S T_η f)(x)‖₁ ≤ (2η)^{|S|}`, for `0 ≤ η ≤ 1`. -/
theorem coeffNorm1_deriv_noise_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (S : Finset ι)
    (x : ι → Ω) : coeffNorm1 (aeval (fun w ↦ P.noise η w) (P.deriv S x)) ≤ (2 * η) ^ S.card := by
  rw [deriv]
  unfold noise
  rw [aeval_op]
  refine coeffNorm1_op_le_pow _ x S (fun i hi ↦ ?_) fun i hi ↦ ?_
  · simp only [hi, ↓reduceIte, P.sum_kL_mul_kT, abs_mul, abs_of_nonneg h0, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (P.sum_abs_kL_le (x i)) h0]
  · simp only [hi, ↓reduceIte, kId, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ]
    exact (P.sum_abs_kT h0 h1 _).le

/-- `‖A_{S,z}(T_η f)‖₁ ≤ (4 η²)^{|S|}`, for `0 ≤ η ≤ 1`. -/
theorem coeffNorm1_derivSq_noise_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (S : Finset ι)
    (z : ι → Ω) :
    coeffNorm1 (aeval (fun w ↦ P.noise η w) (P.derivSq S z)) ≤ (4 * η ^ 2) ^ S.card := by
  rw [derivSq, P.aeval_expect]
  refine P.coeffNorm1_expect_le fun y ↦ ?_
  rw [map_pow]
  exact (coeffNorm1_pow_le_of_le (P.coeffNorm1_deriv_noise_le h0 h1 S _) 2).trans_eq
    (by rw [pow_right_comm]; ring)

end FinProb

end SoS
