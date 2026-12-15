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

public import LeanPool.SumOfSquares.Toolkit.Product.Noise

/-!
# Restrictions control derivatives

For a finite probability space `(Ω, μ)` and the truth table `f(w) = X w` of a function on `Ω^ι`,
with `Q = E f²` (`SoS.FinProb.normSq`) and `R_{S,z} = E_y f(z_S, y_{S^c})²`
(`SoS.FinProb.restrSq`), the globalness hypotheses (`SoS.FinProb.globalSystem`) are
`r^{2|S|} Q - R_{S,z} ≥ 0`, for all `S ⊆ ι` and points `z`.

* **Restrictions control derivatives** (`SoS.Derives.derivSq_le_normSq`): for `r ≥ 0`, the
  hypotheses prove `A_{S,z} ≤ (4 r²)^{|S|} Q`, with `A_{S,z} = E_y (L_S f)(z_S, y_{S^c})²`
  (`SoS.FinProb.derivSq`), in degree `2`, with at most one hypothesis in each term of the proof, and
  size
  `4^{|S|} (r^{2|S|} + 3)`.

**Proof.** Let `d = |S|`, and let `ξ = (J, w)` range over the sets `J ⊆ S` and the points `w`,
with weights `m_ξ = ∏ᵢ μ(wᵢ)` of total `2^d`. Put `z(ξ) = (w_J, z_{J^c})` and
`v_ξ(y) = (-1)^{|J|} f(z(ξ)_S, y_{S^c})`. Expanding `∏_{i ∈ S} ([xᵢ = wᵢ] - μ(wᵢ))` over the sets
`J ⊆ S` gives `(L_S f)(z_S, y_{S^c}) = ∑_ξ m_ξ v_ξ(y)`. The variance identity
`(∑_ξ m_ξ v_ξ)² = 2^d ∑_ξ m_ξ v_ξ² - ∑_{ξ, ξ'} (m_ξ m_ξ' / 2) (v_ξ - v_ξ')²` and
`E_y v_ξ(y)² = R_{S,z(ξ)}` give
`(4 r²)^d Q - A_{S,z} = ∑_ξ 2^d m_ξ (r^{2d} Q - R_{S,z(ξ)}) +`
`E_y ∑_{ξ, ξ'} (m_ξ m_ξ' / 2) (v_ξ(y) - v_ξ'(y))²`.
The first part combines the hypotheses at the pairs `(S, z(ξ))` with nonnegative weights, in size
at most `4^d (r^{2d} + 1)` since `‖Q‖₁ ≤ 1` and `‖R_{S,z}‖₁ ≤ 1`. The second is a sum of squares
of degree `2` and `‖·‖₁ ≤ 2 · 4^d`, since `‖(v_ξ - v_ξ')²‖₁ ≤ 4`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

section Weights

variable {κ σ : Type*}

/-- `‖∑_k c_k F_k‖₁ ≤ (∑_k c_k) B` for weights `c_k ≥ 0` and `‖F_k‖₁ ≤ B`. -/
private theorem coeffNorm1_sum_C_mul_le (s : Finset κ) {c : κ → ℝ} (hc : ∀ k ∈ s, 0 ≤ c k)
    {F : κ → MvPolynomial σ ℝ} {B : ℝ} (hF : ∀ k ∈ s, coeffNorm1 (F k) ≤ B) :
    coeffNorm1 (∑ k ∈ s, C (c k) * F k) ≤ (∑ k ∈ s, c k) * B := by
  refine (coeffNorm1_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun k hk ↦ ?_
  rw [coeffNorm1_C_mul, abs_of_nonneg (hc k hk)]
  exact mul_le_mul_of_nonneg_left (hF k hk) (hc k hk)

/-- **The variance identity** for weights `m` of total `M = ∑_k m_k`:
`(∑_k m_k v_k)² = M ∑_k m_k v_k² - ∑_{k, k'} (m_k m_{k'} / 2) (v_k - v_{k'})²`. -/
private theorem sq_sum_eq (s : Finset κ) (m : κ → ℝ) (v : κ → MvPolynomial σ ℝ) :
    (∑ k ∈ s, C (m k) * v k) ^ 2 = C (∑ k ∈ s, m k) * ∑ k ∈ s, C (m k) * v k ^ 2 -
      ∑ k ∈ s, ∑ k' ∈ s, C (m k * m k' / 2) * (v k - v k') ^ 2 := by
  have e : ∑ k ∈ s, ∑ k' ∈ s, C (m k * m k' / 2) * (v k - v k') ^ 2 =
      C (1 / 2 : ℝ) * ∑ k ∈ s, ∑ k' ∈ s, C (m k) * C (m k') * ((v k - v k') * (v k - v k')) := by
    simp only [mul_sum]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun k' _ ↦ by
      rw [show m k * m k' / 2 = 1 / 2 * (m k * m k') by ring, map_mul, map_mul]
      ring
  rw [e, ← two_mul_chebyshev s (fun k ↦ C (m k)) v v, map_sum]
  have h2 : C (1 / 2 : ℝ) * (2 : MvPolynomial σ ℝ) = 1 := by
    rw [← map_ofNat C 2, ← C_mul]
    norm_num
  simp only [sq]
  linear_combination ((∑ k ∈ s, C (m k)) * (∑ k ∈ s, C (m k) * (v k * v k)) -
    (∑ k ∈ s, C (m k) * v k) * ∑ k ∈ s, C (m k) * v k) * h2

end Weights

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-- The globalness hypotheses `r^{2|S|} Q - R_{S,z} ≥ 0`, for all `S ⊆ ι` and points `z`, with
`Q = ‖f‖₂²` and `R_{S,z} = ‖f_{S→z}‖₂²`. -/
noncomputable def globalSystem (r : ℝ) : System (ι → Ω) :=
  System.ineqs (Set.range fun Sz : Finset ι × (ι → Ω) ↦
    C (r ^ (2 * Sz.1.card)) * P.normSq - P.restrSq Sz.1 Sz.2)

/-! ### Averages of the truth table -/

omit [DecidableEq Ω] in
/-- The hypothesis at `(S, z)` has `‖·‖₁ ≤ r^{2|S|} + 1` and degree at most `2`. -/
private theorem constraint_bounds {r : ℝ} (hr : 0 ≤ r) (S : Finset ι) (z : ι → Ω) :
    coeffNorm1 (C (r ^ (2 * S.card)) * P.normSq - P.restrSq S z) ≤ r ^ (2 * S.card) + 1 ∧
      (C (r ^ (2 * S.card)) * P.normSq - P.restrSq S z).totalDegree ≤ 2 := by
  have hR : coeffNorm1 (P.restrSq S z) ≤ 1 :=
    P.coeffNorm1_expect_le fun _ ↦ (coeffNorm1_X_pow _ 2).le
  have dR : (P.restrSq S z).totalDegree ≤ 2 :=
    P.totalDegree_expect_le fun _ ↦ (totalDegree_X_pow _ 2).le
  have hr' : 0 ≤ r ^ (2 * S.card) := pow_nonneg hr _
  refine ⟨coeffNorm1_sub_le_of_le ?_ hR, totalDegree_sub_le_of_le
    ((totalDegree_C_mul_le _ _).trans P.totalDegree_normSq_le) dR⟩
  rw [coeffNorm1_C_mul, abs_of_nonneg hr']
  exact mul_le_of_le_one_right hr' P.coeffNorm1_normSq_le

/-! ### Expanding the derivative -/

/-- `E_w f(w_J, x_{J^c}) = ∏_{i ∈ J} Eᵢ f(x)`. -/
private theorem expect_X_piecewise (J : Finset ι) (x : ι → Ω) :
    P.expect (fun w ↦ X (J.piecewise w x)) = op (fun i ↦ if i ∈ J then P.kAvg else kId) x := by
  have h : ∀ w : ι → Ω, (X (J.piecewise w x) : MvPolynomial (ι → Ω) ℝ) =
      ∑ w' : ι → Ω, C (∏ i, kId (J.piecewise w x i) (w' i)) * X w' := fun w ↦ (op_kId _).symm
  simp only [expect, avg, op, h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w' _ ↦ ?_
  simp only [← mul_assoc, ← map_mul]
  rw [← sum_mul, ← map_sum]
  congr 2
  have hi : ∀ i, (if i ∈ J then P.kAvg else kId) (x i) (w' i) =
      ∑ b, P.μ b * kId (if i ∈ J then b else x i) (w' i) := fun i ↦ by
    by_cases hJ : i ∈ J
    · simp [hJ, kAvg, kId]
    · simp [hJ, ← sum_mul, P.sum_eq_one]
  rw [prod_congr rfl fun i _ ↦ hi i, Fintype.prod_sum]
  exact sum_congr rfl fun w _ ↦ (prod_mul_distrib ..).symm

/-- **Expanding the derivative**: `L_S f(x) = ∑_{J ⊆ S} (-1)^{|J|} E_w f(w_J, x_{J^c})`. -/
private theorem deriv_eq_sum_expect (S : Finset ι) (x : ι → Ω) :
    P.deriv S x = ∑ J ∈ S.powerset,
      C ((-1 : ℝ) ^ J.card) * P.expect (fun w ↦ X (J.piecewise w x)) := by
  simp only [P.expect_X_piecewise]
  rw [deriv, show (fun i ↦ if i ∈ S then P.kL else kId) =
      fun i a w ↦ (if i ∈ S then -P.kAvg a w else 0) + kId a w from by
    funext i a w
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, kL, kAvg]
      ring
    · simp [hi], op_add]
  rw [← sum_subset (subset_univ S.powerset)]
  · refine sum_congr rfl fun J hJ ↦ ?_
    have hJS := mem_powerset.1 hJ
    have hc : (-1 : ℝ) ^ J.card = ∏ i, (if i ∈ J then (-1 : ℝ) else 1) := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [hc, ← op_smul]
    congr 1
    funext i a w
    by_cases hi : i ∈ J
    · simp [hi, hJS hi]
    · simp [hi]
  · intro J _ hJ
    obtain ⟨j, hjJ, hjS⟩ := not_subset.1 fun h ↦ hJ (mem_powerset.2 h)
    exact op_eq_zero (j := j) (fun a w ↦ by simp [hjJ, hjS]) x

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private theorem piecewise_piecewise_of_subset {J S : Finset ι} (hJ : J ⊆ S) (w z y : ι → Ω) :
    J.piecewise w (S.piecewise z y) = S.piecewise (J.piecewise w z) y := by
  funext i
  by_cases h1 : i ∈ J
  · simp [h1, hJ h1]
  · by_cases h2 : i ∈ S <;> simp [h1, h2]

/-! ### The pairs `ξ = (J, w)` -/

/-- The weight `m_ξ = ∏ᵢ μ(wᵢ)` of `ξ = (J, w)`. -/
private noncomputable def wt (ξ : Finset ι × (ι → Ω)) : ℝ := ∏ i, P.μ (ξ.2 i)

/-- `v_ξ(y) = (-1)^{|J|} f(z(ξ)_S, y_{S^c})` for `ξ = (J, w)`, with `z(ξ) = (w_J, z_{J^c})`. -/
private noncomputable def sgnVal (S : Finset ι) (z : ι → Ω) (ξ : Finset ι × (ι → Ω))
    (y : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  C ((-1 : ℝ) ^ ξ.1.card) * X (S.piecewise (ξ.1.piecewise ξ.2 z) y)

/-- The sum of squares `E_y ∑_{ξ, ξ'} (m_ξ m_ξ' / 2) (v_ξ(y) - v_ξ'(y))²`. -/
private noncomputable def sqPart (S : Finset ι) (z : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  P.expect fun y ↦ ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)),
    ∑ ξ' ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)),
      C (P.wt ξ * P.wt ξ' / 2) * (sgnVal S z ξ y - sgnVal S z ξ' y) ^ 2

omit [DecidableEq Ω] [DecidableEq ι] in
private theorem wt_nonneg (ξ : Finset ι × (ι → Ω)) : 0 ≤ P.wt ξ :=
  prod_nonneg fun _ _ ↦ P.nonneg _

omit [DecidableEq Ω] in
private theorem sum_wt (S : Finset ι) :
    ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), P.wt ξ = 2 ^ S.card := by
  simp [wt, sum_product, P.sum_prod_μ]

/-- `(L_S f)(z_S, y_{S^c}) = ∑_ξ m_ξ v_ξ(y)`. -/
private theorem deriv_piecewise_eq_sum (S : Finset ι) (z y : ι → Ω) :
    P.deriv S (S.piecewise z y) =
      ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), C (P.wt ξ) * sgnVal S z ξ y := by
  rw [P.deriv_eq_sum_expect, sum_product]
  refine sum_congr rfl fun J hJ ↦ ?_
  rw [expect, avg, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [piecewise_piecewise_of_subset (mem_powerset.1 hJ)]
  simp only [wt, sgnVal]
  ring

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private theorem sgnVal_sq (S : Finset ι) (z : ι → Ω) (ξ : Finset ι × (ι → Ω)) (y : ι → Ω) :
    sgnVal S z ξ y ^ 2 = X (S.piecewise (ξ.1.piecewise ξ.2 z) y) ^ 2 := by
  rw [sgnVal, mul_pow, ← map_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, map_one, one_mul]

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private theorem coeffNorm1_sgnVal (S : Finset ι) (z : ι → Ω) (ξ : Finset ι × (ι → Ω))
    (y : ι → Ω) : coeffNorm1 (sgnVal S z ξ y) = 1 := by
  rw [sgnVal, coeffNorm1_C_mul, coeffNorm1_X, abs_pow, abs_neg, abs_one, one_pow, one_mul]

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private theorem totalDegree_sgnVal_le (S : Finset ι) (z : ι → Ω) (ξ : Finset ι × (ι → Ω))
    (y : ι → Ω) : (sgnVal S z ξ y).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans_eq (totalDegree_X _)

/-! ### The identity -/

/-- `A_{S,z} = 2^d ∑_ξ m_ξ R_{S,z(ξ)} - E_y ∑_{ξ, ξ'} (m_ξ m_ξ' / 2) (v_ξ(y) - v_ξ'(y))²`. -/
private theorem derivSq_eq (S : Finset ι) (z : ι → Ω) :
    P.derivSq S z = C ((2 : ℝ) ^ S.card) * ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)),
      C (P.wt ξ) * P.restrSq S (ξ.1.piecewise ξ.2 z) - P.sqPart S z := by
  simp only [derivSq, P.deriv_piecewise_eq_sum, sq_sum_eq, P.sum_wt, sgnVal_sq, sqPart, restrSq,
    expect]
  rw [avg_sub, avg_mul_left, avg_sum]
  simp only [avg_mul_left]

private theorem main_eq (r : ℝ) (S : Finset ι) (z : ι → Ω) :
    C ((4 * r ^ 2) ^ S.card) * P.normSq - P.derivSq S z =
      ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), C (2 ^ S.card * P.wt ξ) *
        (C (r ^ (2 * S.card)) * P.normSq - P.restrSq S (ξ.1.piecewise ξ.2 z)) +
      P.sqPart S z := by
  have h1 : ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), C (2 ^ S.card * P.wt ξ) *
      (C (r ^ (2 * S.card)) * P.normSq (ι := ι)) = C ((4 * r ^ 2) ^ S.card) * P.normSq := by
    calc ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), C (2 ^ S.card * P.wt ξ) *
          (C (r ^ (2 * S.card)) * P.normSq)
        = C (∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)),
            2 ^ S.card * P.wt ξ * r ^ (2 * S.card)) * P.normSq := by
          rw [map_sum, sum_mul]
          refine sum_congr rfl fun ξ _ ↦ ?_
          rw [map_mul, map_mul, map_mul]
          ring
      _ = C ((4 * r ^ 2) ^ S.card) * P.normSq := by
          rw [← sum_mul, ← mul_sum, P.sum_wt, mul_pow, ← pow_mul, ← mul_pow]
          norm_num
  have h2 : ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), C (2 ^ S.card * P.wt ξ) *
      P.restrSq S (ξ.1.piecewise ξ.2 z) = C ((2 : ℝ) ^ S.card) *
        ∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), C (P.wt ξ) *
          P.restrSq S (ξ.1.piecewise ξ.2 z) := by
    rw [mul_sum]
    exact sum_congr rfl fun ξ _ ↦ by rw [map_mul, mul_assoc]
  rw [P.derivSq_eq]
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, h2]
  ring

/-! ### The square part -/

omit [DecidableEq Ω] in
private theorem isSumSq_sqPart (S : Finset ι) (z : ι → Ω) : IsSumSq (P.sqPart S z) :=
  isSumSq_avg P.μ P.nonneg fun _ ↦ IsSumSq.sum fun ξ _ ↦ IsSumSq.sum fun ξ' _ ↦
    (isSumSq_C (div_nonneg (mul_nonneg (P.wt_nonneg ξ) (P.wt_nonneg ξ')) zero_le_two)).mul
      (IsSumSq.sq _)

omit [DecidableEq Ω] in
private theorem totalDegree_sqPart_le (S : Finset ι) (z : ι → Ω) :
    (P.sqPart S z).totalDegree ≤ 2 :=
  P.totalDegree_expect_le fun y ↦ totalDegree_finsetSum_le fun ξ _ ↦
    totalDegree_finsetSum_le fun ξ' _ ↦ (totalDegree_C_mul_le _ _).trans
      (totalDegree_pow_le_of_le 2 ((totalDegree_sub_le_of_le (totalDegree_sgnVal_le S z ξ y)
        (totalDegree_sgnVal_le S z ξ' y)).trans_eq (max_self 1)))

omit [DecidableEq Ω] in
private theorem coeffNorm1_sqPart_le (S : Finset ι) (z : ι → Ω) :
    coeffNorm1 (P.sqPart S z) ≤ 2 * (2 ^ S.card) ^ 2 := by
  refine P.coeffNorm1_expect_le fun y ↦ (coeffNorm1_sum_le _ _).trans ?_
  have h4 : ∀ ξ ξ', coeffNorm1 ((sgnVal S z ξ y - sgnVal S z ξ' y) ^ 2) ≤ 4 := fun ξ ξ' ↦ by
    have h := coeffNorm1_sub_le (sgnVal S z ξ y) (sgnVal S z ξ' y)
    rw [coeffNorm1_sgnVal, coeffNorm1_sgnVal] at h
    exact (coeffNorm1_pow_le_of_le h 2).trans_eq (by norm_num)
  have hξ : ∀ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)),
      coeffNorm1 (∑ ξ' ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)),
        C (P.wt ξ * P.wt ξ' / 2) * (sgnVal S z ξ y - sgnVal S z ξ' y) ^ 2) ≤
      P.wt ξ * (2 * 2 ^ S.card) := fun ξ _ ↦ by
    refine (coeffNorm1_sum_C_mul_le _ (fun ξ' _ ↦ div_nonneg
      (mul_nonneg (P.wt_nonneg ξ) (P.wt_nonneg ξ')) zero_le_two) fun ξ' _ ↦ h4 ξ ξ').trans
      (le_of_eq ?_)
    rw [← sum_div, ← mul_sum, P.sum_wt]
    ring
  refine (sum_le_sum hξ).trans (le_of_eq ?_)
  rw [← sum_mul, P.sum_wt]
  ring

end FinProb

namespace Derives

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

/-- **Restrictions control derivatives**: the globalness hypotheses prove
`A_{S,z} ≤ (4 r²)^{|S|} Q`, in degree `2`, with at most one hypothesis in each term of the proof,
and size
`4^{|S|} (r^{2|S|} + 3)`, where `A_{S,z} = ‖(L_S f)_{S→z}‖₂²`. -/
theorem derivSq_le_normSq (P : FinProb Ω) {r : ℝ} (hr : 0 ≤ r) (S : Finset ι) (z : ι → Ω) :
    Derives (P.globalSystem (ι := ι) r) 2 1 ((4 : ℝ) ^ S.card * (r ^ (2 * S.card) + 3))
      (C ((4 * r ^ 2) ^ S.card) * P.normSq - P.derivSq S z) := by
  have hN : (0 : ℝ) ≤ 2 ^ S.card := by positivity
  have hH : Derives (P.globalSystem (ι := ι) r) 2 1
      (∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)),
        2 ^ S.card * P.wt ξ * (r ^ (2 * S.card) + 1))
      (∑ ξ ∈ S.powerset ×ˢ (univ : Finset (ι → Ω)), C (2 ^ S.card * P.wt ξ) *
        (C (r ^ (2 * S.card)) * P.normSq - P.restrSq S (ξ.1.piecewise ξ.2 z))) := by
    refine Derives.sum _ fun ξ _ ↦ ?_
    obtain ⟨hn, hd⟩ := P.constraint_bounds hr S (ξ.1.piecewise ξ.2 z)
    have hmem : C (r ^ (2 * S.card)) * P.normSq - P.restrSq S (ξ.1.piecewise ξ.2 z) ∈
        (P.globalSystem (ι := ι) r).ineq :=
      ⟨(S, ξ.1.piecewise ξ.2 z), rfl⟩
    exact ((Derives.of_mem hmem hd).mono_size hn).C_mul (mul_nonneg hN (P.wt_nonneg ξ))
  have hG : Derives (P.globalSystem (ι := ι) r) 2 1 (2 * (2 ^ S.card) ^ 2) (P.sqPart S z) :=
    Derives.of_isSumSq _ (P.isSumSq_sqPart S z) (P.totalDegree_sqPart_le S z)
      (P.coeffNorm1_sqPart_le S z)
  refine ((hH.add hG).mono_size (le_of_eq ?_)).congr (P.main_eq r S z).symm
  rw [← sum_mul, ← mul_sum, P.sum_wt, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

end Derives

end SoS
