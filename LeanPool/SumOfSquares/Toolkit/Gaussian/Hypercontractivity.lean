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

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Certificate

/-!
# Hypercontractivity on Gaussian space

Functions on Gaussian space `ℝ^ι`, `n = |ι|`, are written in the normalized Hermite basis,
`f_i = ∑_α a_{i,α} H_α` (`SoS.Gaussian.hermiteMv`), with indeterminate coefficients
`a_{i,α} = X (i, α)`, so that `E_g[f_i(g)²] = ∑_α a_{i,α}²`; the noise operator is
`U_ρ f_i = ∑_α ρ^{|α|} a_{i,α} H_α` (`SoS.Gaussian.noisy`) and `E_g` is the Gaussian expectation
(`SoS.Gaussian.expect`).

* **Hypercontractivity** (`SoS.Derives.gaussian_hypercontractive`): for `(2s - 1) ρ² ≤ 1`, a
  finite set `A` of multi-indices of degree at most `D`, and `f_i = ∑_{α ∈ A} a_{i,α} H_α`,
  `E_g[∏_i (U_ρ f_i)(g)²] ≤ ∏_i E_g[f_i²]`: from no hypotheses (`q = 0`), in degree `2s` and size
  `|A|^s + (D!)^s (1 + n s (2s + 1))^{sD}`.
* **Bonami's lemma** (`SoS.Derives.gaussian_bonami`): for `f_i = ∑_{α ∈ A, |α| ≤ d_i} a_{i,α} H_α`
  of degrees at most `d_i`, `E_g[∏_i f_i(g)²] ≤ (2s - 1)^{d_1 + ⋯ + d_s} ∏_i E_g[f_i²]`: from no
  hypotheses (`q = 0`), in degree `2s` and size
  `2 (2s - 1)^{sD} (|A|^s + (D!)^s (1 + n s (2s + 1))^{sD})`, `D = d_1 + ⋯ + d_s`.

**Proof.** `∏_i ∑_α a_{i,α}² - E_g[∏_i (U_ρ f_i)²]` is a sum of squares by the certificate of
`SoS.Gaussian.isSumSq_hypercontractive`. For its size, `E_g[∏_i (U_ρ f_i)²] = T(exp(ρ² e))` is a
contraction of the exponential of a pair sum (`Certificate/Endpoints`), with weights
`√(α!) a_{i,α}`, `α! ≤ |α|! ≤ D!` (`SoS.Gaussian.fact_le_factorial_degree`), that reads each
coefficient at most once; then `‖exp(F)‖₁ ≤ (1 + ‖F‖₁)^{sD}` for the exponential truncated at order
`sD` (`SoS.Gaussian.coeffNorm1_truncExp_le`) and `‖ρ² e‖₁ ≤ n s (2s + 1)`
(`SoS.Gaussian.coeffNorm1_pairSum_le`). Bonami's lemma is hypercontractivity at
`ρ = (2s - 1)^{-1/2}` on the `α ∈ A` with `|α| ≤ D`, with `a_{i,α} ↦ (2s - 1)^{|α|/2} a_{i,α}` for
`|α| ≤ d_i` and `a_{i,α} ↦ 0` otherwise, plus the slack
`(2s - 1)^D ∏_i ∑_α a_{i,α}² - ∏_i ∑_α (2s - 1)^{|α|} a_{i,α}²`, a sum of squares after expanding
both products over the choices `(α_i)_i`.

## References

* [M. Kauers, R. O'Donnell, L.-Y. Tan, and Y. Zhou, *Hypercontractive inequalities via SOS, and the
  Frankl–Rödl graph*][KOTZ16]
* [I. Diakonikolas, S. B. Hopkins, D. Kane, and S. Karmalkar, *Robustly learning any clusterable
  mixture of Gaussians*][DHKK20]
* [A. Bakshi and P. K. Kothari, *Outlier-robust clustering of non-spherical mixtures*][BK20]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

variable {ι : Type*}

namespace Gaussian

/-! ### Norm bounds -/

/-- `α! ≤ |α|!`. -/
theorem fact_le_factorial_degree (α : ι →₀ ℕ) : fact α ≤ (α.degree)! := by
  rw [fact, Finsupp.prod, Finsupp.degree_apply]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)

/-- `‖∑_{p ≤ M} F^p / p!‖₁ ≤ (1 + ‖F‖₁)^M`. -/
theorem coeffNorm1_truncExp_le {σ : Type*} (M : ℕ) (F : MvPolynomial σ ℝ) :
    coeffNorm1 (truncExp M F) ≤ (1 + coeffNorm1 F) ^ M := by
  rw [truncExp, add_comm (1 : ℝ), add_pow]
  refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
  have hM : (1 : ℝ) ≤ M.choose p :=
    Nat.one_le_cast.2 (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hp)))
  have hp1 : (p ! : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos p))
  rw [coeffNorm1_smul, abs_of_nonneg (by positivity), one_pow, mul_one]
  calc (p ! : ℝ)⁻¹ * coeffNorm1 (F ^ p) ≤ 1 * coeffNorm1 F ^ p :=
        mul_le_mul hp1 (coeffNorm1_pow_le F p) (coeffNorm1_nonneg _) zero_le_one
    _ ≤ coeffNorm1 F ^ p * M.choose p := by
        rw [one_mul]
        exact le_mul_of_one_le_right (by positivity) hM

variable [Fintype ι]

/-- `‖e‖₁ ≤ n (m² + m) / 2` for the pair sum `e` of `m` vectors in `ℝ^ι`, `n = |ι|`. -/
theorem coeffNorm1_pairSum_le (κ : Type*) [Fintype κ] :
    coeffNorm1 (pairSum κ ι) ≤
      Fintype.card ι * ((Fintype.card κ : ℝ) ^ 2 + Fintype.card κ) / 2 := by
  have h1 : ∀ c : ι, coeffNorm1 ((∑ j : κ, X (j, c) : MvPolynomial (κ × ι) ℝ) ^ 2) ≤
      (Fintype.card κ : ℝ) ^ 2 := fun c ↦
    coeffNorm1_pow_le_of_le ((coeffNorm1_sum_le_card_mul _ _ (b := 1)
      fun j _ ↦ (coeffNorm1_X _).le).trans_eq (by rw [card_univ, mul_one])) 2
  have h2 : ∀ c : ι, coeffNorm1 (∑ j : κ, X (j, c) ^ 2 : MvPolynomial (κ × ι) ℝ) ≤
      Fintype.card κ := fun c ↦
    (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun j _ ↦ (coeffNorm1_X_pow _ 2).le).trans_eq
      (by rw [card_univ, mul_one])
  have h := coeffNorm1_sum_le_card_mul univ _ fun c _ ↦ coeffNorm1_sub_le_of_le (h1 c) (h2 c)
  rw [card_univ] at h
  rw [pairSum, coeffNorm1_C_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- `‖ρ² e‖₁ ≤ n s (2s + 1)` for the pair sum `e` of `2s` vectors and `(2s - 1) ρ² ≤ 1`. -/
private theorem coeffNorm1_C_mul_pairSum_le {s : ℕ} {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1) :
    coeffNorm1 (C (ρ ^ 2) * pairSum (Bool × Fin s) ι) ≤ Fintype.card ι * s * (2 * s + 1) := by
  have he : coeffNorm1 (pairSum (Bool × Fin s) ι) ≤ Fintype.card ι * s * (2 * s + 1) := by
    refine (coeffNorm1_pairSum_le _).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [coeffNorm1_C_mul, abs_of_nonneg (sq_nonneg ρ)]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : coeffNorm1 (pairSum (Bool × Fin 0) ι) = 0 :=
      le_antisymm (by simpa using he) (coeffNorm1_nonneg _)
    rw [h0, mul_zero]
    positivity
  · have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    have hρ1 : ρ ^ 2 ≤ 1 := (le_mul_of_one_le_left (sq_nonneg ρ) (by linarith)).trans hρ
    exact (mul_le_of_le_one_left (coeffNorm1_nonneg _) hρ1).trans he

namespace Certificate

variable {s : ℕ}

/-- The contraction of a real polynomial has degree at most `2s` in the coefficients. -/
private theorem totalDegree_contr_le (A : Finset (ι →₀ ℕ))
    (F : MvPolynomial ((Bool × Fin s) × ι) ℝ) :
    (contr A (hweight s ι) (map (algebraMap ℝ _) F)).totalDegree ≤ 2 * s := by
  have hw : ∀ k, (weight (hweight s ι) k).totalDegree ≤ s := fun k ↦ by
    rw [weight]
    refine (totalDegree_prod_le_of_le univ fun i _ ↦ ?_).trans_eq
      (by rw [card_univ, Fintype.card_fin, mul_one])
    exact (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
  rw [contr_apply]
  refine totalDegree_finsetSum_le fun k _ ↦ totalDegree_finsetSum_le fun l _ ↦ ?_
  rw [coeff_map, algebraMap_eq, mul_comm]
  exact (totalDegree_C_mul_le _ _).trans
    ((totalDegree_mul_le_of_le (hw k) (hw l)).trans_eq (two_mul s).symm)

/-- The contraction of a real polynomial `F` has `‖T(F)‖₁ ≤ (D!)^s ‖F‖₁` when `|α| ≤ D` on `A`. -/
private theorem coeffNorm1_contr_le {A : Finset (ι →₀ ℕ)} {D : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D)
    (F : MvPolynomial ((Bool × Fin s) × ι) ℝ) :
    coeffNorm1 (contr A (hweight s ι) (map (algebraMap ℝ _) F)) ≤
      (D ! : ℝ) ^ s * coeffNorm1 F := by
  classical
  set P := Fintype.piFinset fun _ : Fin s ↦ A
  have hw1 : ∀ α ∈ A, ∀ i, coeffNorm1 (hweight s ι i α) ≤ √(D ! : ℝ) := fun α hα i ↦ by
    rw [hweight, coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((fact_le_factorial_degree α).trans
      (Nat.cast_le.2 (Nat.factorial_le (hA α hα))))
  have hw : ∀ k ∈ P, coeffNorm1 (weight (hweight s ι) k) ≤ √(D ! : ℝ) ^ s := fun k hk ↦ by
    rw [weight]
    exact (coeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _)
      fun i _ ↦ hw1 _ (Fintype.mem_piFinset.1 hk i) i).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin]))
  have hsq : √(D ! : ℝ) ^ s * √(D ! : ℝ) ^ s = (D ! : ℝ) ^ s := by
    rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hinj : Set.InjOn (fun x : (Fin s → ι →₀ ℕ) × (Fin s → ι →₀ ℕ) ↦ expXY x.1 x.2)
      ↑(P ×ˢ P) := by
    intro x _ y _ h
    refine Prod.ext (funext fun i ↦ Finsupp.ext fun c ↦ ?_) (funext fun i ↦ Finsupp.ext fun c ↦ ?_)
    · exact DFunLike.congr_fun h ((false, i), c)
    · exact DFunLike.congr_fun h ((true, i), c)
  have hsum : ∑ k ∈ P, ∑ l ∈ P, |F.coeff (expXY k l)| ≤ coeffNorm1 F := by
    rw [← sum_product']
    exact (sum_image (f := fun m ↦ |F.coeff m|) hinj).symm.trans_le
      (sum_abs_coeff_le_coeffNorm1 F _)
  rw [contr_apply]
  calc _ ≤ ∑ k ∈ P, ∑ l ∈ P, (D ! : ℝ) ^ s * |F.coeff (expXY k l)| := by
        refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun k hk ↦ (coeffNorm1_sum_le _ _).trans
          (sum_le_sum fun l hl ↦ ?_))
        rw [coeff_map, algebraMap_eq, mul_comm _ (C _), coeffNorm1_C_mul, ← hsq]
        exact (mul_le_mul_of_nonneg_left ((coeffNorm1_mul_le _ _).trans
          (mul_le_mul (hw k hk) (hw l hl) (coeffNorm1_nonneg _) (by positivity)))
            (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ ≤ (D ! : ℝ) ^ s * coeffNorm1 F := by
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)

end Certificate

omit [Fintype ι] in
/-- The slack `κ^D ∏_i ∑_{α ∈ A, |α| ≤ d_i} a_{i,α}² ≥ ∏_i ∑_{α ∈ A, |α| ≤ d_i} κ^{|α|} a_{i,α}²`
for `κ ≥ 1` and `D = d_1 + ⋯ + d_s`: from no hypotheses, in degree `2s` and size `κ^D |A|^s`. -/
private theorem bonami_slack {s : ℕ} (d : Fin s → ℕ) (A : Finset (ι →₀ ℕ)) {κ : ℝ}
    (hκ : 1 ≤ κ) :
    Derives (∅ : System (Fin s × (ι →₀ ℕ))) (2 * s) 0 (κ ^ (∑ i, d i) * (A.card : ℝ) ^ s)
      (C (κ ^ ∑ i, d i) * ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, X (i, α) ^ 2 -
        ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, C (κ ^ α.degree) * X (i, α) ^ 2) := by
  set P := Fintype.piFinset fun i ↦ A.filter (·.degree ≤ d i)
  have e : C (κ ^ ∑ i, d i) * ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, X (i, α) ^ 2 -
      ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, C (κ ^ α.degree) * X (i, α) ^ 2 =
      ∑ p ∈ P, C (κ ^ (∑ i, d i) - κ ^ ∑ i, (p i).degree) * ∏ i, X (i, p i) ^ 2 := by
    rw [prod_univ_sum, prod_univ_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, map_sub]
    ring
  have hc : ∀ p ∈ P, 0 ≤ κ ^ (∑ i, d i) - κ ^ ∑ i, (p i).degree ∧
      κ ^ (∑ i, d i) - κ ^ ∑ i, (p i).degree ≤ κ ^ ∑ i, d i := fun p hp ↦ by
    have hle : ∑ i, (p i).degree ≤ ∑ i, d i :=
      sum_le_sum fun i _ ↦ (mem_filter.1 (Fintype.mem_piFinset.1 hp i)).2
    exact ⟨sub_nonneg.2 (pow_le_pow_right₀ hκ hle), sub_le_self _ (by positivity)⟩
  have hcard : (P.card : ℝ) ≤ (A.card : ℝ) ^ s := by
    rw [Fintype.card_piFinset]
    exact_mod_cast (prod_le_pow_card _ _ _ fun i _ ↦ card_filter_le _ _).trans_eq
      (by rw [card_univ, Fintype.card_fin])
  rw [e]
  refine Derives.of_isSumSq ∅ (IsSumSq.sum fun p hp ↦ (isSumSq_C (hc p hp).1).mul
    (IsSumSq.prod fun i _ ↦ IsSumSq.sq _)) ?_ ?_
  · refine totalDegree_finsetSum_le fun p _ ↦ (totalDegree_C_mul_le _ _).trans ?_
    exact (totalDegree_prod_le_of_le univ fun i _ ↦ (totalDegree_X_pow _ _).le).trans_eq
      (by rw [card_univ, Fintype.card_fin, mul_comm])
  · refine (coeffNorm1_sum_le_card_mul _ _ (b := κ ^ ∑ i, d i) fun p hp ↦ ?_).trans ?_
    · have h1 : coeffNorm1 (∏ i, X (i, p i) ^ 2 : MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ) ≤ 1 :=
        (coeffNorm1_prod_le _ _).trans_eq (by simp only [coeffNorm1_X_pow, prod_const_one])
      rw [coeffNorm1_C_mul, abs_of_nonneg (hc p hp).1]
      exact (mul_le_mul (hc p hp).2 h1 (coeffNorm1_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hcard (by positivity)

end Gaussian

namespace Derives

variable [Fintype ι]

/-- **Gaussian hypercontractivity**: for `(2s - 1) ρ² ≤ 1`, a finite set `A` of multi-indices of
degree at most `D`, and `s` functions `f_i = ∑_{α ∈ A} a_{i,α} H_α` on `ℝ^ι` with indeterminate
Hermite coefficients `a_{i,α} = X (i, α)`, `E_g[∏_i (U_ρ f_i)(g)²] ≤ ∏_i ∑_α a_{i,α}²`: from no
hypotheses, in degree `2s` and size `|A|^s + (D!)^s (1 + n s (2s + 1))^{sD}`, `n = |ι|`.

Extends [KOTZ16, Theorem 3.4] (multilinear polynomials and `ρ ≥ 0`, for coordinates under moment
conditions that Gaussians satisfy): every polynomial, in its Hermite coefficients, and `ρ < 0`. -/
theorem gaussian_hypercontractive (s : ℕ) {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    {A : Finset (ι →₀ ℕ)} {D : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D) :
    Derives (∅ : System (Fin s × (ι →₀ ℕ))) (2 * s) 0
      ((A.card : ℝ) ^ s + (D ! : ℝ) ^ s * (1 + Fintype.card ι * s * (2 * s + 1)) ^ (s * D))
      (∏ i : Fin s, ∑ α ∈ A, X (i, α) ^ 2 -
        Gaussian.expect (∏ i, Gaussian.noisy s A ρ i ^ 2)) := by
  have hE : Gaussian.expect (∏ i, Gaussian.noisy s A ρ i ^ 2) =
      Gaussian.Certificate.contr A (Gaussian.Certificate.hweight s ι)
        (map (algebraMap ℝ _) (Gaussian.truncExp (s * D)
          (C (ρ ^ 2) * Gaussian.pairSum (Bool × Fin s) ι))) :=
    Gaussian.Certificate.expect_prod_sq_eq_contr hA le_rfl ρ
  refine of_isSumSq ∅ (Gaussian.isSumSq_hypercontractive s hρ A) ?_ ?_ <;> rw [hE]
  · refine (totalDegree_sub_le_of_le ?_ (Gaussian.Certificate.totalDegree_contr_le A _)).trans
      (max_self _).le
    exact (totalDegree_prod_le_of_le univ fun i _ ↦ totalDegree_finsetSum_le fun α _ ↦
      (totalDegree_X_pow _ _).le).trans_eq (by rw [card_univ, Fintype.card_fin, mul_comm])
  · have hP : coeffNorm1 (∏ i : Fin s, ∑ α ∈ A, X (i, α) ^ 2 : MvPolynomial _ ℝ) ≤
        (A.card : ℝ) ^ s :=
      (coeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _)
        fun i _ ↦ (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun α _ ↦
          (coeffNorm1_X_pow _ 2).le).trans_eq (mul_one _)).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_fin]))
    have hF : 1 + coeffNorm1 (C (ρ ^ 2) * Gaussian.pairSum (Bool × Fin s) ι) ≤
        1 + Fintype.card ι * s * (2 * s + 1) :=
      add_le_add le_rfl (Gaussian.coeffNorm1_C_mul_pairSum_le hρ)
    refine coeffNorm1_sub_le_of_le hP ((Gaussian.Certificate.coeffNorm1_contr_le hA _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((Gaussian.coeffNorm1_truncExp_le _ _).trans
      (pow_le_pow_left₀ (by positivity) hF _)) (by positivity)

/-- **Gaussian Bonami's lemma**: for `s` functions `f_i = ∑_{α ∈ A, |α| ≤ d_i} a_{i,α} H_α` of
degrees at most `d_i`, `E_g[∏_i f_i(g)²] ≤ (2s - 1)^{d_1 + ⋯ + d_s} ∏_i E_g[f_i(g)²]`, with
`E_g[f_i²] = ∑_α a_{i,α}²`: from no hypotheses, in degree `2s` and size
`2 (2s - 1)^{sD} (|A|^s + (D!)^s (1 + n s (2s + 1))^{sD})`, `D = d_1 + ⋯ + d_s`.

Extends [KOTZ16, Theorem 3.4] at Gaussian coordinates (multilinear polynomials; for one function,
the Bonami corollary in [KOTZ16, §1]): every polynomial, in its Hermite coefficients.
[DHKK20, Theorem 5.4] (equal functions of any degree, an unspecified constant, in a degree of the
order of the exponent times the degree of the functions) and [BK20, Fact 8.2] (quadratic forms, a
larger constant) are stated without proof, with a reference to [KOTZ16]. -/
theorem gaussian_bonami (s : ℕ) (d : Fin s → ℕ) (A : Finset (ι →₀ ℕ)) :
    Derives (∅ : System (Fin s × (ι →₀ ℕ))) (2 * s) 0
      (2 * (2 * s - 1 : ℝ) ^ (s * ∑ i, d i) * ((A.card : ℝ) ^ s +
        ((∑ i, d i)! : ℝ) ^ s * (1 + Fintype.card ι * s * (2 * s + 1)) ^ (s * ∑ i, d i)))
      (C ((2 * s - 1 : ℝ) ^ ∑ i, d i) * ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, X (i, α) ^ 2 -
        Gaussian.expect (∏ i : Fin s, (∑ α ∈ A with α.degree ≤ d i, MvPolynomial.C (X (i, α)) *
          (Gaussian.hermiteMv α).map
            (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ))) ^ 2)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine (zero _ _ _ (by norm_num)).congr ?_
    simp only [univ_eq_empty, prod_empty, sum_empty, pow_zero, map_one, mul_one,
      Gaussian.expect_one, sub_self]
  set κ : ℝ := 2 * s - 1 with hκ
  have hκ1 : 1 ≤ κ := by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    linarith
  set q : ℝ := √κ
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hκ1
  have hq2 : q ^ 2 = κ := Real.sq_sqrt (by linarith)
  set ρ : ℝ := q⁻¹
  have hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1 := by
    rw [← hκ, inv_pow, hq2, mul_inv_cancel₀ (by positivity)]
  have hρq : ∀ m : ℕ, ρ ^ m * q ^ m = 1 := fun m ↦ by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  set D := ∑ i, d i
  have hdD : ∀ i, d i ≤ D := fun i ↦ single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (mem_univ i)
  set A' := A.filter (·.degree ≤ D)
  have hA' : ∀ α ∈ A', α.degree ≤ D := fun α hα ↦ (mem_filter.1 hα).2
  -- Hypercontractivity on `A'` at `ρ = κ^{-1/2}`, substituting `a_{i,α} ↦ √κ^{|α|} a_{i,α}` on
  -- `|α| ≤ d_i` and `a_{i,α} ↦ 0` otherwise.
  set ψ : Fin s × (ι →₀ ℕ) → MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ := fun j ↦
    if j.2.degree ≤ d j.1 then C (q ^ j.2.degree) * X j else 0
  have hψd : ∀ j, (ψ j).totalDegree ≤ 1 := fun j ↦ by
    simp only [ψ]
    split_ifs
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
    · rw [totalDegree_zero]
      exact zero_le_one
  have hψn : ∀ j, coeffNorm1 (ψ j) ≤ q ^ D := fun j ↦ by
    simp only [ψ]
    split_ifs with h
    · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ hq1 (h.trans (hdD j.1))
    · rw [coeffNorm1_zero]
      positivity
  have h1 := (gaussian_hypercontractive s hρ hA').subst ψ (e := 1) hψd (one_le_pow₀ hq1) hψn
  rw [System.map_empty] at h1
  have hψ : ∀ i α, ψ (i, α) = if α.degree ≤ d i then C (q ^ α.degree) * X (i, α) else 0 :=
    fun _ _ ↦ rfl
  have hB : ∀ i, ∑ α ∈ A', ψ (i, α) ^ 2 =
      ∑ α ∈ A with α.degree ≤ d i, C (κ ^ α.degree) * X (i, α) ^ 2 := fun i ↦ by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [hψ]
    by_cases h : α.degree ≤ d i
    · rw [ite_eq_left (h.trans (hdD i)), ite_eq_left h, ite_eq_left h, mul_pow, ← map_pow,
        ← pow_mul, mul_comm α.degree 2, pow_mul, hq2]
    · rw [ite_eq_right h, ite_eq_right h, zero_pow two_ne_zero, ite_self]
  have hN : ∀ i, (Gaussian.noisy s A' ρ i).map (aeval (R := ℝ) ψ :
      MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ →+* MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ) =
      ∑ α ∈ A with α.degree ≤ d i, C (X (i, α)) *
        (Gaussian.hermiteMv α).map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ)) :=
      fun i ↦ by
    rw [Gaussian.noisy, map_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [map_mul, map_C, MvPolynomial.map_map, AlgHom.comp_algebraMap, RingHom.coe_coe, map_mul,
      aeval_C, aeval_X, algebraMap_eq, hψ]
    by_cases h : α.degree ≤ d i
    · rw [ite_eq_left (h.trans (hdD i)), ite_eq_left h, ite_eq_left h, ← mul_assoc, ← C_mul,
        hρq, C_1, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, C_0, zero_mul, ite_self]
  have hsub : aeval ψ (∏ i : Fin s, ∑ α ∈ A', X (i, α) ^ 2 -
      Gaussian.expect (∏ i, Gaussian.noisy s A' ρ i ^ 2)) =
      ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, C (κ ^ α.degree) * X (i, α) ^ 2 -
        Gaussian.expect (∏ i : Fin s, (∑ α ∈ A with α.degree ≤ d i, C (X (i, α)) *
          (Gaussian.hermiteMv α).map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ))) ^ 2) := by
    rw [map_sub, ← Gaussian.expect_map_algHom, map_prod, map_prod]
    simp only [map_sum, map_pow, aeval_X, hB, hN]
  have h1' : Derives (∅ : System (Fin s × (ι →₀ ℕ))) (2 * s) 0
      (κ ^ (s * D) * ((A'.card : ℝ) ^ s +
        (D ! : ℝ) ^ s * (1 + Fintype.card ι * s * (2 * s + 1)) ^ (s * D)))
      (∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, C (κ ^ α.degree) * X (i, α) ^ 2 -
        Gaussian.expect (∏ i : Fin s, (∑ α ∈ A with α.degree ≤ d i, C (X (i, α)) *
          (Gaussian.hermiteMv α).map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ))) ^ 2)) := by
    refine ((h1.mono_degree (mul_one _).le).mono_size (le_of_eq ?_)).congr hsub
    rw [← pow_mul, show D * (2 * s) = 2 * (s * D) by ring, pow_mul, hq2]
  -- The slack `κ^D ∏_i ∑_α a_{i,α}² - ∏_i ∑_α κ^{|α|} a_{i,α}²`.
  have h2 : Derives (∅ : System (Fin s × (ι →₀ ℕ))) (2 * s) 0 (κ ^ D * (A.card : ℝ) ^ s)
      (C (κ ^ D) * ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, X (i, α) ^ 2 -
        ∏ i : Fin s, ∑ α ∈ A with α.degree ≤ d i, C (κ ^ α.degree) * X (i, α) ^ 2) :=
    Gaussian.bonami_slack d A hκ1
  refine ((h1'.add h2).mono_size ?_).congr (by ring)
  have hD : κ ^ D * (A.card : ℝ) ^ s ≤ κ ^ (s * D) * (A.card : ℝ) ^ s :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ1 (Nat.le_mul_of_pos_left D hs))
      (by positivity)
  have hA'A : κ ^ (s * D) * (A'.card : ℝ) ^ s ≤ κ ^ (s * D) * (A.card : ℝ) ^ s :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 (card_filter_le _ _)) s) (by positivity)
  have hY : 0 ≤ κ ^ (s * D) *
      ((D ! : ℝ) ^ s * (1 + Fintype.card ι * s * (2 * s + 1)) ^ (s * D)) := by
    positivity
  linarith

end Derives

end SoS
