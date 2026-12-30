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

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hermite
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Certificate.Contraction

/-!
# The endpoints of the interpolation

With the weights `g_i(α) = √(α!) a_{i,α}` in the polynomials `R` in the Hermite coefficients
`a_{i,α}`, the contraction `T(F) = ∑_{k, l ∈ A^s} √(k! l!) a_k a_l [x^k y^l] F` maps
* the exponential of `A₀ = ∑_{i,c} x_{i,c} y_{i,c}` to `∏_i ∑_{α ∈ A} a_{i,α}²`
  (`contr_truncExp_dotXY`), since only `[x^k y^k] exp(A₀) = 1/k!` contributes;
* the exponential of `ρ² e`, for the pair sum `e` of all `2s` vectors, to
  `E[∏_i (U_ρ f_i)²]` (`expect_prod_sq_eq_contr`), by the Hermite product formula.

Both exponentials are truncated at any order `M ≥ sD`, where `|α| ≤ D` on `A`.
-/

@[expose] public section

namespace SoS.Gaussian.Certificate

open MvPolynomial Finset
open scoped Nat

variable {ι : Type*} [Fintype ι] {s : ℕ}

/-- The weights `g_i(α) = √(α!) a_{i,α}`, with `a_{i,α} = X (i, α)`. -/
noncomputable def hweight (s : ℕ) (ι : Type*) (i : Fin s) (α : ι →₀ ℕ) :
    MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ :=
  C (√(fact α)) * X (i, α)

/-- `A₀ = ∑_{i,c} x_{i,c} y_{i,c}`. -/
noncomputable def dotXY (s : ℕ) (ι : Type*) [Fintype ι] : MvPolynomial ((Bool × Fin s) × ι) ℝ :=
  ∑ w, X (ex w) * X (ey w)

theorem isHomogeneous_pairSum (κ : Type*) [Fintype κ] : (pairSum κ ι).IsHomogeneous 2 := by
  refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ 2 fun c _ ↦ IsHomogeneous.sub ?_ ?_) _
  · simpa using (IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_X ℝ (j, c)).pow 2
  · exact IsHomogeneous.sum _ _ 2 fun j _ ↦ isHomogeneous_X_pow (j, c) 2

/-- Scaling a quadratic form by `ρ²` scales the coefficient of `w^γ` in its exponential
by `ρ^{|γ|}`. -/
theorem coeff_truncExp_C_mul {σ : Type*} {F : MvPolynomial σ ℝ} (hF : F.IsHomogeneous 2)
    (ρ : ℝ) (M : ℕ) (γ : σ →₀ ℕ) :
    (truncExp M (C (ρ ^ 2) * F)).coeff γ = ρ ^ γ.degree * (truncExp M F).coeff γ := by
  simp only [truncExp, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, mul_pow, ← C_pow, coeff_C_mul,
    mul_sum, smul_eq_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases h : γ.degree = 2 * p
  · rw [h, pow_mul]
    ring
  · rw [(hF.pow p).coeff_eq_zero h]
    ring

private theorem prod_X_pow_eq_monomial {σ R : Type*} [Fintype σ] [CommSemiring R] (β : σ → ℕ) :
    ∏ w, (X w : MvPolynomial σ R) ^ β w = monomial (Finsupp.equivFunOnFinite.symm β) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

private theorem map_dotXY :
    map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ)) (dotXY s ι) =
      rename ex 0 + rename ey 0 + bilin ex ey univ (fun _ ↦ 1) X := by
  simp [dotXY, bilin]

private theorem weight_sq_mul (k : Fin s → ι →₀ ℕ) :
    weight (hweight s ι) k * weight (hweight s ι) k *
        ∏ w : Fin s × ι,
          (((k w.1 w.2)! : ℝ)⁻¹ • 1 ^ k w.1 w.2 : MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ) =
      ∏ i, X (i, k i) ^ 2 := by
  simp only [one_pow, ← Algebra.algebraMap_eq_smul_one, algebraMap_eq,
    Fintype.prod_prod_type, weight, hweight, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have h : √(fact (k i)) * √(fact (k i)) * ∏ c, (((k i) c)! : ℝ)⁻¹ = 1 := by
    rw [Real.mul_self_sqrt (fact_pos _).le, prod_inv_distrib, ← fact_eq_prod,
      mul_inv_cancel₀ (fact_pos _).ne']
  calc C (√(fact (k i))) * X (i, k i) * (C (√(fact (k i))) * X (i, k i)) *
        ∏ c, C (((k i) c)! : ℝ)⁻¹ =
      C (√(fact (k i)) * √(fact (k i)) * ∏ c, (((k i) c)! : ℝ)⁻¹) * X (i, k i) ^ 2 := by
        simp only [map_mul, map_prod]; ring
    _ = X (i, k i) ^ 2 := by rw [h, C_1, one_mul]

/-- **First endpoint**: `T(exp(A₀)) = ∏_i ∑_{α ∈ A} a_{i,α}²`. -/
theorem contr_truncExp_dotXY {A : Finset (ι →₀ ℕ)} {D M : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D)
    (hM : s * D ≤ M) :
    contr A (hweight s ι) (map (algebraMap ℝ _) (truncExp M (dotXY s ι))) =
      ∏ i, ∑ α ∈ A, X (i, α) ^ 2 := by
  classical
  have hX : ∀ w : Fin s × ι, IsHigh 1 (X w : MvPolynomial _ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ)) :=
    isHigh_X
  have h := isHigh_truncExp_bilin ex ey M (isHigh_zero 2) (fun _ ↦ 1) hX
  rw [← map_dotXY, ← map_truncExp_algebraMap] at h
  have key : contr A (hweight s ι) (map (algebraMap ℝ _) (truncExp M (dotXY s ι))) =
      contr A (hweight s ι) (bilin ex ey (Fintype.piFinset fun _ ↦ range (M + 1))
        (fun β ↦ ∏ j, ((β j)! : ℝ)⁻¹ • (1 : MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ) ^ β j)
        fun β ↦ truncExp M 0 * ∏ j, X j ^ β j) := by
    rw [← sub_eq_zero, ← map_sub]
    exact contr_eq_zero_of_isHigh A _ hA (h.mono (by omega))
  have hmem : ∀ k ∈ Fintype.piFinset fun _ : Fin s ↦ A,
      Finsupp.equivFunOnFinite (expX k) ∈ Fintype.piFinset fun _ : Fin s × ι ↦ range (M + 1) := by
    intro k hk
    simp only [Fintype.mem_piFinset, mem_range] at hk ⊢
    intro w
    have := (Finsupp.le_degree w.2 (k w.1)).trans (hA _ (hk w.1))
    have := Nat.le_mul_of_pos_left D (Fin.pos w.1)
    simp only [Finsupp.equivFunOnFinite_apply, expX_apply]
    omega
  have hinj : ∀ k l : Fin s → ι →₀ ℕ,
      Finsupp.equivFunOnFinite (expX k) = Finsupp.equivFunOnFinite (expX l) ↔ k = l := by
    refine fun k l ↦ ⟨fun h ↦ funext fun i ↦ Finsupp.ext fun c ↦ congrFun h (i, c), ?_⟩
    rintro rfl
    rfl
  rw [key, contr_apply, prod_univ_sum]
  simp only [truncExp_zero, one_mul, prod_X_pow_eq_monomial, bilin, coeff_sum, coeff_C_mul,
    coeff_expXY_rename_mul, coeff_monomial, Equiv.eq_symm_apply, mul_ite, mul_one, mul_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [sum_eq_single k]
  · simp only [sum_ite_eq, hmem k hk, ite_true]
    exact weight_sq_mul k
  · intro l _ hl
    simp [sum_ite_eq, (hinj k l).not.2 hl.symm]
  · intro hk'
    exact absurd hk hk'

omit [Fintype ι] in
private theorem prod_sum_sq {R : Type*} [CommRing R] (A : Finset (ι →₀ ℕ))
    (f : Fin s → (ι →₀ ℕ) → R) :
    ∏ i, (∑ α ∈ A, f i α) ^ 2 = ∑ k ∈ Fintype.piFinset fun _ ↦ A,
      ∑ l ∈ Fintype.piFinset fun _ ↦ A, (∏ i, f i (k i)) * ∏ i, f i (l i) := by
  simp_rw [sq, prod_mul_distrib, prod_univ_sum, sum_mul_sum]

/-- **Second endpoint**: `E[∏_i (U_ρ f_i)²] = T(exp(ρ² e))` for the pair sum `e` of all `2s`
vectors of variables. -/
theorem expect_prod_sq_eq_contr {A : Finset (ι →₀ ℕ)} {D M : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D)
    (hM : s * D ≤ M) (ρ : ℝ) :
    expect (∏ i : Fin s, (∑ α ∈ A, C (C (ρ ^ α.degree) * X (i, α)) *
        (hermiteMv α).map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ))) ^ 2) =
      contr A (hweight s ι)
        (map (algebraMap ℝ _) (truncExp M (C (ρ ^ 2) * pairSum (Bool × Fin s) ι))) := by
  rw [prod_sum_sq, contr_apply, expect_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [expect_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have hdeg : ∑ j, (pairExp k l j).degree ≤ 2 * M := by
    have := sum_degree_le A hA hk
    have := sum_degree_le A hA hl
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [pairExp, Bool.cond_true, Bool.cond_false]
    omega
  have hE : expect (∏ j, hermiteMv (pairExp k l j)) = (∏ j, √(fact (pairExp k l j))) *
      (truncExp M (pairSum (Bool × Fin s) ι)).coeff (expXY k l) :=
    expect_prod_hermiteMv _ hdeg
  have hH : ∏ j, hermiteMv (pairExp k l j) = (∏ i, hermiteMv (l i)) * ∏ i, hermiteMv (k i) := by
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    rfl
  calc expect ((∏ i, C (C (ρ ^ (k i).degree) * X (i, k i)) *
          (hermiteMv (k i)).map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ))) *
        ∏ i, C (C (ρ ^ (l i).degree) * X (i, l i)) *
          (hermiteMv (l i)).map (algebraMap ℝ (MvPolynomial (Fin s × (ι →₀ ℕ)) ℝ)))
      = expect (C ((∏ i, C (ρ ^ (k i).degree) * X (i, k i)) *
          ∏ i, C (ρ ^ (l i).degree) * X (i, l i)) *
          (∏ j, hermiteMv (pairExp k l j)).map (algebraMap ℝ _)) := by
        rw [hH]
        simp only [prod_mul_distrib, map_mul, map_prod]
        ring_nf
    _ = _ := by
        rw [expect_C_mul, expect_map, hE, coeff_map, coeff_truncExp_C_mul (isHomogeneous_pairSum _),
          degree_expXY, pow_add, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
          Fintype.prod_prod_type, Fintype.prod_bool]
        simp only [pairExp, Bool.cond_true, Bool.cond_false, algebraMap_eq, map_mul, map_prod,
          weight, hweight, prod_mul_distrib]
        ring

end SoS.Gaussian.Certificate
