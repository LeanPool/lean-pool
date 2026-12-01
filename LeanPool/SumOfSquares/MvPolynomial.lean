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

public import LeanPool.SumOfSquares.SumsOfSquares
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Algebra.MvPolynomial.Degrees
public import TauCeti.Algebra.MvPolynomial.Monad
public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.Data.Finsupp.Multiset
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Multivariate polynomials

General facts about multivariate polynomials that the library uses and Mathlib lacks.

* Degrees: of list sums (`MvPolynomial.totalDegree_list_sum_le`), of injective renamings
  (`MvPolynomial.totalDegree_rename_of_injective`), of monomials
  (`MvPolynomial.totalDegree_monomial_one`, `MvPolynomial.totalDegree_prod_X`,
  `MvPolynomial.totalDegree_prod_X_le`; a product of variables is a monomial,
  `MvPolynomial.prod_X_eq_monomial`) and of their combinations
  (`MvPolynomial.totalDegree_sum_C_mul_monomial_le`), of the squared norm `∑ᵢ xᵢ²`, a form of
  degree `2` (`MvPolynomial.isHomogeneous_sum_X_sq`, `MvPolynomial.totalDegree_sum_X_sq_le`), and
  of `∑ᵢ xᵢ² - 1` (`MvPolynomial.totalDegree_sum_X_sq_sub_one_le`; equal to `2` in at least one
  variable, `MvPolynomial.totalDegree_sum_X_sq_sub_one`), bounds from bounds on the parts
  (`MvPolynomial.totalDegree_mul_le_of_le`, `MvPolynomial.totalDegree_pow_le_of_le`, …), and of
  the equivalence `MvPolynomial.uniqueAlgEquiv` with univariate polynomials
  (`MvPolynomial.natDegree_uniqueAlgEquiv_le`, `MvPolynomial.totalDegree_uniqueAlgEquiv_symm_le`),
  which preserves evaluation (`MvPolynomial.eval_const_uniqueAlgEquiv`), and of the elementary
  symmetric polynomials (`MvPolynomial.totalDegree_esymm_le`).
* Degrees in one variable: `p` does not involve `xᵢ` iff `degreeOf i p = 0`
  (`MvPolynomial.degreeOf_eq_zero_iff`), and bounds for `Bʲ Aᵏ` and substitutions
  (`MvPolynomial.degreeOf_pow_mul_pow_le`, `MvPolynomial.degreeOf_aeval_le`).
* Exponents: a nonzero exponent is `eᵢ + m'` with `|m'| + 1 = |m|`
  (`Finsupp.exists_eq_single_add_of_ne_zero`).
* Multilinear polynomials `∑_{S ∈ L} f_S ∏_{i ∈ S} xᵢ`, with the indicator exponents
  `∑_{j ∈ S} eⱼ` of the sets `S` (`Finsupp.finset_sum_single_one_apply`,
  `Finsupp.support_sum_single_one`, `Finsupp.degree_sum_single_one`): they are combinations of
  monomials (`MvPolynomial.sum_C_mul_prod_X_eq_sum_monomial`), multilinear
  (`MvPolynomial.le_one_of_mem_support_sum_C_mul_prod_X`), of degree at most `max |S|`
  (`MvPolynomial.totalDegree_sum_C_mul_prod_X_le`).
* **Splitting off a variable** (`MvPolynomial.exists_eq_add_X_mul`): for `p` of degree at most `1`
  in `xₑ`, `p = a + xₑ b` with `b = ∂ₑ p` and `a = p - xₑ ∂ₑ p` not involving `xₑ`
  (`MvPolynomial.mem_support_sub_X_mul_pderiv`, `MvPolynomial.mem_support_pderiv`), multilinear if
  `p` is (`MvPolynomial.le_one_of_mem_support_sub_X_mul_pderiv`,
  `MvPolynomial.le_one_of_mem_support_pderiv`).
* Coefficients in an `R`-algebra `A`: a polynomial over `A` is the combination of the monomials
  over `R` with its coefficients (`MvPolynomial.eq_sum_C_coeff_mul_map_monomial`).
* Homogeneous components: the top component of `q²` is the square of that of `q`, also for
  integer weights (`MvPolynomial.weightedHomogeneousComponent_mul_self`); a form of degree `d`
  scales by `t^d` (`MvPolynomial.IsHomogeneous.eval_smul`).
* Counting monomials: in `n` variables there are at most `(n + 1)^d` monomials of degree at most
  `d` (`Finsupp.card_le_of_degree_le`, `MvPolynomial.card_support_le`), and a monomial of degree
  at most `m + n` is a product of monomials of degrees at most `m` and `n`
  (`Finsupp.exists_add_eq_of_degree_le_add`).
* Partial derivatives: the Leibniz rule for products `MvPolynomial.pderiv_prod`,
  `∂ᵢ ∏_{j ∈ s} x_j = [i ∈ s] ∏_{j ∈ s ∖ {i}} x_j` (`MvPolynomial.pderiv_prod_X`), and
  `∂ᵢ (rename f p) = 0` for `i` outside the range of `f`
  (`MvPolynomial.pderiv_rename_of_notMem_range`), and degrees: a nonzero `∂ᵢ p` has degree at
  most `deg p - 1` (`MvPolynomial.totalDegree_pderiv_add_one_le`,
  `MvPolynomial.totalDegree_pderiv_le_sub_one`).
* Polynomials with polynomial coefficients: degree bounds on the coefficients of products, powers,
  and partial derivatives (`MvPolynomial.totalDegree_coeff_mul_le`,
  `MvPolynomial.totalDegree_coeff_prod_le`, `MvPolynomial.totalDegree_coeff_pow_le`,
  `MvPolynomial.totalDegree_coeff_pderiv_le`).
* Nonnegative coefficients, over an ordered semiring, are kept by sums, products, powers, and
  renamings (`MvPolynomial.coeff_mul_nonneg`, `MvPolynomial.coeff_rename_nonneg`, …).
* Polynomials over a formally real domain, such as `ℝ`, form a formally real ring.

Tau Ceti supplies the degrees of substitutions and partial derivatives
(`MvPolynomial.totalDegree_aeval_le`, `MvPolynomial.totalDegree_pderiv_le`,
`MvPolynomial.totalDegree_iterate_pderiv_le`), the decomposition into homogeneous components
(`MvPolynomial.sum_homogeneousComponent_of_totalDegree_le`,
`MvPolynomial.homogeneousComponent_totalDegree_ne_zero`), and the injectivity of indicator
exponents (`Finsupp.sum_single_one_injective`).
-/

@[expose] public section

namespace Finsupp

variable {σ : Type*}

/-- Every monomial of degree at most `d` is a sum of `d` terms, each a variable or `0`. -/
private theorem exists_fin_option_of_degree_le {d : ℕ} {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ∃ c : Fin d → Option σ, (∑ j, (c j).elim 0 fun i ↦ Finsupp.single i 1) = m := by
  classical
  induction d generalizing m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact ((Finsupp.degree_eq_zero_iff m).1 (Nat.le_zero.1 hm)).symm
  | succ d ih =>
    by_cases h0 : m = 0
    · exact ⟨fun _ ↦ none, by simp [h0]⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h0
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    have hsplit : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    have hdeg : (m - Finsupp.single i 1).degree ≤ d := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    obtain ⟨c, hc⟩ := ih hdeg
    refine ⟨Fin.cons (Option.some i) c, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Option.elim_some, hc]
    rw [add_comm, hsplit]

/-- In `n` variables there are at most `(n + 1)^d` monomials of degree at most `d`. -/
theorem card_le_of_degree_le [Fintype σ] (s : Finset (σ →₀ ℕ)) {d : ℕ}
    (h : ∀ m ∈ s, m.degree ≤ d) : s.card ≤ (Fintype.card σ + 1) ^ d := by
  classical
  let F : (Fin d → Option σ) → (σ →₀ ℕ) :=
    fun c ↦ ∑ j, (c j).elim 0 fun i ↦ Finsupp.single i 1
  calc s.card ≤ (Finset.univ.image F).card := by
        refine Finset.card_le_card fun m hm ↦ ?_
        obtain ⟨c, hc⟩ := exists_fin_option_of_degree_le (h m hm)
        exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (Fintype.card σ + 1) ^ d := by
        simp [Finset.card_univ, Fintype.card_option]

/-- An exponent of degree at most `m + n` is a sum of exponents of degrees at most `m` and `n`. -/
theorem exists_add_eq_of_degree_le_add {m n : ℕ} {β : σ →₀ ℕ} (hβ : β.degree ≤ m + n) :
    ∃ γ δ : σ →₀ ℕ, γ + δ = β ∧ γ.degree ≤ m ∧ δ.degree ≤ n := by
  classical
  induction m generalizing β with
  | zero => exact ⟨0, β, zero_add β, by simp, by omega⟩
  | succ m ih =>
    by_cases h0 : β = 0
    · exact ⟨0, 0, by simp [h0], by simp, by simp⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h0
    have hle : Finsupp.single i 1 ≤ β :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    have hsplit : β - Finsupp.single i 1 + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
    have hdeg := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at hdeg
    obtain ⟨γ, δ, hγδ, hγ, hδ⟩ := ih (β := β - Finsupp.single i 1) (by omega)
    refine ⟨γ + Finsupp.single i 1, δ, ?_, ?_, hδ⟩
    · rw [add_right_comm, hγδ, hsplit]
    · rw [map_add, Finsupp.degree_single]
      omega

/-! ### Indicators of sets -/

/-- The exponent `∑_{j ∈ S} eⱼ` of `∏_{j ∈ S} xⱼ` is the indicator of `S`. -/
theorem finset_sum_single_one_apply [DecidableEq σ] (S : Finset σ) (i : σ) :
    (∑ j ∈ S, single j 1 : σ →₀ ℕ) i = if i ∈ S then 1 else 0 := by
  simp only [Finset.sum_apply', single_apply, Finset.sum_ite_eq']

/-- The indicator exponent of `S` has support `S`. -/
theorem support_sum_single_one (S : Finset σ) : (∑ j ∈ S, single j 1 : σ →₀ ℕ).support = S := by
  classical
  ext j
  simp [mem_support_iff, finset_sum_single_one_apply]

/-- The indicator exponent of `S` has degree `|S|`. -/
theorem degree_sum_single_one (S : Finset σ) :
    (∑ j ∈ S, single j 1 : σ →₀ ℕ).degree = S.card := by
  simp [map_sum, degree_single]

/-- An exponent has degree at least the size of its support. -/
theorem card_support_le_degree (m : σ →₀ ℕ) : m.support.card ≤ m.degree := by
  rw [degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 hi)

/-- A nonzero exponent is `eᵢ + m'` with `|m'| + 1 = |m|`. -/
theorem exists_eq_single_add_of_ne_zero {ι : Type*} {m : ι →₀ ℕ} (hm : m ≠ 0) :
    ∃ i m', m = Finsupp.single i 1 + m' ∧ m'.degree + 1 = m.degree := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hm
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  have hm' : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := (add_tsub_cancel_of_le hle).symm
  refine ⟨i, m - Finsupp.single i 1, hm', ?_⟩
  conv_rhs => rw [hm']
  rw [map_add, Finsupp.degree_single, add_comm]

end Finsupp

namespace MvPolynomial

variable {σ : Type*}

/-- A list sum of polynomials of degree at most `k` has degree at most `k`. -/
theorem totalDegree_list_sum_le {R : Type*} [CommSemiring R] {l : List (MvPolynomial σ R)} {k : ℕ}
    (h : ∀ p ∈ l, p.totalDegree ≤ k) : l.sum.totalDegree ≤ k := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (h p List.mem_cons_self)
      (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

/-- Substitution by polynomials of degree at most `D` increases total degree by a factor
of at most `D`. -/
theorem totalDegree_aeval_le {τ R : Type*} [CommSemiring R] {f : σ → MvPolynomial τ R}
    {D : ℕ} (p : MvPolynomial σ R) (hf : ∀ i, (f i).totalDegree ≤ D) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  rw [aeval_eq_bind₁]
  exact totalDegree_bind₁_le hf p

/-- A finite set is determined by the exponent vector of its square-free monomial. -/
theorem _root_.Finsupp.sum_single_one_injective {ι : Type*} :
    Function.Injective (fun S : Finset ι ↦ ∑ i ∈ S, (Finsupp.single i 1 : ι →₀ ℕ)) := by
  classical
  intro S T h
  ext i
  have hEq := congrArg (fun m : ι →₀ ℕ ↦ m i) h
  simp only [Finsupp.finset_sum_single_one_apply] at hEq
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Renaming the variables injectively preserves the degree. -/
theorem totalDegree_rename_of_injective {τ R : Type*} [CommSemiring R] {e : σ → τ}
    (he : Function.Injective e) (p : MvPolynomial σ R) :
    (rename e p).totalDegree = p.totalDegree := by
  rw [← weightedTotalDegree_one, ← weightedTotalDegree_one,
    weightedTotalDegree_rename_of_injective he]
  rfl

/-- A polynomial `F` with coefficients in an `R`-algebra `A` is `∑_{β ∈ S} F_β x^β` for the
monomials `x^β` over `R`, over any `S` containing its support. -/
theorem eq_sum_C_coeff_mul_map_monomial {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {F : MvPolynomial σ A} {S : Finset (σ →₀ ℕ)} (hS : F.support ⊆ S) :
    F = ∑ β : S, C (F.coeff β) * (monomial (β : σ →₀ ℕ) (1 : R)).map (algebraMap R A) := by
  rw [Finset.sum_coe_sort S fun β ↦ C (F.coeff β) * (monomial β (1 : R)).map (algebraMap R A)]
  conv_lhs => rw [F.as_sum, Finset.sum_subset hS fun β _ hβ ↦ by
    rw [notMem_support_iff.1 hβ, monomial_zero]]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_monomial, map_one, C_mul_monomial, mul_one]

/-- The monomial `xˢ` has total degree `deg s`. -/
theorem totalDegree_monomial_one {R : Type*} [CommSemiring R] [Nontrivial R] (s : σ →₀ ℕ) :
    (monomial s (1 : R)).totalDegree = s.degree := by
  rw [totalDegree_monomial _ one_ne_zero]
  rfl

section Bounds

variable {R : Type*} [CommSemiring R] {p q : MvPolynomial σ R} {m n : ℕ}

theorem totalDegree_add_le_of_le (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    (p + q).totalDegree ≤ max m n :=
  (totalDegree_add _ _).trans (max_le_max hp hq)

theorem totalDegree_mul_le_of_le (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    (p * q).totalDegree ≤ m + n :=
  (totalDegree_mul _ _).trans (add_le_add hp hq)

theorem totalDegree_pow_le_of_le (n : ℕ) (hp : p.totalDegree ≤ m) :
    (p ^ n).totalDegree ≤ n * m :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left n hp)

theorem totalDegree_C_mul_le (a : R) (p : MvPolynomial σ R) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  rw [C_mul']
  exact totalDegree_smul_le a p

/-- A product of `|s|` polynomials of degree at most `d` has degree at most `|s| d`. -/
theorem totalDegree_prod_le_of_le {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R} {d : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∏ i ∈ s, f i).totalDegree ≤ s.card * d :=
  (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (smul_eq_mul _ _))

/-- A product of variables is a monomial: `∏_{i ∈ s} x_{v_i} = x^{∑_{i ∈ s} e_{v_i}}`. -/
theorem prod_X_eq_monomial {ι : Type*} (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, X (v i) : MvPolynomial σ R) = monomial (∑ i ∈ s, Finsupp.single (v i) 1) 1 :=
  (monomial_sum_one _ _).symm

/-- A product of `|s|` variables has degree `|s|`. -/
theorem totalDegree_prod_X [Nontrivial R] {ι : Type*} (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, X (v i) : MvPolynomial σ R).totalDegree = s.card := by
  rw [prod_X_eq_monomial, totalDegree_monomial_one, map_sum]
  simp [Finsupp.degree_single]

/-- A product of `|s|` variables has degree at most `|s|`. -/
theorem totalDegree_prod_X_le {ι : Type*} (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, X (v i) : MvPolynomial σ R).totalDegree ≤ s.card :=
  (totalDegree_prod_le_of_le s fun _ _ ↦ (totalDegree_monomial_le _ _).trans_eq
    (Finsupp.sum_single_index rfl)).trans_eq (mul_one _)

/-- The squared norm `∑ᵢ xᵢ²` is a form of degree `2`. -/
theorem isHomogeneous_sum_X_sq [Fintype σ] : (∑ i, X i ^ 2 : MvPolynomial σ R).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i 2

/-- The squared norm `∑ᵢ xᵢ²` has degree at most `2`. -/
theorem totalDegree_sum_X_sq_le [Fintype σ] :
    (∑ i, X i ^ 2 : MvPolynomial σ R).totalDegree ≤ 2 :=
  isHomogeneous_sum_X_sq.totalDegree_le

/-- A combination `∑_{β ∈ S} c_β x^β` of monomials of degree at most `t` has degree at most `t`. -/
theorem totalDegree_sum_C_mul_monomial_le {S : Finset (σ →₀ ℕ)} {t : ℕ}
    (hS : ∀ β ∈ S, β.degree ≤ t) (c : S → R) :
    (∑ β : S, C (c β) * monomial (β : σ →₀ ℕ) (1 : R)).totalDegree ≤ t :=
  totalDegree_finsetSum_le fun β _ ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_monomial_le _ _).trans (hS β β.property))

/-- `∑_{a ∈ A} c p = |A| c p`. -/
theorem sum_const_C_mul {α : Type*} (A : Finset α) (c : R) (p : MvPolynomial σ R) :
    ∑ _a ∈ A, C c * p = C (A.card * c) * p := by
  rw [Finset.sum_const, nsmul_eq_mul, map_mul, map_natCast, mul_assoc]

/-- The elementary symmetric polynomial `e_n` has degree at most `n`. -/
theorem totalDegree_esymm_le [Fintype σ] (n : ℕ) : (esymm σ R n).totalDegree ≤ n := by
  rw [esymm]
  exact totalDegree_finsetSum_le fun S hS ↦
    (totalDegree_prod_X_le S id).trans (Finset.mem_powersetCard.1 hS).2.le

/-! ### Multilinear polynomials -/

/-- `∑_{S ∈ L} f_S ∏_{i ∈ S} xᵢ = ∑_{S ∈ L} f_S x^{1_S}`. -/
theorem sum_C_mul_prod_X_eq_sum_monomial (L : Finset (Finset σ)) (f : Finset σ → R) :
    ∑ S ∈ L, C (f S) * ∏ i ∈ S, X i = ∑ S ∈ L, monomial (∑ j ∈ S, Finsupp.single j 1) (f S) :=
  Finset.sum_congr rfl fun S _ ↦ by rw [prod_X_eq_monomial S fun i ↦ i, C_mul_monomial, mul_one]

/-- `∑_{S ∈ L} f_S ∏_{i ∈ S} xᵢ` is multilinear. -/
theorem le_one_of_mem_support_sum_C_mul_prod_X (L : Finset (Finset σ)) (f : Finset σ → R)
    {β : σ →₀ ℕ} (hβ : β ∈ (∑ S ∈ L, C (f S) * ∏ i ∈ S, X i).support) (i : σ) : β i ≤ 1 := by
  classical
  rw [sum_C_mul_prod_X_eq_sum_monomial] at hβ
  obtain ⟨S, -, hβS⟩ := Finset.mem_biUnion.1 (support_sum hβ)
  rw [Finset.mem_singleton.1 (support_monomial_subset hβS), Finsupp.finset_sum_single_one_apply]
  split_ifs <;> simp

/-- The value of `∏_{i ∈ U} xᵢ` at the indicator vector of `T` is `[U ⊆ T]`. -/
theorem eval_prod_X_indicator [DecidableEq σ] (T U : Finset σ) :
    eval (fun i ↦ if i ∈ T then (1 : R) else 0) (∏ i ∈ U, X i) = if U ⊆ T then 1 else 0 := by
  rw [map_prod]
  simp only [eval_X]
  rw [Finset.prod_boole]
  rfl

/-- `∑_{S ∈ L} f_S ∏_{i ∈ S} xᵢ` has degree at most `d` when `|S| ≤ d` for `S ∈ L`. -/
theorem totalDegree_sum_C_mul_prod_X_le {L : Finset (Finset σ)} {d : ℕ}
    (hL : ∀ S ∈ L, S.card ≤ d) (f : Finset σ → R) :
    (∑ S ∈ L, C (f S) * ∏ i ∈ S, X i).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun S hS ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_prod_X_le S fun i ↦ i).trans (hL S hS))

end Bounds

section DegreeOf

variable {R : Type*} [CommSemiring R]

/-- `p` does not involve `xᵢ` exactly when it has degree `0` in `xᵢ`. -/
theorem degreeOf_eq_zero_iff {i : σ} {p : MvPolynomial σ R} :
    degreeOf i p = 0 ↔ ∀ m ∈ p.support, m i = 0 := by
  rw [← Nat.le_zero, degreeOf_le_iff]
  simp only [Nat.le_zero]

/-- `Bʲ Aᵏ` has degree at most `j b + k a` in `xᵢ` when `A`, `B` have degrees at most `a`, `b`. -/
theorem degreeOf_pow_mul_pow_le {A B : MvPolynomial σ R} {i : σ} {a b : ℕ}
    (hA : degreeOf i A ≤ a) (hB : degreeOf i B ≤ b) (j k : ℕ) :
    degreeOf i (B ^ j * A ^ k) ≤ j * b + k * a :=
  (degreeOf_mul_le _ _ _).trans (add_le_add
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hB))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hA)))

/-- `q(ψ)` has degree at most `deg q` in `xᵢ` when every `ψ_k` has degree at most `1` in `xᵢ`. -/
theorem degreeOf_aeval_le {τ A : Type*} [CommSemiring A] [Algebra R A]
    {ψ : τ → MvPolynomial σ A} {i : σ} (hψ : ∀ k, degreeOf i (ψ k) ≤ 1) (q : MvPolynomial τ R) :
    degreeOf i (aeval ψ q) ≤ q.totalDegree := by
  conv_lhs => rw [q.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le _ _ _).trans ((Finset.sum_le_sum fun k _ ↦ (degreeOf_pow_le _ _ _).trans
    (Nat.mul_le_mul_left _ (hψ k))).trans ?_)
  simp only [mul_one]
  exact le_totalDegree hd

end DegreeOf

/-- A determinant of an `n × n` matrix with entries of degree at most `d` has degree at most
`n d`. -/
theorem totalDegree_det_le_of_le {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n (MvPolynomial σ R)) {d : ℕ}
    (h : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ ↦ ?_
  have hp := totalDegree_prod_le_of_le Finset.univ fun i (_ : i ∈ Finset.univ) ↦ h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rwa [hσ, one_smul]
  · rwa [hσ, Units.neg_smul, one_smul, totalDegree_neg]

theorem totalDegree_sub_le_of_le {R : Type*} [CommRing R] {p q : MvPolynomial σ R} {m n : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) : (p - q).totalDegree ≤ max m n :=
  (totalDegree_sub _ _).trans (max_le_max hp hq)

/-- The sphere constraint `∑ᵢ xᵢ² - 1` has degree at most `2`. -/
theorem totalDegree_sum_X_sq_sub_one_le [Fintype σ] {R : Type*} [CommRing R] :
    (∑ i, X i ^ 2 - 1 : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_sub_le_of_le totalDegree_sum_X_sq_le totalDegree_one.le).trans (by simp)

/-- In at least one variable, the sphere constraint `∑ᵢ xᵢ² - 1` has degree `2`. -/
theorem totalDegree_sum_X_sq_sub_one [Fintype σ] [Nonempty σ] {R : Type*} [CommRing R]
    [Nontrivial R] : (∑ i, X i ^ 2 - 1 : MvPolynomial σ R).totalDegree = 2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  refine totalDegree_sum_X_sq_sub_one_le.antisymm ?_
  have hmem : Finsupp.single i₀ 2 ∈ (∑ i, X i ^ 2 - 1 : MvPolynomial σ R).support := by
    simp [X_pow_eq_monomial, coeff_monomial, coeff_one, Finsupp.single_left_inj,
      (Finsupp.single_ne_zero.2 two_ne_zero).symm]
  simpa using le_totalDegree hmem

/-- A polynomial in `n` variables of degree `d` has at most `(n + 1)^d` monomials. -/
theorem card_support_le [Fintype σ] {R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    p.support.card ≤ (Fintype.card σ + 1) ^ p.totalDegree :=
  Finsupp.card_le_of_degree_le _ fun _ hm ↦ le_totalDegree hm

/-- If `deg q ≤ D`, the degree-`2D` part of `q²` is the square of the degree-`D` part of `q`. -/
theorem homogeneousComponent_mul_self {R : Type*} [CommSemiring R] {q : MvPolynomial σ R}
    {D : ℕ} (hq : q.totalDegree ≤ D) :
    homogeneousComponent (2 * D) (q * q) =
      homogeneousComponent D q * homogeneousComponent D q := by
  have hcomp : ∀ i j, homogeneousComponent (2 * D)
      (homogeneousComponent i q * homogeneousComponent j q) =
        if 2 * D = i + j then homogeneousComponent i q * homogeneousComponent j q else 0 :=
    fun i j ↦ homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous i q).mul (homogeneousComponent_isHomogeneous j q)))
  conv_lhs => rw [← sum_homogeneousComponent_of_totalDegree_le hq, Finset.sum_mul_sum, map_sum]
  rw [Finset.sum_eq_single D]
  · rw [map_sum, Finset.sum_eq_single D]
    · rw [hcomp, ite_eq_left (two_mul D)]
    · intro j hj hjD
      rw [hcomp, ite_eq_right]
      simp only [Finset.mem_range] at hj
      omega
    · simp
  · intro i hi hiD
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hcomp, ite_eq_right]
    simp only [Finset.mem_range] at hi hj
    omega
  · simp

/-- If every monomial of `q` has weight at most `M`, the part of weight `2M` of `q²` is the square
of the part of weight `M` of `q`. -/
theorem weightedHomogeneousComponent_mul_self {R : Type*} [CommSemiring R] {w : σ → ℤ} {M : ℤ}
    {q : MvPolynomial σ R} (hq : ∀ β ∈ q.support, Finsupp.weight w β ≤ M) :
    weightedHomogeneousComponent w (2 * M) (q * q) =
      weightedHomogeneousComponent w M q * weightedHomogeneousComponent w M q := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h₁ : x.1 ∈ q.support
    · by_cases h₂ : x.2 ∈ q.support
      · have hsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = 2 * M := by
          rw [← map_add, Finset.mem_antidiagonal.1 hx, hd]
        have := hq _ h₁
        have := hq _ h₂
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · simp [notMem_support_iff.1 h₂]
    · simp [notMem_support_iff.1 h₁]
  · refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    split_ifs with h₁ h₂
    · exact absurd (by rw [← Finset.mem_antidiagonal.1 hx, map_add, h₁, h₂, two_mul]) hd
    all_goals simp

/-- Polynomials over a formally real domain form a formally real ring: a vanishing sum
of squares vanishes at every point. -/
instance {R : Type*} [CommRing R] [IsDomain R] [IsFormallyReal R] :
    IsFormallyReal (MvPolynomial σ R) :=
  IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs h ↦ by
    have : CharZero R := IsFormallyReal.charZero R
    have : Infinite R := Infinite.of_injective _ Nat.cast_injective
    refine MvPolynomial.funext fun x ↦ ?_
    have h' : eval x a * eval x a + eval x s = 0 := by simpa using congrArg (eval x) h
    rw [map_zero]
    exact mul_self_eq_zero.1 (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _)
      (hs.map (eval x)) h')

section PDeriv

variable {R : Type*} [CommSemiring R]

/-- **The Leibniz rule** for a finite product:
`∂ᵢ ∏_{j ∈ s} f_j = ∑_{j ∈ s} (∏_{k ∈ s ∖ {j}} f_k) ∂ᵢ f_j`. -/
theorem pderiv_prod {ι : Type*} [DecidableEq ι] {i : σ} {s : Finset ι}
    {f : ι → MvPolynomial σ R} :
    pderiv i (∏ j ∈ s, f j) = ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * pderiv i (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    · exact mul_comm _ _
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      Finset.prod_insert fun h ↦ ha (Finset.mem_of_mem_erase h), mul_assoc]

/-- `∂ᵢ ∏_{j ∈ s} x_j = [i ∈ s] ∏_{j ∈ s ∖ {i}} x_j`. -/
theorem pderiv_prod_X [DecidableEq σ] (i : σ) (s : Finset σ) :
    pderiv i (∏ j ∈ s, X j : MvPolynomial σ R) = if i ∈ s then ∏ j ∈ s.erase i, X j else 0 := by
  rw [pderiv_prod]
  simp only [pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' s i fun j ↦ ∏ k ∈ s.erase j, (X k : MvPolynomial σ R)

/-- A renamed polynomial does not depend on the variables outside the range of the renaming. -/
theorem pderiv_rename_of_notMem_range {τ : Type*} {f : σ → τ} {i : τ} (hi : i ∉ Set.range f)
    (p : MvPolynomial σ R) : pderiv i (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h => simp [Derivation.leibniz, h, pderiv_X_of_ne fun h' ↦ hi ⟨j, h'⟩]

/-- A nonzero partial derivative lowers the degree. -/
theorem totalDegree_pderiv_add_one_le {i : σ} {p : MvPolynomial σ R} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨β, hβ, heq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h)
    fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  have hc : (β + Finsupp.single i 1) ∈ p.support := by
    rw [mem_support_iff] at hβ ⊢
    rw [coeff_pderiv] at hβ
    exact left_ne_zero_of_mul hβ
  have := le_totalDegree hc
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl, Finsupp.sum_single_index rfl] at this
  rw [totalDegree, heq]
  exact this

/-- `∂ᵢ p` has degree at most `d - 1` for `p` of degree at most `d`. -/
theorem totalDegree_pderiv_le_sub_one {p : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    (i : σ) : (pderiv i p).totalDegree ≤ d - 1 :=
  (totalDegree_pderiv_le i p).trans (Nat.sub_le_sub_right hp 1)

end PDeriv

/-! ### Splitting off a variable -/

section Split

variable {R : Type*} [CommRing R] {p : MvPolynomial σ R} {e : σ}

/-- For `p` of degree at most `1` in `xₑ`, `(∂ₑ p)_γ = p_{γ + eₑ}` on the monomials `γ` without
`xₑ`, and `0` on the others. -/
private theorem coeff_pderiv_of_le_one (hp : ∀ m ∈ p.support, m e ≤ 1) (γ : σ →₀ ℕ) :
    (pderiv e p).coeff γ = if γ e = 0 then p.coeff (γ + Finsupp.single e 1) else 0 := by
  rw [coeff_pderiv]
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_add, mul_one]
  · rw [notMem_support_iff.1 fun hm ↦ h ?_, zero_mul]
    have := hp _ hm
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega

/-- For `p` of degree at most `1` in `xₑ`, `p - xₑ ∂ₑ p` is `p` at `xₑ = 0`: its coefficients are
those of `p` on the monomials without `xₑ`, and `0` on the others. -/
private theorem coeff_sub_X_mul_pderiv (hp : ∀ m ∈ p.support, m e ≤ 1) (γ : σ →₀ ℕ) :
    (p - X e * pderiv e p).coeff γ = if γ e = 0 then p.coeff γ else 0 := by
  classical
  rw [MvPolynomial.coeff_sub, coeff_X_mul']
  by_cases h : γ e = 0
  · rw [ite_eq_right (by simpa using h), ite_eq_left h, sub_zero]
  rw [ite_eq_left (Finsupp.mem_support_iff.2 h), ite_eq_right h, coeff_pderiv_of_le_one hp]
  have hle : Finsupp.single e 1 ≤ γ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h)
  by_cases h1 : γ e = 1
  · rw [ite_eq_left (by simp [h1]), tsub_add_cancel_of_le hle, sub_self]
  · rw [ite_eq_right (by simp; omega), notMem_support_iff.1 fun hm ↦ h1 ?_, sub_zero]
    have := hp γ hm
    omega

/-- The monomials of `p - xₑ ∂ₑ p` are monomials of `p` without `xₑ`, for `p` of degree at most
`1` in `xₑ`. -/
theorem mem_support_sub_X_mul_pderiv (hp : ∀ m ∈ p.support, m e ≤ 1) {γ : σ →₀ ℕ}
    (hγ : γ ∈ (p - X e * pderiv e p).support) : γ e = 0 ∧ γ ∈ p.support := by
  rw [mem_support_iff, coeff_sub_X_mul_pderiv hp] at hγ
  split_ifs at hγ with h
  · exact ⟨h, mem_support_iff.2 hγ⟩
  · exact absurd rfl hγ

/-- The monomials `γ` of `∂ₑ p` do not involve `xₑ`, and `γ + eₑ` is a monomial of `p`, for `p` of
degree at most `1` in `xₑ`. -/
theorem mem_support_pderiv (hp : ∀ m ∈ p.support, m e ≤ 1) {γ : σ →₀ ℕ}
    (hγ : γ ∈ (pderiv e p).support) : γ e = 0 ∧ γ + Finsupp.single e 1 ∈ p.support := by
  rw [mem_support_iff, coeff_pderiv_of_le_one hp] at hγ
  split_ifs at hγ with h
  · exact ⟨h, mem_support_iff.2 hγ⟩
  · exact absurd rfl hγ

/-- **Splitting off a variable**: `p = a + xₑ b` for `p` of degree at most `1` in `xₑ`, with
`a = p - xₑ ∂ₑ p` and `b = ∂ₑ p` not involving `xₑ`, the monomials of `a` being those of `p`
without `xₑ` and those of `b` those of `p` with `xₑ`, removed. -/
theorem exists_eq_add_X_mul (hp : ∀ m ∈ p.support, m e ≤ 1) :
    ∃ a b : MvPolynomial σ R, p = a + X e * b ∧ (∀ m ∈ a.support, m e = 0 ∧ m ∈ p.support) ∧
      ∀ m ∈ b.support, m e = 0 ∧ m + Finsupp.single e 1 ∈ p.support :=
  ⟨_, _, (sub_add_cancel _ _).symm, fun _ ↦ mem_support_sub_X_mul_pderiv hp,
    fun _ ↦ mem_support_pderiv hp⟩

/-- `p - xₑ ∂ₑ p` is multilinear for multilinear `p`. -/
theorem le_one_of_mem_support_sub_X_mul_pderiv (hp : ∀ m ∈ p.support, ∀ i, m i ≤ 1) (e : σ) :
    ∀ γ ∈ (p - X e * pderiv e p).support, ∀ i, γ i ≤ 1 := fun _ hγ ↦
  hp _ (mem_support_sub_X_mul_pderiv (fun m hm ↦ hp m hm e) hγ).2

/-- `∂ₑ p` is multilinear for multilinear `p`. -/
theorem le_one_of_mem_support_pderiv (hp : ∀ m ∈ p.support, ∀ i, m i ≤ 1) (e : σ) :
    ∀ γ ∈ (pderiv e p).support, ∀ i, γ i ≤ 1 := fun _ hγ i ↦
  (le_self_add.trans_eq (Finsupp.add_apply _ _ i).symm).trans
    (hp _ (mem_support_pderiv (fun m hm ↦ hp m hm e) hγ).2 i)

/-- `p - xₑ ∂ₑ p` has degree at most that of `p`, for `p` of degree at most `1` in `xₑ`. -/
theorem totalDegree_sub_X_mul_pderiv_le (hp : ∀ m ∈ p.support, m e ≤ 1) :
    (p - X e * pderiv e p).totalDegree ≤ p.totalDegree :=
  totalDegree_le_of_support_subset fun _ hγ ↦ (mem_support_sub_X_mul_pderiv hp hγ).2

end Split

/-! ### Polynomials with polynomial coefficients -/

section Coeff

variable {ι R : Type*} [CommSemiring R]

/-- Degree bounds on the coefficients of `F` and `G` add up on the coefficients of `F G`. -/
theorem totalDegree_coeff_mul_le {F G : MvPolynomial ι (MvPolynomial σ R)} {a b : ℕ}
    (hF : ∀ β, (F.coeff β).totalDegree ≤ a) (hG : ∀ β, (G.coeff β).totalDegree ≤ b)
    (β : ι →₀ ℕ) : ((F * G).coeff β).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun x _ ↦ totalDegree_mul_le_of_le (hF _) (hG _)

/-- A degree bound `a` on the coefficients of `F` gives `m a` on the coefficients of `F^m`. -/
theorem totalDegree_coeff_pow_le {F : MvPolynomial ι (MvPolynomial σ R)} {a : ℕ}
    (hF : ∀ β, (F.coeff β).totalDegree ≤ a) (m : ℕ) (β : ι →₀ ℕ) :
    ((F ^ m).coeff β).totalDegree ≤ m * a := by
  classical
  induction m generalizing β with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact totalDegree_coeff_mul_le ih hF β

/-- Partial derivatives keep degree bounds on the coefficients. -/
theorem totalDegree_coeff_pderiv_le {F : MvPolynomial ι (MvPolynomial σ R)} {a : ℕ}
    (hF : ∀ β, (F.coeff β).totalDegree ≤ a) (i : ι) (β : ι →₀ ℕ) :
    ((pderiv i F).coeff β).totalDegree ≤ a := by
  rw [coeff_pderiv, ← Nat.cast_succ, ← C_eq_natCast]
  exact (totalDegree_mul_le_of_le (hF _) (totalDegree_C _).le).trans_eq (add_zero a)

/-- Degree bounds on the coefficients add up along products. -/
theorem totalDegree_coeff_prod_le {κ : Type*} (t : Finset κ)
    {F : κ → MvPolynomial ι (MvPolynomial σ R)} {a : κ → ℕ}
    (hF : ∀ k ∈ t, ∀ β, ((F k).coeff β).totalDegree ≤ a k) (β : ι →₀ ℕ) :
    ((∏ k ∈ t, F k).coeff β).totalDegree ≤ ∑ k ∈ t, a k := by
  classical
  induction t using Finset.induction_on generalizing β with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact totalDegree_coeff_mul_le (hF k (Finset.mem_insert_self k t))
      (ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)) β

end Coeff

/-! ### Polynomials with nonnegative coefficients -/

section CoeffNonneg

variable {τ R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  {p q : MvPolynomial σ R}

theorem coeff_sum_nonneg {α : Type*} (s : Finset α) {f : α → MvPolynomial σ R}
    (h : ∀ a ∈ s, ∀ m, 0 ≤ (f a).coeff m) (m : σ →₀ ℕ) : 0 ≤ (∑ a ∈ s, f a).coeff m := by
  rw [coeff_sum]
  exact Finset.sum_nonneg fun a ha ↦ h a ha m

theorem coeff_mul_nonneg (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) (m : σ →₀ ℕ) :
    0 ≤ (p * q).coeff m := by
  classical
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

theorem coeff_prod_nonneg {α : Type*} (s : Finset α) {f : α → MvPolynomial σ R}
    (h : ∀ a ∈ s, ∀ m, 0 ≤ (f a).coeff m) (m : σ →₀ ℕ) : 0 ≤ (∏ a ∈ s, f a).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    exacts [zero_le_one, le_rfl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_nonneg (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)) m

theorem coeff_pow_nonneg (hp : ∀ m, 0 ≤ p.coeff m) (n : ℕ) (m : σ →₀ ℕ) :
    0 ≤ (p ^ n).coeff m := by
  simpa using coeff_prod_nonneg (Finset.range n) (fun _ _ ↦ hp) m

theorem coeff_X_nonneg (i : σ) (m : σ →₀ ℕ) : 0 ≤ (X i : MvPolynomial σ R).coeff m := by
  classical
  rw [coeff_X]
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem coeff_C_mul_nonneg {a : R} (ha : 0 ≤ a) (hp : ∀ m, 0 ≤ p.coeff m) (m : σ →₀ ℕ) :
    0 ≤ (C a * p).coeff m := by
  rw [coeff_C_mul]
  exact mul_nonneg ha (hp m)

theorem coeff_rename_nonneg (f : σ → τ) (hp : ∀ m, 0 ≤ p.coeff m) (m : τ →₀ ℕ) :
    0 ≤ (rename f p).coeff m := by
  classical
  rw [p.as_sum, map_sum, coeff_sum]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [hp d, le_rfl]

end CoeffNonneg

section Unique

open Polynomial

variable {R σ : Type*} [CommSemiring R] [Unique σ]

theorem natDegree_uniqueAlgEquiv_le (p : MvPolynomial σ R) :
    (uniqueAlgEquiv R σ p).natDegree ≤ p.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
  rw [coeff_uniqueAlgEquiv]
  refine coeff_eq_zero_of_totalDegree_lt ?_
  rcases eq_or_ne n 0 with rfl | h
  · omega
  · rwa [Finsupp.support_single _ h, Finset.sum_singleton, Finsupp.single_eq_same]

theorem totalDegree_uniqueAlgEquiv_symm_le (p : R[X]) :
    ((uniqueAlgEquiv R σ).symm p).totalDegree ≤ p.natDegree := by
  refine Finset.sup_le fun d hd ↦ ?_
  rw [mem_support_iff, coeff_uniqueAlgEquiv_symm] at hd
  rw [Finsupp.unique_single d]
  simpa using le_natDegree_of_ne_zero hd

/-- `p(t)` through `MvPolynomial.uniqueAlgEquiv`. -/
theorem eval_const_uniqueAlgEquiv (p : MvPolynomial σ R) (t : R) :
    (uniqueAlgEquiv R σ p).eval t = MvPolynomial.eval (fun _ ↦ t) p :=
  eval₂_const_uniqueAlgEquiv

end Unique

end MvPolynomial
