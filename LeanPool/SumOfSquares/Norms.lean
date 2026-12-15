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

public import LeanPool.SumOfSquares.MvPolynomial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Coefficient norms

Norms of the coefficient vector of a real polynomial, which measure the size of sum-of-squares
proofs and the error of approximate satisfaction.

* `SoS.coeffNorm1 p`: the norm `‖p‖₁`, the sum of the absolute values of the coefficients. It is
  submultiplicative, `‖p q‖₁ ≤ ‖p‖₁ ‖q‖₁` (`SoS.coeffNorm1_mul_le`), and grows by at most
  `β^deg p` when polynomials of `‖·‖₁ ≤ β`, `β ≥ 1`, are substituted (`SoS.coeffNorm1_aeval_le`),
  and does not grow under renaming (`SoS.coeffNorm1_rename_le`, with equality for injective
  renamings, `SoS.coeffNorm1_rename_of_injective`).
  Bounds on sums, products, and powers follow from bounds on the parts
  (`SoS.coeffNorm1_mul_le_of_le`, `SoS.coeffNorm1_pow_le_of_le`, `SoS.coeffNorm1_sum_le_card_mul`).
  The squared norm has `‖∑ᵢ xᵢ²‖₁ = |σ|` (`SoS.coeffNorm1_sum_X_sq`).
* `SoS.coeffNorm p`: the Euclidean norm `‖p‖₂`, with `‖h m‖₂ ≤ ‖h‖₂ ‖m‖₁`
  (`SoS.coeffNorm_mul_le_coeffNorm_mul_coeffNorm1`) and `‖p‖₂ ≤ ‖p‖₁`
  (`SoS.coeffNorm_le_coeffNorm1`).
* Values: `|p(b)| ≤ ‖p‖₁ M^deg p` when every `|bᵢ| ≤ M`, `M ≥ 1` (`SoS.abs_eval_le`), and
  `|p(b)| ≤ ‖p‖₁ M^r` for `p` homogeneous of degree `r` (`SoS.abs_eval_le_of_isHomogeneous`).
* `SoS.iterCoeffNorm1 F`: the norm `‖F‖₁ = ∑_β ‖F_β‖₁` of a polynomial `F = ∑_β F_β x^β` with
  real polynomial coefficients `F_β`. It is submultiplicative (`SoS.iterCoeffNorm1_mul_le`,
  `SoS.iterCoeffNorm1_prod_le`), and
  `‖∂ᵢ F‖₁ ≤ d ‖F‖₁` for `F` of degree at most `d` in `x` (`SoS.iterCoeffNorm1_pderiv_le`).

The `positivity` tactic knows that `‖p‖₂` and `‖p‖₁` are nonnegative.
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*}

/-- The Euclidean norm of the coefficient vector of a real polynomial. -/
noncomputable def coeffNorm (p : MvPolynomial σ ℝ) : ℝ :=
  Real.sqrt (∑ m ∈ p.support, p.coeff m ^ 2)

/-- The sum `‖p‖₁` of the absolute values of the coefficients of a real polynomial. -/
noncomputable def coeffNorm1 (p : MvPolynomial σ ℝ) : ℝ :=
  ∑ m ∈ p.support, |p.coeff m|

theorem coeffNorm_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ coeffNorm p :=
  Real.sqrt_nonneg _

theorem coeffNorm1_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ coeffNorm1 p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem coeffNorm_zero : coeffNorm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [coeffNorm]

@[simp] theorem coeffNorm1_zero : coeffNorm1 (0 : MvPolynomial σ ℝ) = 0 := by
  simp [coeffNorm1]

/-- `‖p‖₂` may be computed over any finite set of monomials containing the support. -/
theorem coeffNorm_eq_of_support_subset {p : MvPolynomial σ ℝ} {U : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ U) : coeffNorm p = Real.sqrt (∑ m ∈ U, p.coeff m ^ 2) := by
  unfold coeffNorm
  congr 1
  refine Finset.sum_subset h fun m _ hm ↦ ?_
  rw [notMem_support_iff.1 hm]
  ring

/-- `‖p‖₁` may be computed over any finite set of monomials containing the support. -/
theorem coeffNorm1_eq_of_support_subset {p : MvPolynomial σ ℝ} {U : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ U) : coeffNorm1 p = ∑ m ∈ U, |p.coeff m| := by
  unfold coeffNorm1
  refine Finset.sum_subset h fun m _ hm ↦ ?_
  rw [notMem_support_iff.1 hm, abs_zero]

/-- The triangle inequality for `‖·‖₂`. -/
theorem coeffNorm_add_le (p q : MvPolynomial σ ℝ) :
    coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  classical
  set U := p.support ∪ q.support
  rw [coeffNorm_eq_of_support_subset (support_add.trans le_rfl : (p + q).support ⊆ U),
    coeffNorm_eq_of_support_subset (Finset.subset_union_left : p.support ⊆ U),
    coeffNorm_eq_of_support_subset (Finset.subset_union_right : q.support ⊆ U)]
  set a := ∑ m ∈ U, p.coeff m ^ 2
  set b := ∑ m ∈ U, q.coeff m ^ 2
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- `∑ pq ≤ √a √b` by Cauchy–Schwarz.
  have hcs : ∑ m ∈ U, p.coeff m * q.coeff m ≤ Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_mul ha]
    calc ∑ m ∈ U, p.coeff m * q.coeff m ≤ |∑ m ∈ U, p.coeff m * q.coeff m| := le_abs_self _
      _ = Real.sqrt ((∑ m ∈ U, p.coeff m * q.coeff m) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hsum : ∑ m ∈ U, (p + q).coeff m ^ 2 =
      a + 2 * ∑ m ∈ U, p.coeff m * q.coeff m + b := by
    simp only [a, b, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    ring
  rw [hsum]
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have h0 : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc Real.sqrt (a + 2 * ∑ m ∈ U, p.coeff m * q.coeff m + b)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq h0

theorem coeffNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffNorm_add_le _ _).trans (add_le_add_right ih _)

@[simp] theorem coeffNorm_smul (c : ℝ) (p : MvPolynomial σ ℝ) :
    coeffNorm (c • p) = |c| * coeffNorm p := by
  rw [coeffNorm_eq_of_support_subset (support_smul : (c • p).support ⊆ p.support), coeffNorm]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Multiplying by a monomial shifts the coefficients, so it preserves `‖·‖₂`. -/
@[simp] theorem coeffNorm_monomial_mul (α : σ →₀ ℕ) (p : MvPolynomial σ ℝ) :
    coeffNorm (monomial α 1 * p) = coeffNorm p := by
  classical
  have hsupp : (monomial α (1 : ℝ) * p).support ⊆ p.support.image (α + ·) := by
    intro m hm
    have := support_mul (monomial α (1 : ℝ)) p hm
    rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_add] at this
    obtain ⟨x, hx, y, hy, rfl⟩ := this
    rw [Finset.mem_singleton.1 hx]
    exact Finset.mem_image_of_mem _ hy
  rw [coeffNorm_eq_of_support_subset hsupp, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
  simp [coeffNorm, coeff_monomial_mul]

@[simp] theorem coeffNorm_monomial (s : σ →₀ ℕ) (a : ℝ) : coeffNorm (monomial s a) = |a| := by
  classical
  rw [coeffNorm_eq_of_support_subset (support_monomial_subset : (monomial s a).support ⊆ {s})]
  simp [Real.sqrt_sq_eq_abs]

@[simp] theorem coeffNorm_C (a : ℝ) : coeffNorm (C a : MvPolynomial σ ℝ) = |a| := by
  rw [C_apply, coeffNorm_monomial]

@[simp] theorem coeffNorm_one : coeffNorm (1 : MvPolynomial σ ℝ) = 1 := by
  simpa using coeffNorm_C (σ := σ) 1

@[simp] theorem coeffNorm_X (i : σ) : coeffNorm (X i : MvPolynomial σ ℝ) = 1 := by
  rw [X, coeffNorm_monomial, abs_one]

@[simp] theorem coeffNorm_neg (p : MvPolynomial σ ℝ) : coeffNorm (-p) = coeffNorm p := by
  simpa using coeffNorm_smul (-1) p

/-- `‖h m‖₂ ≤ ‖h‖₂ ‖m‖₁`. -/
theorem coeffNorm_mul_le_coeffNorm_mul_coeffNorm1 (h m : MvPolynomial σ ℝ) :
    coeffNorm (h * m) ≤ coeffNorm h * coeffNorm1 m := by
  classical
  have hm : h * m = ∑ α ∈ m.support, m.coeff α • (monomial α 1 * h) := by
    conv_lhs => rw [m.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one, mul_comm]
  rw [hm, coeffNorm1, Finset.mul_sum]
  refine (coeffNorm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [coeffNorm_smul, coeffNorm_monomial_mul, mul_comm]

theorem coeffNorm1_add_le (p q : MvPolynomial σ ℝ) :
    coeffNorm1 (p + q) ≤ coeffNorm1 p + coeffNorm1 q := by
  classical
  set U := p.support ∪ q.support
  rw [coeffNorm1_eq_of_support_subset (support_add.trans le_rfl : (p + q).support ⊆ U),
    coeffNorm1_eq_of_support_subset (Finset.subset_union_left : p.support ⊆ U),
    coeffNorm1_eq_of_support_subset (Finset.subset_union_right : q.support ⊆ U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact abs_add_le _ _

theorem coeffNorm1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffNorm1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffNorm1_add_le _ _).trans (add_le_add_right ih _)

@[simp] theorem coeffNorm1_smul (c : ℝ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (c • p) = |c| * coeffNorm1 p := by
  rw [coeffNorm1_eq_of_support_subset (support_smul : (c • p).support ⊆ p.support), coeffNorm1,
    Finset.mul_sum]
  simp [abs_mul]

/-- Multiplying by a monomial shifts the coefficients, so it preserves `‖·‖₁`. -/
@[simp] theorem coeffNorm1_monomial_mul (α : σ →₀ ℕ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (monomial α 1 * p) = coeffNorm1 p := by
  classical
  have hsupp : (monomial α (1 : ℝ) * p).support ⊆ p.support.image (α + ·) := by
    intro m hm
    have := support_mul (monomial α (1 : ℝ)) p hm
    rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_add] at this
    obtain ⟨x, hx, y, hy, rfl⟩ := this
    rw [Finset.mem_singleton.1 hx]
    exact Finset.mem_image_of_mem _ hy
  rw [coeffNorm1_eq_of_support_subset hsupp,
    Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
  simp [coeffNorm1, coeff_monomial_mul]

/-- `‖g h‖₁ ≤ ‖g‖₁ ‖h‖₁`. -/
theorem coeffNorm1_mul_le (g h : MvPolynomial σ ℝ) :
    coeffNorm1 (g * h) ≤ coeffNorm1 g * coeffNorm1 h := by
  classical
  have hg : g * h = ∑ α ∈ g.support, g.coeff α • (monomial α 1 * h) := by
    conv_lhs => rw [g.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
  rw [hg]
  conv_rhs => rw [coeffNorm1, Finset.sum_mul]
  refine (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [coeffNorm1_smul, coeffNorm1_monomial_mul]

/-- `‖g‖₁² ≤ (number of monomials) · ‖g‖₂²`, by Cauchy–Schwarz. -/
theorem coeffNorm1_sq_le_card_support_mul_coeffNorm_sq (g : MvPolynomial σ ℝ) :
    coeffNorm1 g ^ 2 ≤ g.support.card * coeffNorm g ^ 2 := by
  rw [coeffNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), coeffNorm1]
  have := sq_sum_le_card_mul_sum_sq (s := g.support) (f := fun m ↦ |g.coeff m|)
  simpa [sq_abs] using this

theorem abs_coeff_le_coeffNorm1 (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |p.coeff m| ≤ coeffNorm1 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m ↦ |p.coeff m|) (fun _ _ ↦ abs_nonneg _) hm
  · rw [notMem_support_iff.1 hm, abs_zero]
    exact coeffNorm1_nonneg p

/-- `∑_{m ∈ T} |[m] p| ≤ ‖p‖₁` for every finite set `T` of monomials. -/
theorem sum_abs_coeff_le_coeffNorm1 (p : MvPolynomial σ ℝ) (T : Finset (σ →₀ ℕ)) :
    ∑ m ∈ T, |p.coeff m| ≤ coeffNorm1 p := by
  classical
  rw [coeffNorm1_eq_of_support_subset
    (Finset.subset_union_right : p.support ⊆ T ∪ p.support)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ abs_nonneg _

@[simp] theorem coeffNorm1_monomial (s : σ →₀ ℕ) (a : ℝ) : coeffNorm1 (monomial s a) = |a| := by
  classical
  rw [coeffNorm1_eq_of_support_subset (support_monomial_subset : (monomial s a).support ⊆ {s})]
  simp

@[simp] theorem coeffNorm1_C (a : ℝ) : coeffNorm1 (C a : MvPolynomial σ ℝ) = |a| :=
  coeffNorm1_monomial 0 a

@[simp] theorem coeffNorm1_one : coeffNorm1 (1 : MvPolynomial σ ℝ) = 1 := by
  simpa using coeffNorm1_C (σ := σ) 1

@[simp] theorem coeffNorm1_X (i : σ) : coeffNorm1 (X i : MvPolynomial σ ℝ) = 1 := by
  rw [X, coeffNorm1_monomial, abs_one]

@[simp] theorem coeffNorm1_X_pow (i : σ) (n : ℕ) :
    coeffNorm1 (X i ^ n : MvPolynomial σ ℝ) = 1 := by
  rw [X_pow_eq_monomial, coeffNorm1_monomial, abs_one]

@[simp] theorem coeffNorm1_X_mul (i : σ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (X i * p) = coeffNorm1 p :=
  coeffNorm1_monomial_mul _ p

@[simp] theorem coeffNorm1_neg (p : MvPolynomial σ ℝ) : coeffNorm1 (-p) = coeffNorm1 p := by
  simpa using coeffNorm1_smul (-1) p

theorem coeffNorm1_sub_le (p q : MvPolynomial σ ℝ) :
    coeffNorm1 (p - q) ≤ coeffNorm1 p + coeffNorm1 q := by
  simpa [sub_eq_add_neg, coeffNorm1_neg] using coeffNorm1_add_le p (-q)

@[simp] theorem coeffNorm1_C_mul (a : ℝ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (C a * p) = |a| * coeffNorm1 p := by
  rw [← smul_eq_C_mul, coeffNorm1_smul]

theorem coeffNorm1_pow_le (p : MvPolynomial σ ℝ) (n : ℕ) :
    coeffNorm1 (p ^ n) ≤ coeffNorm1 p ^ n := by
  induction n with
  | zero => simp [coeffNorm1_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeffNorm1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffNorm1_nonneg _))

theorem coeffNorm1_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffNorm1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNorm1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffNorm1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (coeffNorm1_nonneg _))

/-- `‖p‖₂ ≤ ‖p‖₁`. -/
theorem coeffNorm_le_coeffNorm1 (p : MvPolynomial σ ℝ) : coeffNorm p ≤ coeffNorm1 p := by
  rw [coeffNorm, coeffNorm1]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc ∑ m ∈ p.support, p.coeff m ^ 2 = ∑ m ∈ p.support, |p.coeff m| ^ 2 := by
        simp only [sq_abs]
    _ ≤ (∑ m ∈ p.support, |p.coeff m|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- A bound `‖p‖₁ ≤ c` gives `‖p^j‖₁ ≤ c^j`. -/
theorem coeffNorm1_pow_le_of_le {p : MvPolynomial σ ℝ} {c : ℝ} (h : coeffNorm1 p ≤ c) (j : ℕ) :
    coeffNorm1 (p ^ j) ≤ c ^ j :=
  (coeffNorm1_pow_le p j).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) h j)

theorem coeffNorm1_add_le_of_le {p q : MvPolynomial σ ℝ} {a b : ℝ} (hp : coeffNorm1 p ≤ a)
    (hq : coeffNorm1 q ≤ b) : coeffNorm1 (p + q) ≤ a + b :=
  (coeffNorm1_add_le _ _).trans (add_le_add hp hq)

theorem coeffNorm1_sub_le_of_le {p q : MvPolynomial σ ℝ} {a b : ℝ} (hp : coeffNorm1 p ≤ a)
    (hq : coeffNorm1 q ≤ b) : coeffNorm1 (p - q) ≤ a + b :=
  (coeffNorm1_sub_le _ _).trans (add_le_add hp hq)

theorem coeffNorm1_mul_le_of_le {p q : MvPolynomial σ ℝ} {a b : ℝ} (hp : coeffNorm1 p ≤ a)
    (hq : coeffNorm1 q ≤ b) : coeffNorm1 (p * q) ≤ a * b :=
  (coeffNorm1_mul_le _ _).trans
    (mul_le_mul hp hq (coeffNorm1_nonneg _) ((coeffNorm1_nonneg _).trans hp))

/-- A product of variables, a monomial with coefficient `1`, has `‖·‖₁ = 1`. -/
theorem coeffNorm1_prod_X {ι : Type*} (s : Finset ι) (Q : ι → σ) :
    coeffNorm1 (∏ j ∈ s, X (Q j) : MvPolynomial σ ℝ) = 1 := by
  rw [prod_X_eq_monomial, coeffNorm1_monomial, abs_one]

/-- The squared norm `∑ᵢ xᵢ²` has `‖·‖₁ = |σ|`. -/
theorem coeffNorm1_sum_X_sq [Fintype σ] :
    coeffNorm1 (∑ i, X i ^ 2 : MvPolynomial σ ℝ) = Fintype.card σ := by
  classical
  have hinj : Set.InjOn (fun i : σ ↦ Finsupp.single i 2) (Finset.univ : Finset σ) :=
    fun i _ j _ h ↦ (Finsupp.single_left_inj two_ne_zero).1 h
  rw [coeffNorm1_eq_of_support_subset (U := Finset.univ.image fun i ↦ Finsupp.single i 2),
    Finset.sum_image hinj]
  · simp [coeff_X_pow, Finsupp.single_left_inj two_ne_zero]
  · intro m hm
    have h := support_sum hm
    simp only [Finset.mem_biUnion, support_X_pow, Finset.mem_singleton] at h
    obtain ⟨i, -, rfl⟩ := h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- A sum over a set of polynomials of `‖·‖₁ ≤ b` has `‖·‖₁ ≤ |T| b`. -/
theorem coeffNorm1_sum_le_card_mul {ι : Type*} (T : Finset ι) (f : ι → MvPolynomial σ ℝ) {b : ℝ}
    (hf : ∀ j ∈ T, coeffNorm1 (f j) ≤ b) : coeffNorm1 (∑ j ∈ T, f j) ≤ T.card * b := by
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ j ∈ T, coeffNorm1 (f j) ≤ ∑ _j ∈ T, b := Finset.sum_le_sum hf
    _ = T.card * b := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A determinant of an `n × n` matrix with entries of `‖·‖₁ ≤ c` has `‖·‖₁ ≤ n! c^n`. -/
theorem coeffNorm1_det_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℝ)) {c : ℝ} (h : ∀ i j, coeffNorm1 (M i j) ≤ c) :
    coeffNorm1 M.det ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  rw [Matrix.det_apply]
  refine (coeffNorm1_sum_le_card_mul _ _ fun σ _ ↦ ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_perm])
  have hp : coeffNorm1 (∏ i, M (σ i) i) ≤ c ^ Fintype.card n :=
    ((coeffNorm1_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ ↦ coeffNorm1_nonneg _)
      fun i _ ↦ h _ _)).trans_eq (by rw [Finset.prod_const, Finset.card_univ])
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rwa [hσ, one_smul]
  · rwa [hσ, Units.neg_smul, one_smul, coeffNorm1_neg]

theorem coeffNorm1_one_sub_X_le (i : σ) : coeffNorm1 (1 - X i : MvPolynomial σ ℝ) ≤ 2 :=
  (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_one, coeffNorm1_X]; norm_num)

/-- `‖·‖₁` of a list sum. -/
theorem coeffNorm1_list_sum_le (l : List (MvPolynomial σ ℝ)) :
    coeffNorm1 l.sum ≤ (l.map coeffNorm1).sum := by
  induction l with
  | nil => simp [coeffNorm1]
  | cons p l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (coeffNorm1_add_le _ _).trans (add_le_add le_rfl ih)

/-- Every coefficient is at most `‖·‖₂`. -/
theorem abs_coeff_le_coeffNorm (p : MvPolynomial σ ℝ) (s : σ →₀ ℕ) :
    |p.coeff s| ≤ coeffNorm p := by
  classical
  by_cases hs : s ∈ p.support
  · rw [coeffNorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun m => p.coeff m ^ 2)
      (fun _ _ => sq_nonneg _) hs)
  · rw [notMem_support_iff.1 hs, abs_zero]
    exact coeffNorm_nonneg p

/-! ### Substitution and values -/

/-- Substituting polynomials `φ i` with `‖φ i‖₁ ≤ β`, `β ≥ 1`, for the variables multiplies
`‖·‖₁` by at most `β^deg`. -/
theorem coeffNorm1_aeval_le {τ : Type*} (φ : σ → MvPolynomial τ ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hφ : ∀ i, coeffNorm1 (φ i) ≤ β) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (aeval φ p) ≤ coeffNorm1 p * β ^ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coeffNorm1_sum_le _ _).trans ?_
  rw [coeffNorm1, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have h1 : coeffNorm1 (m.prod fun i k ↦ φ i ^ k) ≤ β ^ p.totalDegree := by
    rw [Finsupp.prod]
    refine (coeffNorm1_prod_le _ _).trans ?_
    calc ∏ i ∈ m.support, coeffNorm1 (φ i ^ m i) ≤ ∏ i ∈ m.support, β ^ m i :=
          Finset.prod_le_prod₀ (fun i _ ↦ coeffNorm1_nonneg _) fun i _ ↦
            (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) (hφ i) _)
      _ = β ^ (m.sum fun _ e ↦ e) := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      _ ≤ β ^ p.totalDegree := pow_le_pow_right₀ hβ (le_totalDegree hm)
  rw [aeval_monomial, algebraMap_eq, coeffNorm1_C_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Renaming the variables does not increase `‖·‖₁`. -/
theorem coeffNorm1_rename_le {τ : Type*} (e : σ → τ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (rename e p) ≤ coeffNorm1 p := by
  rw [rename_eq_aeval]
  refine (coeffNorm1_aeval_le _ le_rfl (fun _ ↦ (coeffNorm1_X _).le) p).trans_eq ?_
  rw [one_pow, mul_one]

/-- Renaming the variables injectively preserves `‖·‖₁`. -/
theorem coeffNorm1_rename_of_injective {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (p : MvPolynomial σ ℝ) : coeffNorm1 (rename e p) = coeffNorm1 p := by
  classical
  rw [coeffNorm1, coeffNorm1, support_rename_of_injective he,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective he h]
  simp only [coeff_rename_mapDomain e he]

/-- A monomial `bᵐ` is at most `M^deg m` in absolute value when every `|bᵢ| ≤ M`. -/
theorem abs_prod_pow_le {b : σ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M) (m : σ →₀ ℕ) :
    |∏ i ∈ m.support, b i ^ m i| ≤ M ^ m.degree := by
  rw [Finset.abs_prod, show m.degree = ∑ i ∈ m.support, m i from rfl,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i) _

/-- A homogeneous polynomial `p` of degree `r` has `|p(b)| ≤ ‖p‖₁ M^r` when every `|bᵢ| ≤ M`. -/
theorem abs_eval_le_of_isHomogeneous {p : MvPolynomial σ ℝ} {r : ℕ} (hp : p.IsHomogeneous r)
    {b : σ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M) : |eval b p| ≤ coeffNorm1 p * M ^ r := by
  rw [eval_eq, coeffNorm1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hdeg : m.degree = r := not_not.1 fun h ↦ mem_support_iff.1 hm (hp.coeff_eq_zero h)
  rw [abs_mul, ← hdeg]
  exact mul_le_mul_of_nonneg_left (abs_prod_pow_le hb m) (abs_nonneg _)

/-- Every polynomial `p` has `|p(b)| ≤ ‖p‖₁ M^deg p` when every `|bᵢ| ≤ M` and `M ≥ 1`. -/
theorem abs_eval_le {p : MvPolynomial σ ℝ} {b : σ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ i, |b i| ≤ M) : |eval b p| ≤ coeffNorm1 p * M ^ p.totalDegree := by
  rw [eval_eq, coeffNorm1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_prod_pow_le hb m).trans
    (pow_le_pow_right₀ hM (le_totalDegree hm))) (abs_nonneg _)

/-! ### Polynomials with polynomial coefficients -/

section Iter

variable {ι : Type*}

/-- The norm `‖F‖₁ = ∑_β ‖F_β‖₁` of a polynomial `F = ∑_β F_β x^β` whose coefficients `F_β` are
real polynomials: the sum of the absolute values of all its real coefficients. -/
noncomputable def iterCoeffNorm1 (F : MvPolynomial ι (MvPolynomial σ ℝ)) : ℝ :=
  ∑ β ∈ F.support, coeffNorm1 (F.coeff β)

theorem iterCoeffNorm1_nonneg (F : MvPolynomial ι (MvPolynomial σ ℝ)) : 0 ≤ iterCoeffNorm1 F :=
  Finset.sum_nonneg fun _ _ ↦ coeffNorm1_nonneg _

/-- `‖F‖₁` may be computed over any finite set of monomials containing the support. -/
theorem iterCoeffNorm1_eq_of_support_subset {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    {U : Finset (ι →₀ ℕ)} (h : F.support ⊆ U) :
    iterCoeffNorm1 F = ∑ β ∈ U, coeffNorm1 (F.coeff β) := by
  unfold iterCoeffNorm1
  refine Finset.sum_subset h fun β _ hβ ↦ ?_
  rw [notMem_support_iff.1 hβ, coeffNorm1_zero]

@[simp] theorem iterCoeffNorm1_monomial (β : ι →₀ ℕ) (r : MvPolynomial σ ℝ) :
    iterCoeffNorm1 (monomial β r) = coeffNorm1 r := by
  classical
  rw [iterCoeffNorm1_eq_of_support_subset
    (support_monomial_subset : (monomial β r).support ⊆ {β})]
  simp

@[simp] theorem iterCoeffNorm1_C (r : MvPolynomial σ ℝ) :
    iterCoeffNorm1 (C r : MvPolynomial ι (MvPolynomial σ ℝ)) = coeffNorm1 r :=
  iterCoeffNorm1_monomial 0 r

@[simp] theorem iterCoeffNorm1_one :
    iterCoeffNorm1 (1 : MvPolynomial ι (MvPolynomial σ ℝ)) = 1 := by
  rw [← C_1, iterCoeffNorm1_C, coeffNorm1_one]

@[simp] theorem iterCoeffNorm1_neg (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (-F) = iterCoeffNorm1 F := by
  simp [iterCoeffNorm1, support_neg]

theorem iterCoeffNorm1_add_le (F G : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (F + G) ≤ iterCoeffNorm1 F + iterCoeffNorm1 G := by
  classical
  set U := F.support ∪ G.support
  rw [iterCoeffNorm1_eq_of_support_subset (support_add.trans le_rfl : (F + G).support ⊆ U),
    iterCoeffNorm1_eq_of_support_subset (Finset.subset_union_left : F.support ⊆ U),
    iterCoeffNorm1_eq_of_support_subset (Finset.subset_union_right : G.support ⊆ U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact coeffNorm1_add_le _ _

theorem iterCoeffNorm1_sub_le (F G : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (F - G) ≤ iterCoeffNorm1 F + iterCoeffNorm1 G := by
  simpa [sub_eq_add_neg] using iterCoeffNorm1_add_le F (-G)

theorem iterCoeffNorm1_sum_le {κ : Type*} (s : Finset κ)
    (F : κ → MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (∑ k ∈ s, F k) ≤ ∑ k ∈ s, iterCoeffNorm1 (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterCoeffNorm1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (iterCoeffNorm1_add_le _ _).trans (add_le_add_right ih _)

/-- `‖F G‖₁ ≤ ‖F‖₁ ‖G‖₁`. -/
theorem iterCoeffNorm1_mul_le (F G : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (F * G) ≤ iterCoeffNorm1 F * iterCoeffNorm1 G := by
  have e : F * G = ∑ β ∈ F.support, ∑ γ ∈ G.support,
      monomial (β + γ) (F.coeff β * G.coeff γ) := by
    conv_lhs => rw [F.as_sum, G.as_sum, Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [e]
  conv_rhs => rw [iterCoeffNorm1, iterCoeffNorm1, Finset.sum_mul_sum]
  refine (iterCoeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦
    (iterCoeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_))
  rw [iterCoeffNorm1_monomial]
  exact coeffNorm1_mul_le _ _

theorem iterCoeffNorm1_pow_le (F : MvPolynomial ι (MvPolynomial σ ℝ)) (n : ℕ) :
    iterCoeffNorm1 (F ^ n) ≤ iterCoeffNorm1 F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (iterCoeffNorm1_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (iterCoeffNorm1_nonneg _))

/-- `‖∏ₖ Fₖ‖₁ ≤ ∏ₖ ‖Fₖ‖₁`. -/
theorem iterCoeffNorm1_prod_le {κ : Type*} (t : Finset κ)
    (F : κ → MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (∏ k ∈ t, F k) ≤ ∏ k ∈ t, iterCoeffNorm1 (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    exact (iterCoeffNorm1_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (iterCoeffNorm1_nonneg _))

theorem iterCoeffNorm1_sub_le_of_le {F G : MvPolynomial ι (MvPolynomial σ ℝ)} {a b : ℝ}
    (hF : iterCoeffNorm1 F ≤ a) (hG : iterCoeffNorm1 G ≤ b) : iterCoeffNorm1 (F - G) ≤ a + b :=
  (iterCoeffNorm1_sub_le _ _).trans (add_le_add hF hG)

/-- A bound `‖F‖₁ ≤ a` gives `‖F^n‖₁ ≤ a^n`. -/
theorem iterCoeffNorm1_pow_le_of_le {F : MvPolynomial ι (MvPolynomial σ ℝ)} {a : ℝ}
    (hF : iterCoeffNorm1 F ≤ a) (n : ℕ) : iterCoeffNorm1 (F ^ n) ≤ a ^ n :=
  (iterCoeffNorm1_pow_le F n).trans (pow_le_pow_left₀ (iterCoeffNorm1_nonneg _) hF n)

/-- A sum over a set of polynomials of `‖·‖₁ ≤ b` has `‖·‖₁ ≤ |s| b`. -/
theorem iterCoeffNorm1_sum_le_card_mul {κ : Type*} (s : Finset κ)
    (F : κ → MvPolynomial ι (MvPolynomial σ ℝ)) {b : ℝ}
    (hF : ∀ k ∈ s, iterCoeffNorm1 (F k) ≤ b) : iterCoeffNorm1 (∑ k ∈ s, F k) ≤ s.card * b :=
  (iterCoeffNorm1_sum_le _ _).trans ((Finset.sum_le_sum hF).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul]))

/-- `‖∂ᵢ F‖₁ ≤ d ‖F‖₁` for `F` of degree at most `d` in `x`. -/
theorem iterCoeffNorm1_pderiv_le {F : MvPolynomial ι (MvPolynomial σ ℝ)} {d : ℕ}
    (hF : F.totalDegree ≤ d) (i : ι) : iterCoeffNorm1 (pderiv i F) ≤ d * iterCoeffNorm1 F := by
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [iterCoeffNorm1, Finset.mul_sum]
  refine (iterCoeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
  rw [pderiv_monomial, iterCoeffNorm1_monomial, ← C_eq_natCast, mul_comm, coeffNorm1_C_mul,
    Nat.abs_cast]
  have h : (β i : ℝ) ≤ d := by
    exact_mod_cast (Finsupp.le_degree i β).trans ((le_totalDegree hβ).trans hF)
  exact mul_le_mul_of_nonneg_right h (coeffNorm1_nonneg _)

end Iter

end SoS

/-! ### `positivity` extensions -/

namespace Mathlib.Meta.Positivity

open Lean Meta Qq

/-- Extension for the `positivity` tactic: the coefficient norm `‖p‖₂` is nonnegative. -/
@[positivity SoS.coeffNorm _]
meta def evalCoeffNorm : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(SoS.coeffNorm $p) =>
    assertInstancesCommute
    return .nonnegative q(SoS.coeffNorm_nonneg $p)
  | _, _, _ => throwError "not coeffNorm"

/-- Extension for the `positivity` tactic: the coefficient norm `‖p‖₁` is nonnegative. -/
@[positivity SoS.coeffNorm1 _]
meta def evalCoeffNorm1 : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(SoS.coeffNorm1 $p) =>
    assertInstancesCommute
    return .nonnegative q(SoS.coeffNorm1_nonneg $p)
  | _, _, _ => throwError "not coeffNorm1"

end Mathlib.Meta.Positivity
