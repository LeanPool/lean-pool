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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The unit ball

Facts from the ball constraint `1 - ‖x‖² ≥ 0`, with `‖x‖² = ∑ᵢ xᵢ²` over the variables `xᵢ = X i`
of a finite type `σ` with `n` elements (the system `SoS.ballSystem σ`).

* **Powers of a bound** (`SoS.Derives.one_sub_pow_of_mem`): `{1 - p ≥ 0} ⊢ 1 - p^m ≥ 0` for a sum
  of squares `p` of degree at most `e` with `‖p‖₁ ≤ b`, in degree `m e`, with at most one
  hypothesis in each term of the proof, and size `(1 + b)^m`: `1 - p^m = (∑_{i < m} pⁱ) (1 - p)`.
* **Powers of the ball** (`SoS.Derives.ball_pow`): `1 - ‖x‖^{2m} ≥ 0`, in degree `2m`, with at
  most one hypothesis in each term of the proof, and size `(n + 1)^m`.
* **Dehomogenization** (`SoS.Derives.dehomogenize`): if `A` contains the ball constraint and
  `A ⊢ e ‖x‖^{2m} - g ≥ 0` in degree `k`, with at most `q` hypotheses in each term of the proof, and
  `e ≥ 0`, then `A ⊢ e - g ≥ 0` in degree `max k (2m)`, with at most `max q 1` hypotheses in each
  term of the proof, adding `e (n + 1)^m` to the size.
* **The Bombieri norm** (`SoS.bombieriNorm`): `[p] = (∑_α c_α² / multinomial(α))^{1/2}` for
  `p = ∑_α c_α x^α`; for a form of degree `k` it is `(∑_α (α!/k!) c_α²)^{1/2}`. It has
  `[p] ≤ ‖p‖₂ ≤ ‖p‖₁` (`SoS.bombieriNorm_le_coeffNorm`, `SoS.bombieriNorm_le_coeffNorm1`). For
  `p = ⟨v, x⟩^k` with `‖v‖ = 1`, `[p] = 1 = p(v)`, so the constant `[p]` below is attained.
* **The Bombieri bound for forms** (`SoS.Derives.two_mul_le_bombieriNorm_mul`): a form `p` of
  degree `a + b` has `2 p ≤ [p] (‖x‖^{2a} + ‖x‖^{2b})`, from no hypotheses, in degree
  `2 max(a, b)` and size `[p] (n^a + n^b) + 2 ‖p‖₁`. For `a = b = D`
  (`SoS.Derives.le_bombieriNorm_mul_pow`): `p ≤ [p] ‖x‖^{2D}`, in degree `2D` and size
  `[p] n^D + ‖p‖₁`.
* **The Bombieri bound on the ball** (`SoS.Derives.le_sum_bombieriNorm`,
  `SoS.Derives.neg_sum_bombieriNorm_le`): `-B ≤ p ≤ B` with `B = ∑_{k ≤ 2D} [p_k]` over the
  homogeneous components `p_k` of `p`, for every `p` of degree at most `2D`, in degree `2D`, with
  at most one hypothesis in each term of the proof, and size `2 B (n + 1)^D + ‖p‖₁`.
* **The ℓ₁ norm**: as `[p] ≤ ‖p‖₁` and `B ≤ ‖p‖₁`
  (`SoS.sum_bombieriNorm_homogeneousComponent_le_coeffNorm1`), the bounds also hold with `‖p‖₁`.

The Bombieri bounds come from a quadratic form in the monomials. Each `α` with `|α| = k` is the
multidegree of exactly `multinomial(α)` tuples `t ∈ σ^k` (compare the coefficients of
`(∑ᵢ xᵢ)^k = ∑_t ∏ⱼ x_{tⱼ}`). So with `x^I = ∏ⱼ x_{Iⱼ}` for `I ∈ σ^a`, `J ∈ σ^b` and
`K_{IJ} = c_α / multinomial(α)` for `α = deg I + deg J`: `p = ∑_{I,J} K_{IJ} x^I x^J`,
`∑_{I,J} K_{IJ}² = [p]²`, and `∑_{I,J} |K_{IJ}| = ‖p‖₁`. By Cauchy–Schwarz,
`2 uᵀ K w ≤ [p] (‖u‖² + ‖w‖²)`, so `[p] I - [[0, K], [Kᵀ, 0]]` is positive semidefinite, and
`SoS.Derives.quad_form_le` with `u_I = x^I`, `w_J = x^J` gives the bound for forms, since
`∑_I (x^I)² = ‖x‖^{2a}`. On the ball, apply it to each `p_k` with `a = ⌊k/2⌋`, `b = ⌈k/2⌉`, and
add `[p_k] (1 - ‖x‖^{2a}) + [p_k] (1 - ‖x‖^{2b}) ≥ 0`.

## References

* [S. B. Hopkins and J. Li, *Mixture models, robustness, and sum of squares proofs*][HL18]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*} [Fintype σ]

/-- The ball constraint `1 - ∑ᵢ xᵢ² ≥ 0`. -/
noncomputable def ballSystem (σ : Type*) [Fintype σ] : System σ :=
  System.ineqs {1 - ∑ i, X i ^ 2}

/-- The ball constraint `1 - ∑ᵢ xᵢ²` is a hypothesis of `SoS.ballSystem σ`. -/
theorem one_sub_sum_X_sq_mem_ballSystem :
    (1 - ∑ i, X i ^ 2 : MvPolynomial σ ℝ) ∈ (ballSystem σ).ineq :=
  Set.mem_singleton _

private theorem geom_sum_mul_le {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    (∑ i ∈ range m, b ^ i) * (1 + b) ≤ (1 + b) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', pow_zero, pow_succ]
    have h1 : ∑ i ∈ range m, b ^ (i + 1) = b * ∑ i ∈ range m, b ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h2 : 1 + b ≤ (1 + b) ^ m := le_self_pow₀ (by linarith) hm.ne'
      linarith [mul_le_mul_of_nonneg_left ih hb]

/-! ### Powers of the ball -/

namespace Derives

omit [Fintype σ] in
/-- **Powers of a bound**: `{1 - p ≥ 0} ⊢ 1 - p^m ≥ 0` for a sum of squares `p` with
`deg p ≤ e` and `‖p‖₁ ≤ b`, in degree `m e`, with at most one hypothesis in each term of the proof,
and size
`(1 + b)^m`.

No SoS source found; one minus a power of a polynomial is one minus the polynomial times a sum of
its powers. -/
theorem one_sub_pow_of_mem {A : System σ} {p : MvPolynomial σ ℝ} (hp : IsSumSq p)
    (hf : 1 - p ∈ A.ineq) {e : ℕ} (hd : p.totalDegree ≤ e) {b : ℝ} (hn : coeffNorm1 p ≤ b)
    (m : ℕ) : Derives A (m * e) 1 ((1 + b) ^ m) (1 - p ^ m) := by
  have hb : 0 ≤ b := (coeffNorm1_nonneg _).trans hn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Derives.zero A 0 1 zero_le_one
  set s := ∑ i ∈ range m, p ^ i
  have hs : IsSumSq s := IsSumSq.sum fun i _ ↦ IsSumSq.pow hp i
  have hsd : s.totalDegree ≤ (m - 1) * e := totalDegree_finsetSum_le fun i hi ↦
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left i hd).trans
      (Nat.mul_le_mul_right e (by have := mem_range.1 hi; omega)))
  have hsn : coeffNorm1 s ≤ ∑ i ∈ range m, b ^ i := (coeffNorm1_sum_le _ _).trans
    (sum_le_sum fun i _ ↦ coeffNorm1_pow_le_of_le hn i)
  have hd₁ : (1 - p).totalDegree ≤ e := (totalDegree_sub _ _).trans (max_le (by simp) hd)
  have hn₁ : coeffNorm1 (1 - p) ≤ 1 + b :=
    (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_one]; linarith)
  have h := (Derives.of_mem (q := 1) hf hd₁).mul_left hs
  refine (h.mono ?_ ?_).congr (geom_sum_mul_neg p m)
  · have : (m - 1) * e + e = m * e := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    omega
  · exact (mul_le_mul hsn hn₁ (coeffNorm1_nonneg _) (sum_nonneg fun i _ ↦ pow_nonneg hb i)).trans
      (geom_sum_mul_le hb m)

/-- **Powers of the ball**: `{1 - ‖x‖² ≥ 0} ⊢ 1 - ‖x‖^{2m} ≥ 0`, in degree `2m`, with at most one
hypothesis in each term of the proof, and size `(n + 1)^m`.

No SoS source found; one minus a power of a polynomial is one minus the polynomial times a sum of
its powers. -/
theorem ball_pow (m : ℕ) :
    Derives (ballSystem σ) (2 * m) 1 (((Fintype.card σ : ℝ) + 1) ^ m)
      (1 - (∑ i, X i ^ 2) ^ m) := by
  have := one_sub_pow_of_mem (IsSumSq.sum_sq univ X) (one_sub_sum_X_sq_mem_ballSystem (σ := σ))
    totalDegree_sum_X_sq_le coeffNorm1_sum_X_sq.le m
  rwa [mul_comm m 2, add_comm (1 : ℝ)] at this

/-- **Dehomogenization**: if `A` contains the ball constraint and `A ⊢ e ‖x‖^{2m} - g ≥ 0` in
degree `k`, with at most `q` hypotheses in each term of the proof, and size `Z`, and `e ≥ 0`, then
`A ⊢ e - g ≥ 0` in degree `max k (2m)`, with at most `max q 1` hypotheses in each term of the proof,
and size
`Z + e (n + 1)^m`. -/
theorem dehomogenize {A : System σ} (hA : (1 - ∑ i, X i ^ 2 : MvPolynomial σ ℝ) ∈ A.ineq)
    {e : ℝ} (he : 0 ≤ e) {k q m : ℕ} {Z : ℝ} {g : MvPolynomial σ ℝ}
    (h : Derives A k q Z (C e * (∑ i, X i ^ 2) ^ m - g)) :
    Derives A (max k (2 * m)) (max q 1) (Z + e * ((Fintype.card σ : ℝ) + 1) ^ m) (C e - g) := by
  have hsub : ballSystem σ ⊆ A :=
    ⟨Set.singleton_subset_iff.2 hA, Set.empty_subset _⟩
  have h₁ := (h.mono_degree (le_max_left k (2 * m))).mono_width (le_max_left q 1)
  have h₂ := (((ball_pow m).of_subset hsub).C_mul he).mono_degree (le_max_right k (2 * m))
  exact ((h₁.add (h₂.mono_width (le_max_right q 1))).congr (by ring))

end Derives

/-! ### The Bombieri bound -/

omit [Fintype σ] in
/-- `[p] = (∑_α c_α² / multinomial(α))^{1/2}` for `p = ∑_α c_α x^α`. For a form of degree `k` this
is the Bombieri norm `(∑_α (α!/k!) c_α²)^{1/2}`. -/
noncomputable def bombieriNorm (p : MvPolynomial σ ℝ) : ℝ :=
  √(∑ α ∈ p.support, p.coeff α ^ 2 / α.multinomial)

omit [Fintype σ] in
theorem bombieriNorm_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ bombieriNorm p :=
  Real.sqrt_nonneg _

omit [Fintype σ] in
@[simp] theorem bombieriNorm_neg (p : MvPolynomial σ ℝ) : bombieriNorm (-p) = bombieriNorm p := by
  simp [bombieriNorm]

omit [Fintype σ] in
/-- `[p] ≤ ‖p‖₂`, since `multinomial(α) ≥ 1`. -/
theorem bombieriNorm_le_coeffNorm (p : MvPolynomial σ ℝ) : bombieriNorm p ≤ coeffNorm p := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun α _ ↦ div_le_self (sq_nonneg _) ?_)
  rw [Nat.one_le_cast, Nat.one_le_iff_ne_zero, Finsupp.multinomial_eq]
  exact (Nat.multinomial_pos _ _).ne'

omit [Fintype σ] in
/-- `[p] ≤ ‖p‖₁`. -/
theorem bombieriNorm_le_coeffNorm1 (p : MvPolynomial σ ℝ) : bombieriNorm p ≤ coeffNorm1 p :=
  (bombieriNorm_le_coeffNorm p).trans (coeffNorm_le_coeffNorm1 p)

namespace Bombieri

omit [Fintype σ] in
private theorem multinomial_pos (α : σ →₀ ℕ) : (0 : ℝ) < α.multinomial := by
  rw [Finsupp.multinomial_eq]
  exact_mod_cast Nat.multinomial_pos _ _

/-- The multidegree `∑ⱼ e_{tⱼ}` of a tuple `t` of variables, with `x^{deg t} = ∏ⱼ x_{tⱼ}`. -/
private noncomputable def tdeg {m : ℕ} (t : Fin m → σ) : σ →₀ ℕ := ∑ j, Finsupp.single (t j) 1

omit [Fintype σ] in
private theorem prod_X_eq (m : ℕ) (t : Fin m → σ) :
    (∏ j, X (t j) : MvPolynomial σ ℝ) = monomial (tdeg t) 1 :=
  prod_X_eq_monomial _ _

/-- `(∑ᵢ xᵢ)^m = ∑_t ∏ⱼ x_{tⱼ}` over the tuples `t ∈ σ^m`. -/
private theorem sum_X_pow (m : ℕ) :
    (∑ i, X i : MvPolynomial σ ℝ) ^ m = ∑ t : Fin m → σ, monomial (tdeg t) 1 := by
  rw [sum_pow', Fintype.piFinset_univ]
  exact sum_congr rfl fun t _ ↦ prod_X_eq _ _

/-- Each `α` with `|α| = a + b` is `deg I + deg J` for exactly `multinomial(α)` pairs of tuples
`I ∈ σ^a`, `J ∈ σ^b`, from the coefficients of `(∑ᵢ xᵢ)^{a + b}`. -/
private theorem sum_sum_ite [DecidableEq σ] {a b : ℕ} {α : σ →₀ ℕ} (hα : α.degree = a + b) :
    ∑ I : Fin a → σ, ∑ J : Fin b → σ, (if tdeg I + tdeg J = α then (1 : ℝ) else 0) =
      α.multinomial := by
  have h := coeff_sum_X_pow_of_fintype (R := ℝ) α (a + b)
  rw [pow_add, sum_X_pow, sum_X_pow, sum_mul_sum] at h
  simp only [monomial_mul_monomial, mul_one, coeff_sum, MvPolynomial.coeff_monomial] at h
  simp_rw [eq_comm (a := tdeg _ + tdeg _)]
  rw [h, ite_eq_left (by rw [← hα, Finsupp.degree_apply]; rfl)]

/-- Summing `h (deg I + deg J)` over pairs of tuples counts each `α` of degree `a + b` with
multiplicity `multinomial(α)`. -/
private theorem sum_sum_eq {M : Type*} [AddCommMonoid M] [Module ℝ M] {p : MvPolynomial σ ℝ}
    {a b : ℕ} (hp : p.IsHomogeneous (a + b)) (h : (σ →₀ ℕ) → M)
    (hh : ∀ α ∉ p.support, h α = 0) :
    ∑ I : Fin a → σ, ∑ J : Fin b → σ, h (tdeg I + tdeg J) =
      ∑ α ∈ p.support, (α.multinomial : ℝ) • h α := by
  classical
  have e : ∀ β, h β = ∑ α ∈ p.support, (if β = α then (1 : ℝ) else 0) • h α := fun β ↦ by
    simp only [ite_smul, one_smul, zero_smul, sum_ite_eq]
    split_ifs with hβ
    · rfl
    · exact hh β hβ
  calc ∑ I : Fin a → σ, ∑ J : Fin b → σ, h (tdeg I + tdeg J)
      = ∑ I : Fin a → σ, ∑ J : Fin b → σ, ∑ α ∈ p.support,
          (if tdeg I + tdeg J = α then (1 : ℝ) else 0) • h α :=
        sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ e _
    _ = ∑ α ∈ p.support, (∑ I : Fin a → σ, ∑ J : Fin b → σ,
          (if tdeg I + tdeg J = α then (1 : ℝ) else 0)) • h α := by
        simp only [sum_smul]
        exact (sum_congr rfl fun I _ ↦ sum_comm).trans sum_comm
    _ = _ := by
        refine sum_congr rfl fun α hα ↦ ?_
        rw [sum_sum_ite (by by_contra hd; exact mem_support_iff.1 hα (hp.coeff_eq_zero hd))]

/-- The coefficient matrix `K_{IJ} = c_α / multinomial(α)` of a form `p`, `α = deg I + deg J`. -/
private noncomputable def kmat (p : MvPolynomial σ ℝ) (a b : ℕ) :
    Matrix (Fin a → σ) (Fin b → σ) ℝ :=
  Matrix.of fun I J ↦ p.coeff (tdeg I + tdeg J) / (tdeg I + tdeg J).multinomial

/-- `p = ∑_{I,J} K_{IJ} x^I x^J`. -/
private theorem sum_kmat_mul {p : MvPolynomial σ ℝ} {a b : ℕ} (hp : p.IsHomogeneous (a + b)) :
    ∑ I : Fin a → σ, ∑ J : Fin b → σ,
      C (kmat p a b I J) * (∏ j, X (I j)) * ∏ j, X (J j) = p := by
  have h := sum_sum_eq hp (fun α ↦ monomial α (p.coeff α / α.multinomial)) fun α hα ↦ by
    simp only [notMem_support_iff.1 hα, zero_div, monomial_zero]
  simp only [prod_X_eq, C_mul_monomial, monomial_mul_monomial, mul_one, kmat, Matrix.of_apply]
  rw [h]
  conv_rhs => rw [as_sum p]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [smul_monomial, smul_eq_mul, mul_div_cancel₀ _ (multinomial_pos α).ne']

/-- `∑_{I,J} K_{IJ}² = [p]²`. -/
private theorem sum_kmat_sq {p : MvPolynomial σ ℝ} {a b : ℕ} (hp : p.IsHomogeneous (a + b)) :
    ∑ I : Fin a → σ, ∑ J : Fin b → σ, kmat p a b I J ^ 2 = bombieriNorm p ^ 2 := by
  have h := sum_sum_eq hp (fun α ↦ (p.coeff α / α.multinomial) ^ 2) fun α hα ↦ by
    simp only [notMem_support_iff.1 hα, zero_div, zero_pow two_ne_zero]
  simp only [kmat, Matrix.of_apply]
  rw [h, bombieriNorm, Real.sq_sqrt (sum_nonneg fun α _ ↦ div_nonneg (sq_nonneg _)
    (multinomial_pos α).le)]
  refine sum_congr rfl fun α _ ↦ ?_
  have := (multinomial_pos α).ne'
  rw [smul_eq_mul]
  field_simp

/-- `∑_{I,J} |K_{IJ}| = ‖p‖₁`. -/
private theorem sum_abs_kmat {p : MvPolynomial σ ℝ} {a b : ℕ} (hp : p.IsHomogeneous (a + b)) :
    ∑ I : Fin a → σ, ∑ J : Fin b → σ, |kmat p a b I J| = coeffNorm1 p := by
  have h := sum_sum_eq hp (fun α ↦ |p.coeff α / α.multinomial|) fun α hα ↦ by
    simp only [notMem_support_iff.1 hα, zero_div, abs_zero]
  simp only [kmat, Matrix.of_apply]
  rw [h, coeffNorm1]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [smul_eq_mul, abs_div, abs_of_pos (multinomial_pos α),
    mul_div_cancel₀ _ (multinomial_pos α).ne']

open Matrix in
/-- `c I - [[0, K], [Kᵀ, 0]]` is positive semidefinite when `‖K‖_F ≤ c`. -/
private theorem posSemidef_smul_one_sub_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (K : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ c ^ 2) :
    (c • 1 - fromBlocks 0 K Kᵀ 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · refine IsHermitian.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, eq_comm]
  · set U := ∑ i, x (Sum.inl i) ^ 2
    set W := ∑ j, x (Sum.inr j) ^ 2
    set S := ∑ i, ∑ j, x (Sum.inl i) * K i j * x (Sum.inr j)
    have e : star x ⬝ᵥ ((c • 1 - fromBlocks 0 K Kᵀ 0) *ᵥ x) = c * (U + W) - 2 * S := by
      have hS : S = ∑ i, x (Sum.inl i) * ∑ j, K i j * x (Sum.inr j) := by
        simp only [S, mul_sum, mul_assoc]
      have hS' : S = ∑ j, x (Sum.inr j) * ∑ i, K i j * x (Sum.inl i) := by
        simp only [S, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
      simp only [dotProduct, Pi.star_apply, star_trivial, mulVec, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Fintype.sum_sum_type, Sum.inl.injEq, fromBlocks_apply₁₁, Matrix.zero_apply, sub_zero,
        ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, reduceCtorEq, fromBlocks_apply₁₂,
        zero_sub, neg_mul, sum_neg_distrib, fromBlocks_apply₂₁, transpose_apply, Sum.inr.injEq,
        fromBlocks_apply₂₂]
      calc _ = ∑ i, (c * x (Sum.inl i) ^ 2 - x (Sum.inl i) * ∑ j, K i j * x (Sum.inr j)) +
            ∑ j, (c * x (Sum.inr j) ^ 2 - x (Sum.inr j) * ∑ i, K i j * x (Sum.inl i)) := by
            congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
        _ = c * U - S + (c * W - S) := by
            rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← hS, ← hS']
        _ = _ := by ring
    have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × κ)) (fun q ↦ K q.1 q.2)
      (fun q ↦ x (Sum.inl q.1) * x (Sum.inr q.2))
    simp only [Fintype.sum_prod_type, mul_pow, ← mul_sum, ← sum_mul] at cs
    have hU : 0 ≤ U := sum_nonneg fun i _ ↦ sq_nonneg _
    have hW : 0 ≤ W := sum_nonneg fun j _ ↦ sq_nonneg _
    have hcs : S ^ 2 ≤ c ^ 2 * (U * W) := by
      have : S = ∑ i, ∑ j, K i j * (x (Sum.inl i) * x (Sum.inr j)) :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
      rw [this]
      exact cs.trans (mul_le_mul_of_nonneg_right hK (mul_nonneg hU hW))
    have h4 := mul_nonneg (sq_nonneg c) (sq_nonneg (U - W))
    have h2 : 2 * S ≤ c * (U + W) := le_of_sq_le_sq (by nlinarith) (by positivity)
    rw [e]
    linarith

/-- `∑_t (∏ⱼ x_{tⱼ})² = ‖x‖^{2m}` over the tuples `t ∈ σ^m`. -/
private theorem sum_prod_X_sq (m : ℕ) :
    ∑ t : Fin m → σ, (∏ j, X (t j) : MvPolynomial σ ℝ) ^ 2 = (∑ i, X i ^ 2) ^ m := by
  rw [sum_pow', Fintype.piFinset_univ]
  exact sum_congr rfl fun t _ ↦ (prod_pow _ _ _).symm

omit [Fintype σ] in
/-- `‖p‖₁` is the sum of `‖p_k‖₁` over the homogeneous components `p_k`. -/
private theorem sum_coeffNorm1_homogeneousComponent {p : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    ∑ k ∈ range (D + 1), coeffNorm1 (homogeneousComponent k p) = coeffNorm1 p := by
  have hsub : ∀ k, (homogeneousComponent k p).support ⊆ p.support := fun k α hα ↦ by
    rw [mem_support_iff] at hα ⊢
    rw [coeff_homogeneousComponent] at hα
    split_ifs at hα
    · exact hα
    · exact absurd rfl hα
  simp only [coeffNorm1_eq_of_support_subset (hsub _), coeff_homogeneousComponent,
    apply_ite abs, abs_zero]
  rw [sum_comm, coeffNorm1]
  refine sum_congr rfl fun α hα ↦ ?_
  have hd : α.degree ∈ range (D + 1) :=
    mem_range.2 (Nat.lt_succ_of_le ((le_totalDegree hα).trans hp))
  rw [sum_ite_eq, ite_eq_left hd]

end Bombieri

namespace Derives

/-- **The Bombieri bound for forms**: `⊢ 2 p ≤ [p] (‖x‖^{2a} + ‖x‖^{2b})` for a form `p` of degree
`a + b`, with `[p]` the Bombieri norm (`SoS.bombieriNorm`), from no hypotheses, in degree
`2 max(a, b)` and size `[p] (n^a + n^b) + 2 ‖p‖₁`, `n = |σ|`.

Extends [HL18, Fact A.3] (for forms, the first bound with `‖p‖₂` in place of `[p]/2`): the factor
`[p]/2 ≤ ‖p‖₂/2`, and the bound `-B ≤ p ≤ B` for every polynomial on the ball. -/
theorem two_mul_le_bombieriNorm_mul {p : MvPolynomial σ ℝ} {a b : ℕ}
    (hp : p.IsHomogeneous (a + b)) :
    Derives (∅ : System σ) (2 * max a b) 0
      (bombieriNorm p * ((Fintype.card σ : ℝ) ^ a + (Fintype.card σ : ℝ) ^ b) + 2 * coeffNorm1 p)
      (C (bombieriNorm p) * ((∑ i, X i ^ 2) ^ a + (∑ i, X i ^ 2) ^ b) - C 2 * p) := by
  classical
  set K := Bombieri.kmat p a b
  have hA := Bombieri.posSemidef_smul_one_sub_fromBlocks K (bombieriNorm_nonneg p)
    (Bombieri.sum_kmat_sq hp).le
  set φ : (Fin a → σ) ⊕ (Fin b → σ) → MvPolynomial σ ℝ :=
    Sum.elim (fun I ↦ ∏ j, X (I j)) (fun J ↦ ∏ j, X (J j))
  have hφd : ∀ i, (φ i).totalDegree ≤ max a b := by
    rintro (I | J)
    · exact (totalDegree_prod_X_le _ _).trans (by rw [card_univ, Fintype.card_fin]; omega)
    · exact (totalDegree_prod_X_le _ _).trans (by rw [card_univ, Fintype.card_fin]; omega)
  have hφn : ∀ i, coeffNorm1 (φ i) ≤ 1 := by
    rintro (I | J) <;> exact (coeffNorm1_prod_X _ _).le
  have h := (quad_form_le hA).subst φ hφd le_rfl hφn
  rw [System.map_empty, one_pow, one_mul] at h
  refine (h.mono_size (le_of_eq ?_)).congr ?_
  · simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_add, Nat.cast_pow,
      abs_of_nonneg (bombieriNorm_nonneg p), Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.transpose_apply, abs_zero, sum_const_zero, zero_add, add_zero]
    rw [sum_comm (s := (univ : Finset (Fin b → σ))), Bombieri.sum_abs_kmat hp]
    ring
  · simp only [map_sub, map_mul, map_sum, map_pow, aeval_C, aeval_X, algebraMap_eq]
    simp only [Fintype.sum_sum_type, φ, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.transpose_apply, C_0, zero_mul, sum_const_zero, zero_add,
      add_zero, Bombieri.sum_prod_X_sq]
    have e1 : ∑ I : Fin a → σ, ∑ J : Fin b → σ,
        C (K I J) * (∏ j, X (I j)) * ∏ j, X (J j) = p := Bombieri.sum_kmat_mul hp
    have e2 : ∑ J : Fin b → σ, ∑ I : Fin a → σ,
        C (K I J) * (∏ j, X (J j)) * ∏ j, X (I j) = p := by
      rw [sum_comm, ← e1]
      exact sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ by ring
    rw [e1, e2, show (C 2 : MvPolynomial σ ℝ) = 2 from map_ofNat C 2]
    ring

/-- **The Bombieri bound for forms of even degree**: `⊢ p ≤ [p] ‖x‖^{2D}` for a form `p` of degree
`2D`, with `[p]` the Bombieri norm (`SoS.bombieriNorm`), from no hypotheses, in degree `2D` and size
`[p] n^D + ‖p‖₁`, `n = |σ|`.

Extends [HL18, Fact A.3] (for forms, the first bound with `‖p‖₂` in place of `[p]/2`): the factor
`[p]/2 ≤ ‖p‖₂/2`, and the bound `-B ≤ p ≤ B` for every polynomial on the ball. -/
theorem le_bombieriNorm_mul_pow {p : MvPolynomial σ ℝ} {D : ℕ} (hp : p.IsHomogeneous (2 * D)) :
    Derives (∅ : System σ) (2 * D) 0 (bombieriNorm p * (Fintype.card σ : ℝ) ^ D + coeffNorm1 p)
      (C (bombieriNorm p) * (∑ i, X i ^ 2) ^ D - p) := by
  have h := (two_mul_le_bombieriNorm_mul (a := D) (b := D) (by rwa [← two_mul])).C_mul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [max_self, show (C 2 : MvPolynomial σ ℝ) = 2 from map_ofNat C 2] at h
  refine (h.mono_size (le_of_eq (by ring))).congr ?_
  linear_combination (C (bombieriNorm p) * (∑ i, X i ^ 2) ^ D - p) * C_half_mul_two (σ := σ)

/-- `[q] - q ≥ 0` on the ball for a form `q` of degree `k ≤ 2D`. -/
private theorem bombieriNorm_sub_of_isHomogeneous {q : MvPolynomial σ ℝ} {k D : ℕ}
    (hq : q.IsHomogeneous k) (hk : k ≤ 2 * D) :
    Derives (ballSystem σ) (2 * D) 1
      (2 * bombieriNorm q * ((Fintype.card σ : ℝ) + 1) ^ D + coeffNorm1 q)
      (C (bombieriNorm q) - q) := by
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hc := bombieriNorm_nonneg q
  have hab : k / 2 + (k - k / 2) = k := by omega
  have h₀ := (((two_mul_le_bombieriNorm_mul (a := k / 2) (b := k - k / 2) (hab ▸ hq)).of_subset
    (System.empty_subset (A := ballSystem σ))).mono_width zero_le_one).mono_degree
      (k' := 2 * D) (by omega)
  have h₁ := ((ball_pow (σ := σ) (k / 2)).C_mul hc).mono_degree (k' := 2 * D) (by omega)
  have h₂ := ((ball_pow (σ := σ) (k - k / 2)).C_mul hc).mono_degree (k' := 2 * D) (by omega)
  have h := ((h₀.add h₁).add h₂).C_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [show (C 2 : MvPolynomial σ ℝ) = 2 from map_ofNat C 2] at h
  refine (h.mono_size ?_).congr ?_
  · have e₁ : (Fintype.card σ : ℝ) ^ (k / 2) ≤ ((Fintype.card σ : ℝ) + 1) ^ D :=
      (pow_le_pow_left₀ hn (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have e₂ : (Fintype.card σ : ℝ) ^ (k - k / 2) ≤ ((Fintype.card σ : ℝ) + 1) ^ D :=
      (pow_le_pow_left₀ hn (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have e₃ : ((Fintype.card σ : ℝ) + 1) ^ (k / 2) ≤ ((Fintype.card σ : ℝ) + 1) ^ D :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have e₄ : ((Fintype.card σ : ℝ) + 1) ^ (k - k / 2) ≤ ((Fintype.card σ : ℝ) + 1) ^ D :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e₁ e₂) (add_le_add e₃ e₄)) hc
    linarith
  · linear_combination (C (bombieriNorm q) - q) * C_half_mul_two (σ := σ)

/-- **The Bombieri bound on the ball**: `{1 - ‖x‖² ≥ 0} ⊢ p ≤ ∑_k [p_k]` for `p` of degree at most
`2D`, with `p_k` its homogeneous components and `[·]` the Bombieri norm (`SoS.bombieriNorm`), in
degree `2D`, with at most one hypothesis in each term of the proof, and size
`2 (∑_k [p_k]) (n + 1)^D + ‖p‖₁`,
`n = |σ|`.

Extends [HL18, Fact A.3] (for forms, the first bound with `‖p‖₂` in place of `[p]/2`): the factor
`[p]/2 ≤ ‖p‖₂/2`, and the bound `-B ≤ p ≤ B` for every polynomial on the ball. -/
theorem le_sum_bombieriNorm (p : MvPolynomial σ ℝ) {D : ℕ} (hp : p.totalDegree ≤ 2 * D) :
    Derives (ballSystem σ) (2 * D) 1
      (2 * (∑ k ∈ range (2 * D + 1), bombieriNorm (homogeneousComponent k p)) *
        ((Fintype.card σ : ℝ) + 1) ^ D + coeffNorm1 p)
      (C (∑ k ∈ range (2 * D + 1), bombieriNorm (homogeneousComponent k p)) - p) := by
  have h := Derives.sum (range (2 * D + 1)) fun k hk ↦
    bombieriNorm_sub_of_isHomogeneous (D := D) (homogeneousComponent_isHomogeneous k p)
      (Nat.lt_succ_iff.1 (mem_range.1 hk))
  refine (h.mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_add_distrib, Bombieri.sum_coeffNorm1_homogeneousComponent hp, ← sum_mul, ← mul_sum]
  · rw [sum_sub_distrib, ← map_sum, sum_homogeneousComponent_of_totalDegree_le hp]

/-- **The Bombieri lower bound on the ball**: `{1 - ‖x‖² ≥ 0} ⊢ p ≥ -∑_k [p_k]` for `p` of degree
at most `2D`, with `p_k` its homogeneous components and `[·]` the Bombieri norm
(`SoS.bombieriNorm`), in degree `2D`, with at most one hypothesis in each term of the proof, and
size `2 (∑_k [p_k]) (n + 1)^D + ‖p‖₁`, `n = |σ|`.

Extends [HL18, Fact A.3] (for forms, the first bound with `‖p‖₂` in place of `[p]/2`): the factor
`[p]/2 ≤ ‖p‖₂/2`, and the bound `-B ≤ p ≤ B` for every polynomial on the ball. -/
theorem neg_sum_bombieriNorm_le (p : MvPolynomial σ ℝ) {D : ℕ} (hp : p.totalDegree ≤ 2 * D) :
    Derives (ballSystem σ) (2 * D) 1
      (2 * (∑ k ∈ range (2 * D + 1), bombieriNorm (homogeneousComponent k p)) *
        ((Fintype.card σ : ℝ) + 1) ^ D + coeffNorm1 p)
      (C (∑ k ∈ range (2 * D + 1), bombieriNorm (homogeneousComponent k p)) + p) := by
  have h := le_sum_bombieriNorm (-p) (D := D) (by rwa [totalDegree_neg])
  simp only [map_neg, bombieriNorm_neg, coeffNorm1_neg, sub_neg_eq_add] at h
  exact h

end Derives

/-! ### Comparison with the ℓ₁ norm -/

omit [Fintype σ] in
/-- `∑_k [p_k] ≤ ‖p‖₁` over the homogeneous components `p_k` of a polynomial `p` of degree at most
`D`. -/
theorem sum_bombieriNorm_homogeneousComponent_le_coeffNorm1 {p : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    ∑ k ∈ range (D + 1), bombieriNorm (homogeneousComponent k p) ≤ coeffNorm1 p := by
  rw [← Bombieri.sum_coeffNorm1_homogeneousComponent hp]
  exact sum_le_sum fun k _ ↦ bombieriNorm_le_coeffNorm1 _

end SoS
