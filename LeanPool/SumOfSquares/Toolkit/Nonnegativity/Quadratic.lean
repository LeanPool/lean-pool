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

public import LeanPool.SumOfSquares.Toolkit.Basic
public import LeanPool.SumOfSquares.Gram

/-!
# Positive semidefinite quadratic forms

The quadratic form `xᵀ M x = ∑ᵢ ∑ⱼ Mᵢⱼ xᵢ xⱼ` of a positive semidefinite matrix `M` is a sum of
squares, `∑ₖ λₖ (uₖᵀ x)²` for the eigenvalues `λₖ ≥ 0` and orthonormal eigenvectors `uₖ` of `M`
(`SoS.isSumSq_quad_form`, in `SumOfSquares.Gram` with the Gram factorizations of nonnegative
kernels). So `xᵀ M x ≥ 0` from no hypotheses, in degree `2` and size `∑ᵢ ∑ⱼ |Mᵢⱼ|`
(`SoS.Derives.quad_form`).

In particular, for a matrix `A` with `c I - A` positive semidefinite (`c` at least every eigenvalue
of a symmetric `A`): `xᵀ A x ≤ c ‖x‖²`, in degree `2` and size `|c| n + ∑ᵢ ∑ⱼ |Aᵢⱼ|`
(`SoS.Derives.quad_form_le`).

**The bilinear form bound.** For a matrix `K ∈ ℝ^{ι × κ}` with `Λ I - Kᵀ K` positive
semidefinite: `(xᵀ K y)² ≤ Λ ‖x‖² ‖y‖²`, in degree `4` and size `|Λ| n m + (∑ᵢ ∑ⱼ |Kᵢⱼ|)²`,
`m = |κ|` (`SoS.Derives.bilin_form_sq_le`). The difference is
`‖x‖² (Λ ‖y‖² - ‖K y‖²) + (‖x‖² ‖K y‖² - ⟨x, K y⟩²)`: a positive semidefinite form in `y` times
`‖x‖²`, plus Lagrange's identity.

**Nonnegative quadratic polynomials.** A polynomial `g` of degree at most `2` with `g(x) ≥ 0` for
every `x` is a sum of squares (`SoS.isSumSq_of_totalDegree_le_two`): `g ≥ 0` from no hypotheses, in
degree `deg g` and size `‖g‖₁` (`SoS.Derives.quadratic`). Write `g = c + 2 ⟨b, x⟩ + xᵀ M x`
(`SoS.quadPoly`, `SoS.exists_quadPoly`; `SoS.isSumSq_quadPoly` in this form). The homogenization
`c t² + 2 t ⟨b, x⟩ + xᵀ M x` (`SoS.quadHomMatrix`) is a positive semidefinite quadratic form in
`(t, x)`: for `t ≠ 0` it is `t² g(x / t)`, and for `t = 0` it is the leading coefficient of
`s ↦ g(s x) ≥ 0` (`SoS.nonneg_of_forall_one_le_quadratic_nonneg`). Substituting `t = 1` gives `g`.

## References

* [D. Hilbert, *Ueber die Darstellung definiter Formen als Summe von Formenquadraten*][Hil88]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι]

/-- A quadratic form has degree at most `2`. -/
private theorem totalDegree_quad_form_le (M : ι → ι → ℝ) :
    (∑ i, ∑ j, C (M i j) * X i * X j : MvPolynomial ι ℝ).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦
    totalDegree_mul_le_of_le ((totalDegree_C_mul_le _ _).trans (totalDegree_X i).le)
      (totalDegree_X j).le

/-- A quadratic form has `‖·‖₁ ≤ ∑ᵢ ∑ⱼ |Mᵢⱼ|`. -/
private theorem coeffNorm1_quad_form_le (M : ι → ι → ℝ) :
    coeffNorm1 (∑ i, ∑ j, C (M i j) * X i * X j : MvPolynomial ι ℝ) ≤ ∑ i, ∑ j, |M i j| :=
  (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦ (coeffNorm1_sum_le _ _).trans
    (sum_le_sum fun j _ ↦ (coeffNorm1_mul_le _ _).trans (by simp)))

/-! ### Nonnegative quadratic polynomials -/

/-- The quadratic polynomial `c + 2 ⟨b, x⟩ + xᵀ M x`. -/
noncomputable def quadPoly (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) : MvPolynomial ι ℝ :=
  C c + 2 * ∑ i, C (b i) * X i + ∑ i, ∑ j, C (M i j) * X i * X j

theorem eval_quadPoly (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    eval x (quadPoly c b M) = c + 2 * ∑ i, b i * x i + ∑ i, ∑ j, M i j * x i * x j := by
  simp [quadPoly, mul_assoc]

/-- The symmetric matrix on `Option ι` of the homogenization `c t² + 2 t ⟨b, x⟩ + xᵀ M x` of
`quadPoly c b M`, with `t` at `none`. -/
noncomputable def quadHomMatrix (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) :
    Matrix (Option ι) (Option ι) ℝ
  | none, none => c
  | none, some j => b j
  | some i, none => b i
  | some i, some j => (M i j + M j i) / 2

/-- `∑ᵢ ∑ⱼ (Mᵢⱼ + Mⱼᵢ)/2 xᵢ xⱼ = ∑ᵢ ∑ⱼ Mᵢⱼ xᵢ xⱼ`. -/
private theorem sum_sym {R : Type*} [CommRing R] [Algebra ℝ R] (M : Matrix ι ι ℝ) (x : ι → R) :
    ∑ i, ∑ j, algebraMap ℝ R ((M i j + M j i) / 2) * x i * x j =
      ∑ i, ∑ j, algebraMap ℝ R (M i j) * x i * x j := by
  have e : ∀ i j, algebraMap ℝ R ((M i j + M j i) / 2) * x i * x j =
      algebraMap ℝ R (1 / 2) * (algebraMap ℝ R (M i j) * x i * x j) +
        algebraMap ℝ R (1 / 2) * (algebraMap ℝ R (M j i) * x j * x i) := fun i j ↦ by
    rw [show (M i j + M j i) / 2 = 1 / 2 * M i j + 1 / 2 * M j i by ring, map_add, map_mul,
      map_mul]
    ring
  simp only [e, sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun i j ↦ algebraMap ℝ R (M j i) * x j * x i), ← add_mul, ← map_add]
  norm_num

/-- The quadratic form of `quadHomMatrix c b M` at `y = (t, x)` is `c t² + 2 t ⟨b, x⟩ + xᵀ M x`. -/
theorem dotProduct_quadHomMatrix_mulVec (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ)
    (y : Option ι → ℝ) :
    dotProduct y ((quadHomMatrix c b M).mulVec y) = c * y none ^ 2 +
      2 * y none * ∑ i, b i * y (some i) + ∑ i, ∑ j, M i j * y (some i) * y (some j) := by
  have hsym := sum_sym (R := ℝ) M (fun i ↦ y (some i))
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hsym
  have e : ∑ i, y (some i) * (b i * y none + ∑ j, (M i j + M j i) / 2 * y (some j)) =
      y none * ∑ i, b i * y (some i) +
        ∑ i, ∑ j, (M i j + M j i) / 2 * y (some i) * y (some j) := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ ↦ by ring
    · exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, quadHomMatrix]
  rw [e, hsym]
  ring

/-- A quadratic `μ s² + β s + c` that is nonnegative for every `s ≥ 1` has `μ ≥ 0`. -/
theorem nonneg_of_forall_one_le_quadratic_nonneg {μ β c : ℝ}
    (h : ∀ s : ℝ, 1 ≤ s → 0 ≤ μ * s ^ 2 + β * s + c) : 0 ≤ μ := by
  by_contra hμ
  rw [not_le] at hμ
  set s := (|β| + |c|) / -μ + 1
  have hs : 1 ≤ s := le_add_of_nonneg_left (div_nonneg (by positivity) (by linarith))
  have hsμ : |β| + |c| < -μ * s := by
    have : -μ * ((|β| + |c|) / -μ) = |β| + |c| := mul_div_cancel₀ _ (by linarith)
    simp only [s]
    rw [mul_add, this]
    linarith
  have h1 : c ≤ |c| * s := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hs)
  have h2 : β * s ≤ |β| * s := mul_le_mul_of_nonneg_right (le_abs_self β) (by linarith)
  have := h s hs
  nlinarith

/-- **A nonnegative quadratic polynomial is a sum of squares**: if `c + 2 ⟨b, x⟩ + xᵀ M x ≥ 0` for
every `x`, it is a sum of squares. -/
theorem isSumSq_quadPoly {c : ℝ} {b : ι → ℝ} {M : Matrix ι ι ℝ}
    (h : ∀ x : ι → ℝ, 0 ≤ eval x (quadPoly c b M)) : IsSumSq (quadPoly c b M) := by
  simp only [eval_quadPoly] at h
  set N := quadHomMatrix c b M
  set β : (Option ι → ℝ) → ℝ := fun y ↦ ∑ i, b i * y (some i)
  set μ : (Option ι → ℝ) → ℝ := fun y ↦ ∑ i, ∑ j, M i j * y (some i) * y (some j)
  have hN : N.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
    · refine Matrix.IsHermitian.ext fun a a' ↦ ?_
      cases a <;> cases a' <;> simp [N, quadHomMatrix, add_comm]
    rw [star_trivial, dotProduct_quadHomMatrix_mulVec]
    by_cases ht : y none = 0
    · -- At `t = 0`, from `g(s x) ≥ 0` for every `s`.
      suffices hμ : 0 ≤ μ y by
        rw [ht]
        linarith
      refine nonneg_of_forall_one_le_quadratic_nonneg (β := 2 * β y) (c := c) fun s _ ↦ ?_
      have hs := h fun i ↦ s * y (some i)
      have e₁ : ∑ i, b i * (s * y (some i)) = β y * s := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring
      have e₂ : ∑ i, ∑ j, M i j * (s * y (some i)) * (s * y (some j)) = μ y * s ^ 2 := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_mul]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [e₁, e₂] at hs
      linarith
    · -- At `t ≠ 0`, `t² g(x / t)`.
      set t := y none
      have hs := h fun i ↦ y (some i) / t
      have e₁ : ∑ i, b i * (y (some i) / t) = β y / t := by
        rw [sum_div]
        exact sum_congr rfl fun i _ ↦ by ring
      have e₂ : ∑ i, ∑ j, M i j * (y (some i) / t) * (y (some j) / t) = μ y / t ^ 2 := by
        rw [sum_div]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_div]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [e₁, e₂] at hs
      have key : c * t ^ 2 + 2 * t * β y + μ y = t ^ 2 * (c + 2 * (β y / t) + μ y / t ^ 2) := by
        field_simp
      rw [key]
      exact mul_nonneg (sq_nonneg t) hs
  -- Substituting `t = 1`.
  have hpoly : (aeval (fun a : Option ι ↦ a.elim (1 : MvPolynomial ι ℝ) X)
      (∑ a, ∑ a', C (N a a') * X a * X a') : MvPolynomial ι ℝ) = quadPoly c b M := by
    have hsym := sum_sym (R := MvPolynomial ι ℝ) M X
    simp only [algebraMap_eq] at hsym
    simp only [quadPoly, map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq,
      Fintype.sum_option, Option.elim_none, Option.elim_some, mul_one, N, quadHomMatrix]
    rw [sum_add_distrib]
    linear_combination hsym
  rw [← hpoly]
  exact (isSumSq_quad_form hN).map (aeval _)

/-! ### Polynomials of degree at most `2` -/

private theorem quadPoly_add (c c' : ℝ) (b b' : ι → ℝ) (M M' : Matrix ι ι ℝ) :
    quadPoly c b M + quadPoly c' b' M' = quadPoly (c + c') (b + b') (M + M') := by
  simp only [quadPoly, map_add, Pi.add_apply, Matrix.add_apply, add_mul, sum_add_distrib]
  ring

/-- A monomial of degree at most `2` is `c + 2 ⟨b, x⟩ + xᵀ M x`. -/
private theorem exists_quadPoly_monomial (α : ι →₀ ℕ) (hα : (α.sum fun _ e ↦ e) ≤ 2) (a : ℝ) :
    ∃ c b M, monomial α a = quadPoly c b M := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset α) ≤ 2 := by
    rw [Finsupp.card_toMultiset]
    exact hα
  obtain h | h | h : Multiset.card (Finsupp.toMultiset α) = 0 ∨
      Multiset.card (Finsupp.toMultiset α) = 1 ∨ Multiset.card (Finsupp.toMultiset α) = 2 := by
    omega
  · have hα0 : α = 0 :=
      (Multiset.toFinsupp_eq_iff.2 (Multiset.card_eq_zero.1 h).symm).symm.trans
        Multiset.toFinsupp_zero
    refine ⟨a, 0, 0, ?_⟩
    rw [hα0, ← C_apply]
    simp [quadPoly]
  · obtain ⟨k, hk⟩ := Multiset.card_eq_one.1 h
    have hαk : α = Finsupp.single k 1 :=
      (Multiset.toFinsupp_eq_iff.2 hk.symm).symm.trans (Multiset.toFinsupp_singleton k)
    refine ⟨0, (Pi.single k (a / 2) : ι → ℝ), 0, ?_⟩
    have hsum : ∑ i, C ((Pi.single k (a / 2) : ι → ℝ) i) * X i =
        (C (a / 2) * X k : MvPolynomial ι ℝ) := by
      rw [sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (mem_univ k) h), Pi.single_eq_same]
    simp only [quadPoly, hsum, Matrix.zero_apply, map_zero, zero_mul, sum_const_zero, zero_add,
      add_zero, hαk, ← C_mul_X_eq_monomial, ← mul_assoc]
    rw [show (2 : MvPolynomial ι ℝ) * C (a / 2) = C a by rw [← map_ofNat C 2, ← C_mul]; ring_nf]
  · obtain ⟨k, l, hkl⟩ := Multiset.card_eq_two.1 h
    have e : ({k, l} : Multiset ι) = {k} + {l} := by
      rw [Multiset.singleton_add]
      rfl
    have hαkl : α = Finsupp.single k 1 + Finsupp.single l 1 := by
      rw [← Multiset.toFinsupp_eq_iff.2 hkl.symm, e, Multiset.toFinsupp_add,
        Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]
    refine ⟨0, 0, fun i j ↦ if i = k ∧ j = l then a else 0, ?_⟩
    have hsum : ∑ i, ∑ j, C (if i = k ∧ j = l then a else 0) * X i * X j =
        (C a * X k * X l : MvPolynomial ι ℝ) := by
      rw [sum_eq_single k (fun i _ hi ↦ sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ absurd (mem_univ k) h)]
      rw [sum_eq_single l (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (mem_univ l) h)]
      simp
    simp only [quadPoly, hsum, map_zero, zero_mul, sum_const_zero, zero_add, mul_zero, hαkl,
      Pi.zero_apply]
    rw [C_mul_X_eq_monomial, X, monomial_mul_monomial, mul_one]

/-- A polynomial of degree at most `2` is `c + 2 ⟨b, x⟩ + xᵀ M x`. -/
theorem exists_quadPoly {g : MvPolynomial ι ℝ} (hg : g.totalDegree ≤ 2) :
    ∃ c b M, g = quadPoly c b M := by
  classical
  suffices h : ∀ s : Finset (ι →₀ ℕ), (∀ α ∈ s, (α.sum fun _ e ↦ e) ≤ 2) →
      ∃ c b M, ∑ α ∈ s, monomial α (g.coeff α) = quadPoly c b M by
    rw [g.as_sum]
    exact h _ fun α hα ↦ (le_totalDegree hα).trans hg
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨0, 0, 0, by simp [quadPoly]⟩
  | insert α s hα ih =>
    intro hs
    obtain ⟨c, b, M, h₁⟩ := exists_quadPoly_monomial α (hs α (mem_insert_self α s)) (g.coeff α)
    obtain ⟨c', b', M', h₂⟩ := ih fun β hβ ↦ hs β (mem_insert_of_mem hβ)
    exact ⟨_, _, _, by rw [sum_insert hα, h₁, h₂, quadPoly_add]⟩

omit [Fintype ι] in
/-- **A nonnegative polynomial of degree at most `2` is a sum of squares.** -/
theorem isSumSq_of_totalDegree_le_two [Finite ι] {g : MvPolynomial ι ℝ}
    (hdeg : g.totalDegree ≤ 2) (hg : ∀ x : ι → ℝ, 0 ≤ eval x g) : IsSumSq g := by
  have := Fintype.ofFinite ι
  obtain ⟨c, b, M, rfl⟩ := exists_quadPoly hdeg
  exact isSumSq_quadPoly hg

namespace Derives

/-- **Positive semidefinite forms**: `xᵀ M x ≥ 0` for a positive semidefinite `M` and
indeterminates `xᵢ = X i`, from no hypotheses, in degree `2` and size `∑ᵢ ∑ⱼ |Mᵢⱼ|`.

Known; classical, by diagonalizing `M` (for definite forms in [Hil88, p. 342]). -/
theorem quad_form {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    Derives (∅ : System ι) 2 0 (∑ i, ∑ j, |M i j|) (∑ i, ∑ j, C (M i j) * X i * X j) :=
  of_isSumSq ∅ (isSumSq_quad_form hM) (totalDegree_quad_form_le _) (coeffNorm1_quad_form_le _)

/-- **Largest eigenvalue bound** `xᵀ A x ≤ c ‖x‖²` for a matrix `A` with `c I - A` positive
semidefinite: from no hypotheses, in degree `2` and size `|c| n + ∑ᵢ ∑ⱼ |Aᵢⱼ|`, `n = |ι|`.

Known; classical, the positive semidefinite form of `c I - A`. -/
theorem quad_form_le [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ} (h : (c • 1 - A).PosSemidef) :
    Derives (∅ : System ι) 2 0 (|c| * Fintype.card ι + ∑ i, ∑ j, |A i j|)
      (C c * ∑ i, X i ^ 2 - ∑ i, ∑ j, C (A i j) * X i * X j) := by
  have e : (∑ i, ∑ j, C ((c • 1 - A) i j) * X i * X j : MvPolynomial ι ℝ) =
      C c * ∑ i, X i ^ 2 - ∑ i, ∑ j, C (A i j) * X i * X j := by
    have hd : ∀ i, ∑ j, (C (if i = j then c else 0) * X i * X j : MvPolynomial ι ℝ) =
        C c * X i ^ 2 := fun i ↦ by
      rw [sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (fun h ↦ absurd (mem_univ i) h)]
      simp [sq, mul_assoc]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, map_sub, sub_mul, sum_sub_distrib, hd, mul_sum]
  have hsos := isSumSq_quad_form h
  rw [e] at hsos
  refine of_isSumSq ∅ hsos ((totalDegree_sub _ _).trans (max_le ?_ (totalDegree_quad_form_le _)))
    (coeffNorm1_sub_le_of_le ?_ (coeffNorm1_quad_form_le _))
  · exact (totalDegree_C_mul_le _ _).trans
      (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X_pow i 2).le)
  · rw [coeffNorm1_C_mul]
    exact mul_le_mul_of_nonneg_left coeffNorm1_sum_X_sq.le (abs_nonneg c)

section Bilinear

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

open scoped Matrix in
/-- `Λ ‖y‖² - ‖K y‖²` is a sum of squares for `Λ I - Kᵀ K` positive semidefinite, with
`yⱼ = X (inr j)` and `(K y)ᵢ = ∑ⱼ Kᵢⱼ yⱼ`. -/
private theorem isSumSq_sub_sum_sq {K : Matrix ι κ ℝ} {Λ : ℝ} (h : (Λ • 1 - Kᵀ * K).PosSemidef) :
    IsSumSq (C Λ * ∑ j, X (Sum.inr j) ^ 2 -
      ∑ i, (∑ j, C (K i j) * X (Sum.inr j)) ^ 2 : MvPolynomial (ι ⊕ κ) ℝ) := by
  have hd : ∀ j, ∑ j', (C (if j = j' then Λ else 0) * X (Sum.inr j) * X (Sum.inr j') :
      MvPolynomial (ι ⊕ κ) ℝ) = C Λ * X (Sum.inr j) ^ 2 := fun j ↦ by
    rw [sum_eq_single j (fun j' _ hj ↦ by simp [Ne.symm hj]) (fun h ↦ absurd (mem_univ j) h)]
    simp [sq, mul_assoc]
  have hv : ∑ j, ∑ j', (C ((Kᵀ * K) j j') * X (Sum.inr j) * X (Sum.inr j') :
      MvPolynomial (ι ⊕ κ) ℝ) = ∑ i, (∑ j, C (K i j) * X (Sum.inr j)) ^ 2 :=
    calc _ = ∑ j, ∑ j', ∑ i, (C (K i j) * X (Sum.inr j) * (C (K i j') * X (Sum.inr j')) :
          MvPolynomial (ι ⊕ κ) ℝ) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, sum_mul]
          exact sum_congr rfl fun j _ ↦ sum_congr rfl fun j' _ ↦ sum_congr rfl fun i _ ↦ by
            rw [map_mul]; ring
      _ = ∑ j, ∑ i, ∑ j', (C (K i j) * X (Sum.inr j) * (C (K i j') * X (Sum.inr j')) :
          MvPolynomial (ι ⊕ κ) ℝ) := sum_congr rfl fun j _ ↦ sum_comm
      _ = _ := by rw [sum_comm]; simp only [sq, sum_mul_sum]
  have e : aeval (fun j ↦ (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) ℝ))
      (∑ j, ∑ j', C ((Λ • 1 - Kᵀ * K : Matrix κ κ ℝ) j j') * X j * X j' : MvPolynomial κ ℝ) =
        C Λ * ∑ j, X (Sum.inr j) ^ 2 - ∑ i, (∑ j, C (K i j) * X (Sum.inr j)) ^ 2 := by
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, map_sub,
      sub_mul, sum_sub_distrib, hd, ← mul_sum, hv]
  rw [← e]
  exact (isSumSq_quad_form h).map _

open scoped Matrix in
/-- **The bilinear form bound** `(xᵀ K y)² ≤ Λ ‖x‖² ‖y‖²` for a matrix `K` with `Λ I - Kᵀ K`
positive semidefinite (`Λ` at least the squared operator norm of `K`) and indeterminates
`xᵢ = X (inl i)`, `yⱼ = X (inr j)`: from no hypotheses, in degree `4` and size
`|Λ| n m + (∑ᵢ ∑ⱼ |Kᵢⱼ|)²`, `n = |ι|`, `m = |κ|`. For `K = I` and `Λ = 1` it is the
Cauchy–Schwarz inequality.

No SoS source found; from the operator norm bound for `KᵀK` and Lagrange's identity. -/
theorem bilin_form_sq_le {K : Matrix ι κ ℝ} {Λ : ℝ} (h : (Λ • 1 - Kᵀ * K).PosSemidef) :
    Derives (∅ : System (ι ⊕ κ)) 4 0
      (|Λ| * Fintype.card ι * Fintype.card κ + (∑ i, ∑ j, |K i j|) ^ 2)
      (C Λ * (∑ i, X (Sum.inl i) ^ 2) * (∑ j, X (Sum.inr j) ^ 2) -
        (∑ i, ∑ j, C (K i j) * X (Sum.inl i) * X (Sum.inr j)) ^ 2) := by
  set R := MvPolynomial (ι ⊕ κ) ℝ
  have hv : ∑ i, ∑ j, C (K i j) * X (Sum.inl i) * X (Sum.inr j) =
      ∑ i, (X (Sum.inl i) : R) * ∑ j, C (K i j) * X (Sum.inr j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have e : C Λ * (∑ i, X (Sum.inl i) ^ 2) * (∑ j, X (Sum.inr j) ^ 2) -
      (∑ i, ∑ j, C (K i j) * X (Sum.inl i) * X (Sum.inr j)) ^ 2 =
        (∑ i, (X (Sum.inl i) : R) ^ 2) * (C Λ * ∑ j, X (Sum.inr j) ^ 2 -
          ∑ i, (∑ j, C (K i j) * X (Sum.inr j)) ^ 2) +
        ((∑ i, (X (Sum.inl i) : R) ^ 2) * (∑ i, (∑ j, C (K i j) * X (Sum.inr j)) ^ 2) -
          (∑ i, (X (Sum.inl i) : R) * ∑ j, C (K i j) * X (Sum.inr j)) ^ 2) := by
    rw [hv]
    ring
  have hx : (∑ i, (X (Sum.inl i) : R) ^ 2).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X_pow _ 2).le
  have hy : (∑ j, (X (Sum.inr j) : R) ^ 2).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_X_pow _ 2).le
  have hp : (∑ i, ∑ j, C (K i j) * X (Sum.inl i) * X (Sum.inr j) : R).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦
      totalDegree_mul_le_of_le ((totalDegree_C_mul_le _ _).trans (totalDegree_X _).le)
        (totalDegree_X _).le
  refine of_isSumSq ∅ ?_ ((totalDegree_sub_le_of_le (totalDegree_mul_le_of_le
    ((totalDegree_C_mul_le _ _).trans hx) hy) (totalDegree_pow_le_of_le 2 hp)).trans
      (by omega)) (coeffNorm1_sub_le_of_le (coeffNorm1_mul_le_of_le ?_ ?_)
        (coeffNorm1_pow_le_of_le ?_ 2))
  · rw [e]
    exact ((IsSumSq.sum_sq _ _).mul (isSumSq_sub_sum_sq h)).add
      (isSumSq_lagrange univ _ _)
  · rw [coeffNorm1_C_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Λ)
    simpa using coeffNorm1_sum_le_card_mul univ (fun i ↦ (X (Sum.inl i) ^ 2 : R))
      fun i _ ↦ (coeffNorm1_X_pow _ 2).le
  · simpa using coeffNorm1_sum_le_card_mul univ (fun j ↦ (X (Sum.inr j) ^ 2 : R))
      fun j _ ↦ (coeffNorm1_X_pow _ 2).le
  · exact (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦ (coeffNorm1_sum_le _ _).trans
      (sum_le_sum fun j _ ↦ (coeffNorm1_mul_le _ _).trans (by simp)))

end Bilinear

omit [Fintype ι] in
/-- **Nonnegative quadratic polynomials**: if `deg g ≤ 2` and `g(x) ≥ 0` for every `x`, then
`g ≥ 0` from no hypotheses, in degree `deg g` and size `‖g‖₁`.

Known; classical, by homogenizing to a positive semidefinite form; see [Lau09, Lemma 3.6]. -/
theorem quadratic [Finite ι] {g : MvPolynomial ι ℝ} (hdeg : g.totalDegree ≤ 2)
    (hg : ∀ x : ι → ℝ, 0 ≤ eval x g) :
    Derives (∅ : System ι) g.totalDegree 0 (coeffNorm1 g) g :=
  of_isSumSq ∅ (isSumSq_of_totalDegree_le_two hdeg hg) le_rfl le_rfl

end Derives

end SoS
