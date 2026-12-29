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
public import LeanPool.SumOfSquares.Gram
public import LeanPool.SumOfSquares.Moments
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gaussian whitening of forms

Let `ℓ₀(p) = E p(G)` be the expectation under a standard Gaussian vector `G`
(`SoS.Duality.gaussianExpect`).

* `ℓ₀(p²) > 0` for every nonzero polynomial `p` (`SoS.Duality.gaussianExpect_mul_self_pos`): in
  the Hermite basis, `ℓ₀(p²)` is the sum of the squared coefficients.
* **Whitening** (`SoS.Duality.exists_orthonormal`): if the Gram matrix `H_{ab} = ℓ(v_a v_b)` of a
  family of polynomials is positive definite, with spectral decomposition `H = U diag(λ) Uᵀ`, then
  `q_a = λ_a^{-1/2} ∑_b U_{ba} v_b` is `ℓ`-orthonormal and spans the same polynomials. For the
  monomials of degree `t` and `ℓ = ℓ₀` this gives an `ℓ₀`-orthonormal basis of the forms of
  degree `t` (`SoS.Duality.exists_orthonormal_forms`). For the monomials of degree at most `k`
  and any `ℓ` with `ℓ(p²) > 0` for nonzero `p` of degree at most `k`, such as `ℓ₀`, it gives an
  `ℓ`-orthonormal basis of the polynomials of degree at most `k`
  (`SoS.Duality.exists_orthonormal_le`), also as a finite set
  (`SoS.Duality.exists_orthonormal_finset`).
* A form of degree `n` is `∑_{|β| = n} c_β v^β` (`SoS.Duality.eq_sum_monomial_of_isHomogeneous`).
-/

@[expose] public section

namespace SoS

namespace Duality

open MvPolynomial Finset

variable {ι : Type*}

/-! ### Forms as combinations of monomials -/

/-- The exponents in `Finset.finsuppAntidiag univ n` are those of degree `n`. -/
theorem mem_finsuppAntidiag_univ [Fintype ι] [DecidableEq ι] {n : ℕ} {α : ι →₀ ℕ} :
    α ∈ finsuppAntidiag (univ : Finset ι) n ↔ α.degree = n := by
  simp [Finsupp.degree_eq_sum]

/-- A form of degree `n` is `∑_{|β| = n} c_β v^β`. -/
theorem eq_sum_monomial_of_isHomogeneous [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    {n : ℕ} {g : MvPolynomial ι R} (hg : g.IsHomogeneous n) :
    g = ∑ β : finsuppAntidiag (univ : Finset ι) n, monomial (β : ι →₀ ℕ) (g.coeff β) := by
  rw [Finset.sum_coe_sort (finsuppAntidiag univ n) fun β ↦ monomial β (g.coeff β)]
  conv_lhs => rw [g.as_sum]
  refine Finset.sum_subset (fun β hβ ↦ ?_) fun β _ hβ ↦ ?_
  · by_contra hne
    exact mem_support_iff.1 hβ (hg.coeff_eq_zero fun h ↦ hne (mem_finsuppAntidiag_univ.2 h))
  · rw [notMem_support_iff.1 hβ, monomial_zero]

/-- A polynomial of degree at most `k` is `∑_{|β| ≤ k} c_β v^β`. -/
private theorem eq_sum_monomial_of_totalDegree_le [Finite ι] {R : Type*} [CommSemiring R]
    {k : ℕ} {g : MvPolynomial ι R} (hg : g.totalDegree ≤ k) :
    g = ∑ β : monomialsLE ι k, monomial (β : ι →₀ ℕ) (g.coeff β) := by
  rw [Finset.sum_coe_sort (monomialsLE ι k) fun β ↦ monomial β (g.coeff β)]
  conv_lhs => rw [g.as_sum]
  exact Finset.sum_subset (support_subset_monomialsLE hg) fun β _ hβ ↦ by
    rw [notMem_support_iff.1 hβ, monomial_zero]

/-! ### The Gaussian functional -/

/-- The Gaussian expectation `p ↦ E p(G)`, as a linear functional. -/
noncomputable def gaussianExpect (ι : Type*) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun := Gaussian.expect
  map_add' := Gaussian.expect_add
  map_smul' r p := by
    rw [Gaussian.expect_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]

/-- `SoS.Duality.gaussianExpect` is `SoS.Gaussian.expect`. -/
theorem gaussianExpect_apply (p : MvPolynomial ι ℝ) :
    gaussianExpect ι p = Gaussian.expect p := rfl

/-- `E p(G)² ≥ 0`. -/
theorem gaussianExpect_mul_self_nonneg [Finite ι] (p : MvPolynomial ι ℝ) :
    0 ≤ gaussianExpect ι (p * p) := by
  rw [gaussianExpect_apply, ← sq]
  exact (Gaussian.isSumSq_expect_sq p).nonneg

/-- `E p(G)² > 0` for every nonzero polynomial `p`. -/
theorem gaussianExpect_mul_self_pos [Finite ι] {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    0 < gaussianExpect ι (p * p) := by
  obtain ⟨w, rfl⟩ := Gaussian.exists_eq_sum_hermiteMv p
  rw [gaussianExpect_apply, ← sq, Finsupp.sum, Gaussian.expect_sum_C_mul_hermiteMv_sq]
  have hne : w.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    exact hp (by simp [Finsupp.sum, h])
  exact sum_pos (fun α hα ↦ by have := Finsupp.mem_support_iff.1 hα; positivity) hne

/-! ### Whitening -/

section Whitening

variable {κ : Type*} [Fintype κ]

/-- `L((∑ₐ xₐ vₐ)(∑_b y_b v_b)) = ∑ₐ ∑_b xₐ y_b L(vₐ v_b)`. -/
theorem apply_sum_mul_sum (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (v : κ → MvPolynomial ι ℝ)
    (x y : κ → ℝ) :
    L ((∑ a, C (x a) * v a) * ∑ b, C (y b) * v b) = ∑ a, ∑ b, x a * y b * L (v a * v b) := by
  rw [sum_mul_sum, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [show C (x a) * v a * (C (y b) * v b) = (x a * y b) • (v a * v b) by
    rw [smul_eq_C_mul, map_mul]; ring, map_smul, smul_eq_mul]

/-- The quadratic form of the Gram matrix of `v` under `ℓ`. -/
private theorem dotProduct_gram_mulVec (ℓ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (v : κ → MvPolynomial ι ℝ)
    (x : κ → ℝ) :
    dotProduct (star x) ((Matrix.of fun a b ↦ ℓ (v a * v b)).mulVec x) =
      ℓ ((∑ a, C (x a) * v a) * ∑ a, C (x a) * v a) := by
  rw [apply_sum_mul_sum]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

variable [DecidableEq κ]

/-- The spectral decomposition of a positive definite real matrix, entrywise:
`∑_b ∑_{b'} U_{ba} U_{b'c} H_{bb'} = λ_a [a = c]`, `∑ₐ U_{ba} U_{b'a} = [b = b']`, and `λ > 0`. -/
private theorem exists_spectral {H : Matrix κ κ ℝ} (hH : H.PosDef) :
    ∃ (U : Matrix κ κ ℝ) (l : κ → ℝ), (∀ k, 0 < l k) ∧
      (∀ a c, ∑ b, ∑ b', U b a * U b' c * H b b' = if a = c then l a else 0) ∧
      ∀ b b', ∑ a, U b a * U b' a = if b = b' then 1 else 0 := by
  set V := hH.1.eigenvectorUnitary
  refine ⟨V, hH.1.eigenvalues, hH.eigenvalues_pos, fun a c ↦ ?_, fun b b' ↦ ?_⟩
  · have h := congrFun₂ hH.1.conjStarAlgAut_star_eigenvectorUnitary a c
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.diagonal_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp] at h
    rw [← h, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ by ring
  · have h := congrFun₂ (Unitary.coe_mul_star_self V) b b'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Unitary.coe_star, Matrix.star_apply, star_trivial] using h

/-- **Whitening**: if the Gram matrix `(ℓ(vₐ v_b))_{ab}` is positive definite, some `ℓ`-orthonormal
family `q` spans the same polynomials as `v`. -/
theorem exists_orthonormal (ℓ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (v : κ → MvPolynomial ι ℝ)
    (hpos : ∀ x : κ → ℝ, x ≠ 0 → 0 < ℓ ((∑ a, C (x a) * v a) * ∑ a, C (x a) * v a)) :
    ∃ q : κ → MvPolynomial ι ℝ, (∀ a c, ℓ (q a * q c) = if a = c then 1 else 0) ∧
      (∀ a, ∃ y : κ → ℝ, q a = ∑ b, C (y b) * v b) ∧
      ∀ b, ∃ y : κ → ℝ, v b = ∑ a, C (y a) * q a := by
  set H : Matrix κ κ ℝ := Matrix.of fun a b ↦ ℓ (v a * v b)
  have hH : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun a b ↦ by simp [H, mul_comm]) fun x hx ↦ ?_
    rw [dotProduct_gram_mulVec]
    exact hpos x hx
  obtain ⟨U, l, hl, hdiag, horth⟩ := exists_spectral hH
  refine ⟨fun a ↦ ∑ b : κ, C (U b a / √(l a)) * v b, fun a c ↦ ?_, fun a ↦ ⟨_, rfl⟩,
    fun b ↦ ⟨fun a ↦ U b a * √(l a), ?_⟩⟩
  · rw [apply_sum_mul_sum]
    have e : ∑ b, ∑ b', U b a / √(l a) * (U b' c / √(l c)) * ℓ (v b * v b') =
        (∑ b, ∑ b', U b a * U b' c * H b b') / (√(l a) * √(l c)) := by
      rw [sum_div]
      exact sum_congr rfl fun b _ ↦ by
        rw [sum_div]
        exact sum_congr rfl fun b' _ ↦ by simp only [H, Matrix.of_apply]; ring
    rw [e, hdiag]
    split_ifs with h
    · subst h
      rw [Real.mul_self_sqrt (hl a).le, div_self (hl a).ne']
    · rw [zero_div]
  · have e : ∀ b', ∑ a, U b a * √(l a) * (U b' a / √(l a)) = if b = b' then 1 else 0 :=
      fun b' ↦ by
        rw [← horth b b']
        exact sum_congr rfl fun a _ ↦ by field_simp [(Real.sqrt_pos.2 (hl a)).ne']
    simp only [mul_sum, ← mul_assoc, ← map_mul]
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum, e]
    simp

end Whitening

/-- **An `ℓ₀`-orthonormal basis of the forms of degree `t`**, for the Gaussian expectation `ℓ₀`. -/
theorem exists_orthonormal_forms [Fintype ι] [DecidableEq ι] (t : ℕ) :
    ∃ q : finsuppAntidiag (univ : Finset ι) t → MvPolynomial ι ℝ,
      (∀ a, (q a).IsHomogeneous t) ∧
      (∀ a c, gaussianExpect ι (q a * q c) = if a = c then 1 else 0) ∧
      ∀ p : MvPolynomial ι ℝ, p.IsHomogeneous t →
        ∃ x : finsuppAntidiag (univ : Finset ι) t → ℝ, p = ∑ a, C (x a) * q a := by
  set v : finsuppAntidiag (univ : Finset ι) t → MvPolynomial ι ℝ :=
    fun α ↦ monomial (α : ι →₀ ℕ) 1
  have hv : ∀ α, (v α).IsHomogeneous t :=
    fun α ↦ isHomogeneous_monomial _ (mem_finsuppAntidiag_univ.1 α.property)
  have hpos : ∀ x : finsuppAntidiag (univ : Finset ι) t → ℝ, x ≠ 0 →
      0 < gaussianExpect ι ((∑ a, C (x a) * v a) * ∑ a, C (x a) * v a) := by
    intro x hx
    refine gaussianExpect_mul_self_pos fun h0 ↦ hx (_root_.funext fun α ↦ ?_)
    have h := congrArg (fun p : MvPolynomial ι ℝ ↦ p.coeff (α : ι →₀ ℕ)) h0
    simp only [coeff_sum, coeff_C_mul, v, coeff_monomial, AddMonoidAlgebra.coeff_zero] at h
    rwa [sum_eq_single α
      (fun β _ hβ ↦ by rw [ite_eq_right fun h ↦ hβ (Subtype.ext h.symm), mul_zero])
      (by simp), ite_eq_left rfl, mul_one] at h
  obtain ⟨q, horth, hqv, hvq⟩ := exists_orthonormal (gaussianExpect ι) v hpos
  choose y hy using hvq
  refine ⟨q, fun a ↦ ?_, horth, fun p hp ↦
    ⟨fun a ↦ ∑ α : finsuppAntidiag (univ : Finset ι) t, p.coeff (α : ι →₀ ℕ) * y α a, ?_⟩⟩
  · obtain ⟨z, hz⟩ := hqv a
    rw [hz]
    exact IsHomogeneous.sum _ _ _ fun b _ ↦ (hv b).C_mul _
  · conv_lhs => rw [eq_sum_monomial_of_isHomogeneous hp]
    have hmon : ∀ α : finsuppAntidiag (univ : Finset ι) t,
        monomial (α : ι →₀ ℕ) (p.coeff α) = C (p.coeff α) * v α := fun α ↦ by
      rw [C_mul_monomial, mul_one]
    simp only [hmon, hy, mul_sum, ← mul_assoc, ← map_mul]
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum]

/-- **An `ℓ`-orthonormal basis of the polynomials of degree at most `k`**, for a functional `ℓ`
with `ℓ(p²) > 0` for every nonzero polynomial `p` of degree at most `k`. -/
theorem exists_orthonormal_le [Finite ι] [DecidableEq ι] (ℓ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) {k : ℕ}
    (hℓ : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ k → p ≠ 0 → 0 < ℓ (p * p)) :
    ∃ q : monomialsLE ι k → MvPolynomial ι ℝ,
      (∀ a, (q a).totalDegree ≤ k) ∧
      (∀ a c, ℓ (q a * q c) = if a = c then 1 else 0) ∧
      ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ k →
        ∃ x : monomialsLE ι k → ℝ, p = ∑ a, C (x a) * q a := by
  set v : monomialsLE ι k → MvPolynomial ι ℝ := fun α ↦ monomial (α : ι →₀ ℕ) 1
  have hv : ∀ α, (v α).totalDegree ≤ k :=
    fun α ↦ (isHomogeneous_monomial _ rfl).totalDegree_le.trans (mem_monomialsLE.1 α.property)
  have hpos : ∀ x : monomialsLE ι k → ℝ, x ≠ 0 →
      0 < ℓ ((∑ a, C (x a) * v a) * ∑ a, C (x a) * v a) := by
    intro x hx
    refine hℓ _ (totalDegree_finsetSum_le fun a _ ↦ (totalDegree_C_mul_le _ _).trans (hv a))
      fun h0 ↦ hx (_root_.funext fun α ↦ ?_)
    have h := congrArg (fun p : MvPolynomial ι ℝ ↦ p.coeff (α : ι →₀ ℕ)) h0
    simp only [coeff_sum, coeff_C_mul, v, coeff_monomial, AddMonoidAlgebra.coeff_zero] at h
    rwa [sum_eq_single α
      (fun β _ hβ ↦ by rw [ite_eq_right fun h ↦ hβ (Subtype.ext h.symm), mul_zero])
      (by simp), ite_eq_left rfl, mul_one] at h
  obtain ⟨q, horth, hqv, hvq⟩ := exists_orthonormal ℓ v hpos
  choose y hy using hvq
  refine ⟨q, fun a ↦ ?_, horth, fun p hp ↦
    ⟨fun a ↦ ∑ α : monomialsLE ι k, p.coeff (α : ι →₀ ℕ) * y α a, ?_⟩⟩
  · obtain ⟨z, hz⟩ := hqv a
    rw [hz]
    exact totalDegree_finsetSum_le fun b _ ↦ (totalDegree_C_mul_le _ _).trans (hv b)
  · conv_lhs => rw [eq_sum_monomial_of_totalDegree_le hp]
    have hmon : ∀ α : monomialsLE ι k,
        monomial (α : ι →₀ ℕ) (p.coeff α) = C (p.coeff α) * v α := fun α ↦ by
      rw [C_mul_monomial, mul_one]
    simp only [hmon, hy, mul_sum, ← mul_assoc, ← map_mul]
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum]

/-- **An `ℓ`-orthonormal finite set spanning the polynomials of degree at most `k`**, for a
functional `ℓ` with `ℓ(p²) > 0` for every nonzero polynomial `p` of degree at most `k`:
`ℓ((∑_{b ∈ B} x_b b)²) = ∑_{b ∈ B} x_b²` for all coefficients `x`. -/
theorem exists_orthonormal_finset [Finite ι] (ℓ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    {k : ℕ} (hℓ : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ k → p ≠ 0 → 0 < ℓ (p * p)) :
    ∃ B : Finset (MvPolynomial ι ℝ), (∀ b ∈ B, b.totalDegree ≤ k) ∧
      (∀ x : MvPolynomial ι ℝ → ℝ, ℓ ((∑ b ∈ B, C (x b) * b) ^ 2) = ∑ b ∈ B, x b ^ 2) ∧
      ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ k →
        ∃ x : MvPolynomial ι ℝ → ℝ, p = ∑ b ∈ B, C (x b) * b := by
  classical
  obtain ⟨q, hqdeg, horth, hspan⟩ := exists_orthonormal_le ℓ hℓ
  have hinj : Set.InjOn q ↑(univ : Finset (monomialsLE ι k)) := fun a _ c _ hac ↦ by
    by_contra hne
    have h₁ := horth a c
    rw [ite_eq_right hne, hac, horth c c, ite_eq_left rfl] at h₁
    exact one_ne_zero h₁
  have : Nonempty (monomialsLE ι k) := ⟨⟨0, by simp⟩⟩
  have hinv : ∀ a, Function.invFun q (q a) = a :=
    Function.leftInverse_invFun fun a c hac ↦ hinj (mem_univ a) (mem_univ c) hac
  refine ⟨univ.image q, fun b hb ↦ ?_, fun x ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact hqdeg a
  · rw [sum_image hinj, sum_image hinj, sq, apply_sum_mul_sum]
    simp [horth, sq]
  · obtain ⟨y, hy⟩ := hspan p hp
    refine ⟨fun b ↦ y (Function.invFun q b), ?_⟩
    rw [sum_image hinj]
    simp only [hinv]
    exact hy

end Duality

end SoS
