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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Poincare

/-!
# Tools for moments of polynomials

Let `X = (Xᵢ)_{i ∈ ι}` be a random vector given by its moments `E[X^β] = M β`
(`SoS.momentExpect`), and let `P = (Pⱼ)_{j ∈ κ}` be polynomials in `x` whose coefficients are
polynomials in indeterminates (the ring `MvPolynomial σ ℝ`).

* `SoS.isSumSq_young_of_isSumSq`: `(q - 1) a^q + b^q - q a^{q-1} b` is a sum of squares when `a`
  and `b` are.
* `SoS.totalDegree_momentExpect_le`: `E[F]` has degree at most a bound on the degrees of the
  coefficients of `F`.
* `SoS.copyMoment`: the moments of two independent copies `(x, y)` of `X`, with
  `E[F(x) G(y)] = E[F] E[G]` (`SoS.momentExpect_copy_rename_mul`) and positivity
  (`SoS.copyMoment_pos`).
* `SoS.iterPderiv`, `SoS.meanDerivSq`: iterated partial derivatives and the squared Frobenius norm
  `‖E ∇^k P‖_F²` of the mean derivative tensor; `SoS.jac` is the Jacobian, with
  `‖E ∇^k (∇P)‖_F² = ‖E ∇^{k+1} P‖_F²` (`SoS.meanDerivSq_jac`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι σ κ : Type*} [Fintype ι] {M : (ι →₀ ℕ) → ℝ}

/-! ### Young's inequality -/

/-- `(n + 1) a^{n+2} + b^{n+2} - (n + 2) a^{n+1} b` is a sum of squares when `a`, `b` are: it is
`(a - b)²` for `n = 0`, and `b` times the previous one plus `(n + 2) a^{n+1} (a - b)²`. -/
private theorem isSumSq_young_add_two {R : Type*} [CommRing R] {a b : R} (ha : IsSumSq a)
    (hb : IsSumSq b) : ∀ n : ℕ,
    IsSumSq (((n : R) + 1) * a ^ (n + 2) + b ^ (n + 2) - ((n : R) + 2) * a ^ (n + 1) * b)
  | 0 => by
    convert IsSumSq.sq (a - b) using 1
    push_cast
    ring
  | n + 1 => by
    have e : (((n + 1 : ℕ) : R) + 1) * a ^ (n + 1 + 2) + b ^ (n + 1 + 2) -
        (((n + 1 : ℕ) : R) + 2) * a ^ (n + 1 + 1) * b =
        b * (((n : R) + 1) * a ^ (n + 2) + b ^ (n + 2) - ((n : R) + 2) * a ^ (n + 1) * b) +
          ((n + 2 : ℕ) : R) * a ^ (n + 1) * (a - b) ^ 2 := by
      push_cast
      ring
    rw [e]
    exact (hb.mul (isSumSq_young_add_two ha hb n)).add
      (((IsSumSq.natCast _).mul (ha.pow _)).mul (IsSumSq.sq _))

/-- **Weighted Young inequality**: `(q - 1) a^q + b^q - q a^{q-1} b` is a sum of squares when `a`
and `b` are, from `(q - 1) a^q + b^q - q a^{q-1} b = (a - b)² ∑_{k ≤ q-2} (k + 1) a^k b^{q-2-k}`. -/
theorem isSumSq_young_of_isSumSq {R : Type*} [CommRing R] {a b : R} (ha : IsSumSq a)
    (hb : IsSumSq b) {q : ℕ} (hq : 1 ≤ q) :
    IsSumSq (((q : R) - 1) * a ^ q + b ^ q - (q : R) * a ^ (q - 1) * b) := by
  obtain _ | _ | n := q
  · omega
  · simp
  · convert isSumSq_young_add_two ha hb n using 1
    push_cast
    ring

/-! ### Two independent copies -/

section Copy

omit [Fintype ι]

/-- The moments of two independent copies `(x, y)` of `X` on `ι ⊕ ι`: `E[x^β y^γ] = M β M γ`. -/
noncomputable def copyMoment (M : (ι →₀ ℕ) → ℝ) (β : ι ⊕ ι →₀ ℕ) : ℝ :=
  M (Finsupp.sumFinsuppEquivProdFinsupp β).1 * M (Finsupp.sumFinsuppEquivProdFinsupp β).2

/-- `E[F(x) G(y)] = E[F] E[G]` for independent copies `x`, `y`. -/
theorem momentExpect_copy_rename_mul {R : Type*} [CommRing R] [Algebra ℝ R]
    (F G : MvPolynomial ι R) :
    momentExpect (copyMoment M) (rename Sum.inl F * rename Sum.inr G) =
      momentExpect M F * momentExpect M G := by
  induction F using MvPolynomial.induction_on' with
  | monomial β r =>
    induction G using MvPolynomial.induction_on' with
    | monomial γ s =>
      have e : Finsupp.sumFinsuppEquivProdFinsupp (β.sumElim γ) = (β, γ) :=
        Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (β, γ)
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, ← Finsupp.sumElim_eq_add,
        momentExpect_monomial, momentExpect_monomial, momentExpect_monomial, copyMoment, e,
        smul_mul_smul_comm]
    | add G₁ G₂ h₁ h₂ => rw [map_add, mul_add, momentExpect_add, h₁, h₂, momentExpect_add, mul_add]
  | add F₁ F₂ h₁ h₂ => rw [map_add, add_mul, momentExpect_add, h₁, h₂, momentExpect_add, add_mul]

/-- `sumAlgEquiv` on monomials: `x^β y^γ r ↦ x^β (y^γ r)`. -/
private theorem sumAlgEquiv_monomial (β : ι ⊕ ι →₀ ℕ) (r : ℝ) :
    sumAlgEquiv ℝ ι ι (monomial β r) = monomial (Finsupp.sumFinsuppEquivProdFinsupp β).1
      (monomial (Finsupp.sumFinsuppEquivProdFinsupp β).2 r) := by
  simp [sumAlgEquiv, monomial]

/-- The expectation over two independent copies is the iterated expectation, over `x` with
coefficients in `ℝ[y]` and then over `y`. -/
private theorem momentExpect_copyMoment (P : MvPolynomial (ι ⊕ ι) ℝ) :
    momentExpect (copyMoment M) P = momentExpect M (momentExpect M (sumAlgEquiv ℝ ι ι P)) := by
  induction P using MvPolynomial.induction_on' with
  | monomial β r =>
    simp only [sumAlgEquiv_monomial, momentExpect_monomial, smul_monomial, copyMoment,
      smul_eq_mul]
    ring
  | add P Q hP hQ => rw [map_add, momentExpect_add, momentExpect_add, momentExpect_add, hP, hQ]

/-- `sumAlgEquiv` does not raise the degree in `x`. -/
private theorem totalDegree_sumAlgEquiv_le {D : ℕ} {p : MvPolynomial (ι ⊕ ι) ℝ}
    (hp : p.totalDegree ≤ D) : (sumAlgEquiv ℝ ι ι p).totalDegree ≤ D := by
  rw [p.as_sum, map_sum]
  exact totalDegree_finsetSum_le fun β hβ ↦ by
    rw [sumAlgEquiv_monomial]
    exact (totalDegree_monomial_le _ _).trans
      ((Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _).trans
        ((le_totalDegree hβ).trans hp))

/-- The coefficients of `sumAlgEquiv p` have degree in `y` at most `deg p`. -/
private theorem totalDegree_coeff_sumAlgEquiv_le {D : ℕ} {p : MvPolynomial (ι ⊕ ι) ℝ}
    (hp : p.totalDegree ≤ D) (α : ι →₀ ℕ) : ((sumAlgEquiv ℝ ι ι p).coeff α).totalDegree ≤ D := by
  classical
  rw [p.as_sum, map_sum, coeff_sum]
  refine totalDegree_finsetSum_le fun β hβ ↦ ?_
  rw [sumAlgEquiv_monomial, coeff_monomial]
  split_ifs
  · exact (totalDegree_monomial_le _ _).trans
      ((Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _).trans
        ((le_totalDegree hβ).trans hp))
  · rw [totalDegree_zero]
    exact Nat.zero_le _

/-- `E[F]` has degree at most a bound on the degrees of the coefficients of `F`. -/
theorem totalDegree_momentExpect_le {F : MvPolynomial ι (MvPolynomial σ ℝ)} {a : ℕ}
    (hF : ∀ α, (F.coeff α).totalDegree ≤ a) : (momentExpect M F).totalDegree ≤ a :=
  totalDegree_finsetSum_le fun β _ ↦ (totalDegree_smul_le _ _).trans (hF β)

/-- **Positivity of two independent copies**: if `E` is positive on squares of degree at most `D`,
so is the expectation over two independent copies. -/
theorem copyMoment_pos {D : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ D → 0 ≤ momentExpect M (p ^ 2)) :
    ∀ p : MvPolynomial (ι ⊕ ι) ℝ, p.totalDegree ≤ D → 0 ≤ momentExpect (copyMoment M) (p ^ 2) := by
  intro p hp
  have h1 : (sumAlgEquiv ℝ ι ι p).totalDegree ≤ D := totalDegree_sumAlgEquiv_le hp
  have h2 : ∀ α, ((sumAlgEquiv ℝ ι ι p).coeff α).totalDegree ≤ D :=
    totalDegree_coeff_sumAlgEquiv_le hp
  rw [momentExpect_copyMoment, map_pow]
  refine momentExpect_nonneg_of_isSumSq hpos (isSumSq_momentExpect_sq hpos h1) ?_
  rw [two_mul]
  exact totalDegree_momentExpect_le fun α ↦ by rw [sq]; exact totalDegree_coeff_mul_le h2 h2 α

end Copy

/-! ### Mean derivative tensors -/

/-- The iterated partial derivative `∂_{I (k-1)} ⋯ ∂_{I 0} f`, differentiating first in `I 0`. -/
noncomputable def iterPderiv {R : Type*} [CommSemiring R] :
    {k : ℕ} → (Fin k → ι) → MvPolynomial ι R → MvPolynomial ι R
  | 0, _, f => f
  | _ + 1, I, f => iterPderiv (Fin.tail I) (pderiv (I 0) f)

/-- The squared Frobenius norm `‖E ∇^k P‖_F² = ∑ⱼ ∑_{I : [k] → ι} (E ∂_I Pⱼ)²` of the mean
derivative tensor of order `k`. -/
noncomputable def meanDerivSq [Fintype κ] (M : (ι →₀ ℕ) → ℝ)
    (P : κ → MvPolynomial ι (MvPolynomial σ ℝ)) (k : ℕ) : MvPolynomial σ ℝ :=
  ∑ j, ∑ I : Fin k → ι, momentExpect M (iterPderiv I (P j)) ^ 2

/-- The Jacobian `(∂ᵢ Pⱼ)_{(j, i)}` of a family of polynomials. -/
noncomputable def jac {R : Type*} [CommSemiring R] (P : κ → MvPolynomial ι R) :
    κ × ι → MvPolynomial ι R :=
  fun ji ↦ pderiv ji.2 (P ji.1)

/-- The squared norm of the Jacobian, `‖∇P‖² = ∑ⱼ ∑ᵢ (∂ᵢ Pⱼ)²`. -/
noncomputable def gradSqNorm [Fintype κ] {R : Type*} [CommSemiring R]
    (P : κ → MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ j, ∑ i, pderiv i (P j) ^ 2

/-- The centered squared norm `‖P - E P‖² = ∑ⱼ (Pⱼ - E Pⱼ)²`. -/
noncomputable def centeredSqNorm [Fintype κ] (M : (ι →₀ ℕ) → ℝ)
    (P : κ → MvPolynomial ι (MvPolynomial σ ℝ)) : MvPolynomial ι (MvPolynomial σ ℝ) :=
  ∑ j, (P j - C (momentExpect M (P j))) ^ 2

/-- The mean derivative tensors of the Jacobian are those of `P`, one order higher. -/
theorem meanDerivSq_jac [Fintype κ] (P : κ → MvPolynomial ι (MvPolynomial σ ℝ)) (k : ℕ) :
    meanDerivSq M (jac P) k = meanDerivSq M P (k + 1) := by
  simp only [meanDerivSq, jac]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
  rfl

/-- `‖∇P‖²` is the squared norm of the Jacobian. -/
theorem gradSqNorm_eq [Fintype κ] {R : Type*} [CommSemiring R] (P : κ → MvPolynomial ι R) :
    gradSqNorm P = ∑ ji, jac P ji ^ 2 := by
  rw [gradSqNorm, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] in
/-- The Jacobian lowers the degree by one. -/
theorem totalDegree_jac_le {R : Type*} [CommSemiring R] {P : κ → MvPolynomial ι R} {d : ℕ}
    (hP : ∀ j, (P j).totalDegree ≤ d) (ji : κ × ι) : (jac P ji).totalDegree ≤ d - 1 := by
  by_cases h : pderiv ji.2 (P ji.1) = 0
  · simp [jac, h]
  · have h1 := totalDegree_pderiv_add_one_le h
    have h2 := hP ji.1
    simp only [jac]
    omega

end SoS
