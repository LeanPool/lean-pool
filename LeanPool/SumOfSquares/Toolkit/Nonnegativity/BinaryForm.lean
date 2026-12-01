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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Univariate
public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Nonnegative binary forms

For a binary form `Q(u, v)`, a polynomial in two indeterminates `X 0`, `X 1` that is homogeneous
of degree `2d` (every monomial has degree `2d`):

* **Hilbert** (`SoS.exists_sq_add_sq_of_isHomogeneous_of_nonneg`): if `Q(t, 1) ≥ 0` for every
  real `t` (in particular, if `Q ≥ 0` on `ℝ²`), then `Q` is a sum of two squares of forms of
  degree `d` (`SoS.isSumSq_binary_form`). So `Q ≥ 0` from no hypotheses, in degree `2d` and size
  `‖Q‖₁` (`SoS.Derives.binary_form`).

**Proof.** Dehomogenize, write `Q(t, 1) = a(t)² + b(t)²` (`SoS.exists_sq_add_sq_of_nonneg`), where
`deg a, deg b ≤ d` since the leading coefficients of the two squares do not cancel
(`Polynomial.natDegree_sq_add_sq`), and homogenize back: `Q = A² + B²` with
`A(u, v) = v^d a(u/v)` and `B(u, v) = v^d b(u/v)`.

## References

* [D. Hilbert, *Ueber die Darstellung definiter Formen als Summe von Formenquadraten*][Hil88]
-/

@[expose] public section

namespace SoS

open MvPolynomial

/-- The dehomogenization `Q(t, 1)`. -/
private theorem eval_aeval_X_one (Q : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (aeval ![Polynomial.X, 1] Q).eval t = eval ![t, 1] Q := by
  have e : (fun i ↦ Polynomial.aeval t ((![Polynomial.X, 1] : Fin 2 → Polynomial ℝ) i)) =
      ![t, 1] := by
    funext i
    fin_cases i <;> simp
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, e]
  rfl

/-- The dehomogenization of a form of degree `n` has degree at most `n`. -/
theorem natDegree_aeval_X_one_le {Q : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : (aeval ![(Polynomial.X : Polynomial ℝ), 1] Q).natDegree ≤ n := by
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [aeval_monomial, Finsupp.prod_fintype m
    (fun i k ↦ (![Polynomial.X, 1] : Fin 2 → Polynomial ℝ) i ^ k) (fun i ↦ pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := hQ (mem_support_iff.1 hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at this
  omega

/-- **Hilbert**: if `Q(u, v)` is homogeneous of degree `2d` and `Q(t, 1) ≥ 0` for every real `t`
(in particular, if `Q ≥ 0` on `ℝ²`), then `Q = A² + B²` for forms `A`, `B` of degree `d`. -/
theorem exists_sq_add_sq_of_isHomogeneous_of_nonneg {Q : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hQ : Q.IsHomogeneous (2 * d)) (hnn : ∀ t : ℝ, 0 ≤ eval ![t, 1] Q) :
    ∃ A B : MvPolynomial (Fin 2) ℝ, A.IsHomogeneous d ∧ B.IsHomogeneous d ∧ Q = A ^ 2 + B ^ 2 := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_of_nonneg fun t ↦ by
    rw [eval_aeval_X_one]
    exact hnn t
  have hd : a.natDegree ≤ d ∧ b.natDegree ≤ d := by
    have hg := hab ▸ natDegree_aeval_X_one_le hQ
    rw [Polynomial.natDegree_sq_add_sq] at hg
    omega
  refine ⟨a.homogenize d, b.homogenize d, Polynomial.isHomogeneous_homogenize _,
    Polynomial.isHomogeneous_homogenize _, ?_⟩
  rw [← Polynomial.homogenize_eq_of_isHomogeneous hQ hab, Polynomial.homogenize_add, two_mul,
    sq, sq, Polynomial.homogenize_mul _ _ hd.1 hd.1, Polynomial.homogenize_mul _ _ hd.2 hd.2,
    ← sq, ← sq]

/-- **A nonnegative binary form is a sum of squares**: if `Q(u, v)` is homogeneous of degree `2d`
and `Q(t, 1) ≥ 0` for every real `t` (in particular, if `Q ≥ 0` on `ℝ²`), then `Q` is a sum of
squares. -/
theorem isSumSq_binary_form {Q : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hQ : Q.IsHomogeneous (2 * d)) (hnn : ∀ t : ℝ, 0 ≤ eval ![t, 1] Q) : IsSumSq Q := by
  obtain ⟨A, B, -, -, rfl⟩ := exists_sq_add_sq_of_isHomogeneous_of_nonneg hQ hnn
  exact (IsSumSq.sq _).add (IsSumSq.sq _)

namespace Derives

/-- **Nonnegative binary forms**: if `Q(u, v)` is homogeneous of degree `2d` and `Q(t, 1) ≥ 0` for
every real `t` (in particular, if `Q ≥ 0` on `ℝ²`), then `Q ≥ 0` from no hypotheses, in degree `2d`
and size `‖Q‖₁`.

Known; classical, by dehomogenizing to a polynomial nonnegative on the real line (for definite forms
in [Hil88, p. 342]). -/
theorem binary_form {Q : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hQ : Q.IsHomogeneous (2 * d))
    (hnn : ∀ t : ℝ, 0 ≤ eval ![t, 1] Q) :
    Derives (∅ : System (Fin 2)) (2 * d) 0 (coeffNorm1 Q) Q :=
  of_isSumSq ∅ (isSumSq_binary_form hQ hnn) hQ.totalDegree_le le_rfl

end Derives

end SoS
