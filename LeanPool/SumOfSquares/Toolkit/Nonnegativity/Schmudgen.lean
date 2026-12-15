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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Positivstellensatz
public import LeanPool.SumOfSquares.RealAlgebra.Archimedean
public import Mathlib.Topology.Order.Compact

/-!
# Schmüdgen's Positivstellensatz

* **Schmüdgen's Positivstellensatz** (`SoS.Derives.schmudgen`): let `A` be a system in finitely
  many indeterminates with finitely many inequality constraints, `m` of them, and a compact set of
  real solutions. Every polynomial positive on it has a proof of nonnegativity from `A`, in some
  degree, with at most `m` hypotheses in each term of the proof.

There is no bound on the degree.

**Proof** (Berr and Wörmann's argument, as in Schweighofer's lecture notes, Theorem 4.3.5 and
Corollary 4.3.6). Choose `N` with `‖x‖² < N` on the solutions. Then `A ∪ {‖x‖² - N ≥ 0}` has no
real solution, and the Positivstellensatz (`SoS.Derives.exists_neg_one_of_forall_not`) refutes
it: `-1 = a - (N - ‖x‖²) b` with `a, b` in the preordering `T` of `A`
(`SoS.System.exists_eq_add_mul_of_mem_preordering_union_ineqs`). So `T` is Archimedean
(`Subsemiring.exists_sub_sum_sq_mem_of_mul_eq`), and Jacobi's representation theorem
(`AddSubmonoid.IsQuadraticModule.mem_of_forall_pos`) puts `g` in `T`, as the `ℝ`-algebra
homomorphisms `ℝ[x] → ℝ` nonnegative on `T` are the evaluations at the real solutions.

## References

* [Lau09] M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*, in
  Emerging Applications of Algebraic Geometry, IMA Vol. Math. Appl. 149, Springer (2009).
* [Sch22] M. Schweighofer, *Real algebraic geometry, positivity and convexity*, lecture notes,
  arXiv:2205.04211 (2022).
* [Sch91] K. Schmüdgen, *The K-moment problem for compact semi-algebraic sets*, Math. Ann. 289
  (1991).
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*} [Finite σ] {A : System σ}

namespace Derives

/-- **Schmüdgen's Positivstellensatz**: a system with finitely many inequality constraints and a
compact set of real solutions proves every polynomial positive on that set nonnegative, in some
degree, with at most as many hypotheses in each term of the proof as there are inequality
constraints.

Known; [Sch91], see [Lau09, Theorem 3.16] and [Sch22, Corollary 4.3.6] (proof by [Sch22, Theorem
4.3.5], there with the Positivstellensatz in the form `(1 + t)(N - ‖x‖²) ∈ 1 + T`). -/
theorem schmudgen (hA : A.ineq.Finite)
    (hK : IsCompact {y : σ → ℝ | (∀ p ∈ A.ineq, 0 ≤ eval y p) ∧ ∀ e ∈ A.eq, eval y e = 0})
    {g : MvPolynomial σ ℝ}
    (hg : ∀ y : σ → ℝ, (∀ p ∈ A.ineq, 0 ≤ eval y p) → (∀ e ∈ A.eq, eval y e = 0) →
      0 < eval y g) :
    ∃ k Z, Derives A k hA.toFinset.card Z g := by
  have := Fintype.ofFinite σ
  obtain ⟨B, hB⟩ := (hK.image (by fun_prop : Continuous fun y : σ → ℝ ↦ ∑ i, y i ^ 2)).bddAbove
  set u : MvPolynomial σ ℝ := -(C (B + 1) - ∑ i, X i ^ 2)
  have hA' : (A ∪ System.ineqs {u}).ineq.Finite := by
    simpa using hA.union (Set.finite_singleton u)
  obtain ⟨k, Z, hd⟩ := exists_neg_one_of_forall_not hA' fun y hy₁ hy₂ ↦ by
    have hy : y ∈ {y : σ → ℝ | (∀ p ∈ A.ineq, 0 ≤ eval y p) ∧ ∀ e ∈ A.eq, eval y e = 0} :=
      ⟨fun p hp ↦ hy₁ p (by simp [hp]), fun e he ↦ hy₂ e (by simpa using he)⟩
    have h := hy₁ u (by simp)
    have := hB ⟨y, hy, rfl⟩
    simp only [u, map_neg, map_sub, eval_C, map_sum, map_pow, eval_X] at h
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ :=
    System.exists_eq_add_mul_of_mem_preordering_union_ineqs hd.mem_preordering
  obtain ⟨N, hN⟩ := Subsemiring.exists_sub_sum_sq_mem_of_mul_eq (T := A.preordering)
    (fun x ↦ System.isSumSq_mem_preordering (.mul_self x)) hb ha
    (by simp only [u] at hab; linear_combination hab)
  have hQ := A.isQuadraticModule_preordering
  refine exists_of_mem_preordering hA
    (hQ.mem_of_forall_pos (hQ.exists_sub_mem_of_sub_sum_sq_mem hN) fun φ hφ ↦ ?_)
  obtain ⟨hφy, h₁, h₂⟩ :=
    A.eval_of_algHom_nonneg φ fun m hm ↦ hφ m (A.quadModule_le_preordering hm)
  rw [hφy]
  exact hg _ h₁ h₂

end Derives

end SoS
