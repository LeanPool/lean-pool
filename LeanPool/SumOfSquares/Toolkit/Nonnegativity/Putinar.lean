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

public import LeanPool.SumOfSquares.Preordering
public import LeanPool.SumOfSquares.RealAlgebra.QuadraticModule

/-!
# Putinar's Positivstellensatz

* **Putinar's Positivstellensatz** (`SoS.Derives.putinar`): let `A` be a system in finitely many
  indeterminates that proves `N - ‖x‖² ≥ 0` with at most one hypothesis in each term of the
  proof. Every polynomial `g` positive on the real solutions of `A` has a proof of `g ≥ 0` from
  `A`, in some degree, with at most one hypothesis in each term of the proof.

There is no bound on the degree. With `g = -1`: such a system with no real solution has a
refutation with at most one hypothesis in each term. With soundness, for every `c` below `g` on
the solutions of `A`, every pseudo-expectation of large enough degree satisfying `A` has
`𝔼 g ≥ c`: the values of the hierarchy converge to the minimum (Lasserre).

**Proof.** The polynomials with a proof with at most one hypothesis in each term form the
quadratic module of `A` (`SoS.System.quadModule`), Archimedean as it contains `N - ‖x‖²`
(`AddSubmonoid.IsQuadraticModule.exists_sub_mem_of_sub_sum_sq_mem`). Jacobi's representation
theorem (`AddSubmonoid.IsQuadraticModule.mem_of_forall_pos`) puts `g` in it, as the
`ℝ`-algebra homomorphisms `ℝ[x] → ℝ` nonnegative on it are the evaluations at the real solutions.

## References

* [Lau09] M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*, in
  Emerging Applications of Algebraic Geometry, IMA Vol. Math. Appl. 149, Springer (2009).
* [Put93] M. Putinar, *Positive polynomials on compact semi-algebraic sets*, Indiana Univ. Math.
  J. 42 (1993).
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*} [Fintype σ] {A : System σ}

namespace Derives

/-- **Putinar's Positivstellensatz**: if a system proves `N - ‖x‖² ≥ 0` with at most one
hypothesis in each term of the proof, it proves every polynomial positive on its real solutions
nonnegative, in some degree, with at most one hypothesis in each term of the proof.

Known; [Put93], see [Lau09, Theorem 3.20] (proof in §3.7, with the condition that every `p` has
`N ± p` in the quadratic module, which follows from `N - ‖x‖²`, [Lau09, Theorem 3.17]); for the
convergence of the hierarchy, [Lau09, after Theorem 3.20] (noted by Lasserre). -/
theorem putinar {k₀ : ℕ} {Z₀ N₀ : ℝ} (hN : Derives A k₀ 1 Z₀ (C N₀ - ∑ i, X i ^ 2))
    {g : MvPolynomial σ ℝ}
    (hg : ∀ y : σ → ℝ, (∀ p ∈ A.ineq, 0 ≤ eval y p) → (∀ e ∈ A.eq, eval y e = 0) →
      0 < eval y g) :
    ∃ k Z, Derives A k 1 Z g := by
  have hM := A.isQuadraticModule_quadModule
  have h₀ : C N₀ - ∑ i, X i ^ 2 ∈ A.quadModule := System.mem_quadModule_iff.2 ⟨k₀, Z₀, hN⟩
  refine System.mem_quadModule_iff.1
    (hM.mem_of_forall_pos (hM.exists_sub_mem_of_sub_sum_sq_mem h₀) fun φ hφ ↦ ?_)
  obtain ⟨hφy, h₁, h₂⟩ := A.eval_of_algHom_nonneg φ hφ
  rw [hφy]
  exact hg _ h₁ h₂

end Derives

end SoS
