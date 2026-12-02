/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Tactic.TypeStar

/-!
# Gram-matrix convergence implies eventual linear independence

This file proves eventual linear-independence criteria from convergence of
Gram matrices. The generalized theorem
`eventually_linearIndependent_of_gram_tendsto_nondegenerate` handles
convergence to any matrix with nonzero determinant (e.g. a diagonal matrix
with positive entries). The special case of convergence to the identity is
`eventually_linearIndependent_of_gram_tendsto_id`.

Both are used in the MPDO paper arXiv:1606.00608 and in the irreducible-form
MPS paper arXiv:1708.00029.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace
open Filter

namespace Matrix

/--
**Generalized Gram-matrix criterion**: eventual linear independence from
Gram-matrix convergence to any matrix with nonzero determinant.

If the Gram matrix entries converge `⟪v i N, v j N⟫_ℂ → L i j` as `N → ∞`
and `L.det ≠ 0`, then for `N` large enough the Gram matrix is invertible and
the vectors `{v i N}` are linearly independent.
-/
theorem eventually_linearIndependent_of_gram_tendsto_nondegenerate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : ι → ℕ → V) (L : Matrix ι ι ℂ) (hL : L.det ≠ 0)
    (h : ∀ i j, Tendsto (fun N => ⟪v i N, v j N⟫_ℂ) atTop (nhds (L i j))) :
    ∀ᶠ N in atTop, LinearIndependent ℂ (fun i => v i N) := by
  let G : ℕ → Matrix ι ι ℂ := fun N => Matrix.gram ℂ fun i => v i N
  have hG : Tendsto G atTop (nhds L) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      simpa [G] using h i j
  have hdet : Tendsto (fun N => (G N).det) atTop (nhds L.det) :=
    ((continuous_id.matrix_det).tendsto L).comp hG
  have hdet_ne : ∀ᶠ N in atTop, (G N).det ≠ 0 := hdet.eventually_ne hL
  exact hdet_ne.mono fun N hN =>
    (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ) (v := fun i => v i N)).mp hN

/--
**Convergence form of the eventual-independence criterion**, the limit form in
which Lemma Lem1 of arXiv:1606.00608 / arXiv:1708.00029 is applied: eventual
linear independence from Gram-matrix convergence to the identity.

Special case of `eventually_linearIndependent_of_gram_tendsto_nondegenerate`
where the limit matrix is the identity. For a finite family of vectors
`v i N` in a complex inner product space, if `⟪v i N, v j N⟫_ℂ → δ_{ij}`,
then for `N` large enough the vectors are linearly independent.

The source Lem1 (arXiv:1708.00029, labels Lem1/Lem1t) is the uniform-ε statement:
given g, a single ε > 0 makes any g vectors with |⟪wᵢ, wⱼ⟫| ≤ ε (for i ≠ j)
and |⟪wᵢ, wᵢ⟫| ≥ 1 − ε linearly independent for every m ≥ g. This declaration
is the convergence corollary in which that lemma is used, not the uniform-ε
statement itself.
-/
theorem eventually_linearIndependent_of_gram_tendsto_id
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : ι → ℕ → V)
    (h : ∀ i j, Tendsto (fun N => ⟪v i N, v j N⟫_ℂ) atTop
             (nhds (if i = j then (1 : ℂ) else 0))) :
    ∀ᶠ N in atTop, LinearIndependent ℂ (fun i => v i N) := by
  cases nonempty_fintype ι
  exact eventually_linearIndependent_of_gram_tendsto_nondegenerate v 1
    (by simp) (fun i j => by simpa [Matrix.one_apply] using h i j)

end Matrix
