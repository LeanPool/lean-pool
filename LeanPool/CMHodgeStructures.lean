/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.CMHodgeStructures.ExteriorSignReduction
public import LeanPool.CMHodgeStructures.GaloisCMType
public import LeanPool.CMHodgeStructures.Pohlmann

/-!
# Hodge structures of CM type and Pohlmann's criterion

Source: url:https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/032.md
Authors: OpenAI, Michel Hua
Status: verified
Main declarations: `LeanPool.CMHodgeStructures.CMDecomposition.span_rational_exteriorPureSubspace`,
  `LeanPool.CMHodgeStructures.CMDecomposition.rational_mem_exteriorPureSubspace_iff`,
  `LeanPool.CMHodgeStructures.CMDecomposition.rational_exterior_hodge_oddSwitchChain`,
  `LeanPool.CMHodgeStructures.CMCoefficientField.exists_polarized_hodgeStructure`
Tags: hodge-structures, complex-multiplication, exterior-powers, galois-descent
MSC: 14C30, 14K22, 11G15
-/

/-!
# The statements

`WeightOneHodgeStructure U` is a rational Hodge structure of weight one on a finite-dimensional
rational vector space `U`, in any universe: a splitting of `ℂ ⊗[ℚ] U` into two complex subspaces
exchanged by conjugation. A `CMDecomposition` writes `U` as a finite internal direct sum of
Hodge substructures, each of rank one over a CM number field acting by Hodge endomorphisms. The
fields may differ from one summand to another, and there may be no summand (then `U` is zero).

The complex embeddings of the fields give a basis of `ℂ ⊗[ℚ] U`, hence a basis of monomials of
the complexified exterior powers. The Galois group of a common Galois CM field `K ⊆ ℂ` permutes
the monomials. A monomial is balanced at `g` when its conjugate by `g` has as many holomorphic
factors as antiholomorphic ones. For every natural number `p` the project proves:

* `CMDecomposition.rational_mem_exteriorPureSubspace_iff`: a rational vector of `⋀^(2p) U` is of
  type `(p, p)` if and only if its monomials are balanced at every element of the Galois group;
* `CMDecomposition.span_rational_exteriorPureSubspace`: the complex span of the rational vectors
  of type `(p, p)` is the span of the monomials balanced at every element of the Galois group;
* `CMDecomposition.rational_exterior_hodge_oddSwitchChain`: for such a monomial, the `p` sign
  functions of the first half and the negatives of those of the second half are joined by a
  finite chain of moves, each replacing two odd sign functions `v₁, v₂` by two odd ones
  `v₃, v₄` with `v₁ + v₂ = v₃ + v₄`;
* `CMCoefficientField.exists_polarized_hodgeStructure`: every odd sign function on the Galois
  group of a Galois CM field `K` is the CM type of a polarized Hodge structure of weight one on
  `K`.

# What is not covered

This is linear algebra and Galois theory. There are no abelian varieties, no cohomology and no
algebraic cycles here. The source uses these statements in a proof that the rational Hodge classes
of a CM abelian variety are algebraic; that theorem is not part of this project.

# Sources

OpenAI, *The rational Hodge conjecture for CM abelian varieties* (6 October 2026), Section 2, in
openai/math at `0364b3e06d1c3b91010358658966a9ae79491f15`. Pohlmann proves the criterion
for simple CM abelian varieties in [Theorem 1 of *Algebraic cycles on abelian varieties of
complex multiplication type*](https://doi.org/10.2307/1970570). Gao and Ullmo state the
general CM abelian variety version in [Theorem 3.1](https://doi.org/10.1017/S1474748025101291).
The results here formulate the criterion for abstract rational weight-one Hodge structures.

Twenty-four files are OpenAI's (Apache-2.0), at the same commit in
`lean/OAI/AlgebraicGeometry/ComplexMultiplication/`, ported from Lean 4.34.1 to Lean 4.36.0. The
`OAI` namespaces and the one namespace per file are merged into `LeanPool.CMHodgeStructures`. One
proof that assigned its goal with a metaprogram is replaced by an ordinary one, through
`fieldSmul`, `fieldConjugate` and `permutationFactor`. `Pohlmann.lean` is new: the source proves
only that a rational vector of type `(p, p)` has balanced monomials.
-/
