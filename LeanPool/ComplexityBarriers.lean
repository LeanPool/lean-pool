/-
Copyright (c) 2026 Chaos EMB. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chaos EMB
-/
module

public import LeanPool.ComplexityBarriers.ProofComplexity
public import LeanPool.ComplexityBarriers.CircuitLowerBounds
public import LeanPool.ComplexityBarriers.MetaBarriers

/-!
# Proof Complexity, Polynomial Orthogonality, and Complexity Meta-Barriers

Source: doi:10.1145/382780.382782
Authors: Chaos EMB
Status: verified
Main declarations: `ComplexityBarriers.ProofComplexity.pnp_10d_er_proof_soundness`,
  `ComplexityBarriers.ProofComplexity.pnp_11b_php_resolution_width_lower_bound`,
  `ComplexityBarriers.ProofComplexity.pnp_12a_bsw_treelike_size_width`,
  `ComplexityBarriers.CircuitLowerBounds.pnp_14a_subdegree_boolean_disagreement_half`,
  `ComplexityBarriers.MetaBarriers.pnp_16a_natural_proofs_prf_barrier`,
  `ComplexityBarriers.MetaBarriers.pnp_17b_bgs_oracle_separation`,
  `ComplexityBarriers.MetaBarriers.pnp_18a_algebrization_low_degree_obstruction`
Tags: proof-complexity, complexity-theory, resolution, lower-bounds, barriers
MSC: 68Q15, 03F20, 68Q06
-/

@[expose] public section

/-!
## Mathematical overview

This project formalizes three self-contained tracks of classical unconditional results in
proof complexity, Boolean polynomial lower bounds, and complexity-theoretic meta-barriers:

- `ProofComplexity`: Soundness of Resolution, Reverse Unit Propagation (RUP), and
  Extended Resolution (OR/XOR extension rules); unsatisfiability of the Pigeonhole Principle
  $\mathrm{PHP}_n^{n+1}$ and its $\Omega(n)$ Resolution width lower bound; and the
  Ben-Sasson–Wigderson tree-like Resolution size–width tradeoff.
- `CircuitLowerBounds`: Exact 50%-error orthogonality of degree-$< n$ real polynomials
  against $n$-bit Parity over $\{0,1\}^n$, together with Shannon counting and $2^{n-1}$
  Parity DNF lower bounds.
- `MetaBarriers`: The Razborov–Rudich Natural Proofs pseudorandom-function barrier,
  the Baker–Gill–Solovay oracle relativization barrier (stratified collapse and
  diagonalization separation against countable polynomial-depth oracle trees), and the
  Aaronson–Wigderson multilinear extension and finite-alphabet algebrization obstruction.
-/
