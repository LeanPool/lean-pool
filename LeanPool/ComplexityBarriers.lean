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

Source: doi:10.1145/375827.375835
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

This project formalizes three self-contained tracks from
`chainsyncstore/lean4-complexity-adjudicator` (`ProofComplexity`, `CircuitLowerBounds`,
and `MetaBarriers`):

- `ProofComplexity`: Soundness of Resolution, Reverse Unit Propagation (RUP), and
  Extended Resolution (OR/XOR extension rules); unsatisfiability of the Pigeonhole Principle
  $\mathrm{PHP}_n^{n+1}$ and a derived-clause (non-axiom) $\Omega(n)$ Resolution width
  lower bound; and the Ben-Sasson–Wigderson tree-like Resolution size–width tradeoff.
- `CircuitLowerBounds`: Exact 50%-error orthogonality against $n$-bit Parity for
  $\pm 1$-valued real sums whose terms each omit at least one coordinate $< n$, together
  with self-contained companion Shannon counting and $2^{n-1}$ Parity DNF bounds (note that
  Lean Pool already contains a Parity DNF lower bound in `LeanPool.CircuitComplexity`).
- `MetaBarriers`: Finite acceptance-rate Natural Proofs impossibility (`LargeProperty`,
  `UsefulAgainst`, `IsPRFAgainst`), Baker–Gill–Solovay oracle relativization over adaptive
  `OracleTree`s (single-query collapse for a fixed verifier and injective encoding, plus
  diagonalization separation against countable polynomial-depth trees), the separate
  multilinear interpolation lemma `mle_eq_on_cube_prefix`, and a finite-alphabet transcript
  counting collision (`p ^ q < 2 ^ (2 ^ n)`).
-/
