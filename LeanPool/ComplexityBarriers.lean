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

The three tracks adapt the MIT-licensed formalization from
`chainsyncstore/lean4-complexity-adjudicator`.

- `ProofComplexity` proves soundness of Resolution, Reverse Unit Propagation (RUP), and
  fresh-variable OR/XOR extensions. Every Resolution refutation of the pigeonhole principle
  for $n + 1$ pigeons and $n \ge 3$ holes contains a derived clause of width at least
  $\lfloor n/3 \rfloor + 1$. The size–width theorem is a leaf-count variant of
  Ben-Sasson–Wigderson (Theorem 3.3) for tree-like Resolution with weakening.
- `CircuitLowerBounds` proves exact agreement and disagreement counts with parity for
  $\pm 1$-valued real sums whose terms each omit at least one of the first $n$ coordinates. It also
  gives a Shannon counting bound for lists of constant, input, NOT, and AND gates, and
  companion parity DNF bounds for list formulas evaluated on `Nat → Bool`. The size bound
  reduces to the finite-input `CircuitComplexity.DNF.flip_complexity_lb`.
- `MetaBarriers` proves the finite acceptance-rate inequality behind the Natural Proofs
  argument, a single-query construction for a fixed verifier family and injective encoding,
  and oracle diagonalization for indexed decision trees of depth at most `n ^ k + k`.
  Multilinear interpolation and the finite-alphabet transcript collision are separate results.

The Boolean-cube Fourier background is in Linial–Mansour–Nisan (§2.1). The finite models
are motivated by Razborov–Rudich (§4), Baker–Gill–Solovay (Theorems 1 and 3), and
Aaronson–Wigderson (§2). The transcript collision is an application of finite pigeonhole.
-/

/-
The original MIT grant covers the adapted upstream files `lean/PvsNPProofComplexity.lean`,
`lean/PvsNPCircuitLowerBounds.lean`, and `lean/PvsNPBarriers.lean` at revision
`1d02fefc2868cc2a673107cfefd7d1a15411ebca` of `chainsyncstore/lean4-complexity-adjudicator`.

MIT License

Copyright (c) 2026 chainsyncstore

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
