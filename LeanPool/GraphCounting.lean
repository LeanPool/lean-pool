/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/

module

public import LeanPool.GraphCounting.Spectral
public import LeanPool.GraphCounting.RoughPart
public import LeanPool.GraphCounting.Factorization
public import LeanPool.GraphCounting.Bridge
public import LeanPool.GraphCounting.GraphCount
public import LeanPool.GraphCounting.CycleType
public import LeanPool.GraphCounting.Algorithm
public import LeanPool.GraphCounting.DP
public import LeanPool.GraphCounting.Primes
public import LeanPool.GraphCounting.Modular
public import LeanPool.GraphCounting.Runtime
public import LeanPool.GraphCounting.Rankin
public import LeanPool.GraphCounting.Asymptotic

/-!
# Counting unlabeled graphs below the partition barrier

Source: url:https://danil179.github.io/GraphCounting/
Authors: danil179
Status: verified
Main declarations: `GraphProof.numGraphs_fin_eq_sum_partitions`,
  `GraphProof.AlgParams.crt_correct_of_crtPrimes`, `GraphProof.totalBitCost_r2`,
  `GraphProof.spaceBits_r2`, `GraphProof.psi_polylog_upper`
Tags: graph-enumeration, polya-enumeration, algorithm-complexity, smooth-numbers
MSC: 05C30, 05A15, 68W40, 11N25
-/
/-!
## Mathematical overview

The number `g_n` of simple graphs on `n` unlabeled vertices (OEIS A000088) is classically
computed from the Redfield–Pólya formula `g_n = ∑_{λ ⊢ n} 2^{c(λ)} / z_λ`, a sum over all
`p(n)` partitions of `n`. This development formalizes a dynamic program that groups partial
configurations by their boundary state.

- `Spectral`: the edge-orbit exponent is a sum of squares of divisor counts,
  `2 c(λ) = ∑_d φ(d) D_d² − D_1 + D_2`.
- `RoughPart`, `Factorization`, `Algorithm`: grouping cycle lengths by their `Y`-rough part
  decouples the squares for divisors above `A`, and the decoupled nested sum equals `n! · g_n`.
- `Bridge`, `GraphCount`, `CycleType`: the Redfield–Pólya formula, derived from Mathlib's
  `SimpleGraph` isomorphism classes.
- `DP`, `Primes`, `Modular`: for every prime `q > n`, the modular DP value equals `n! · g_n`
  modulo `q`. The residues at the primes in `(n, 2n³+3]` uniquely determine `n! · g_n` below
  their product.
- `Runtime`, `Rankin`, `Asymptotic`: the modeled bit cost `totalBitCost` and storage `spaceBits`
  satisfy `log(totalBitCost) ≤ 25 √n / log n` and `log(spaceBits) ≤ 3 √n / log n` for large `n`,
  using Rankin's smooth-number estimate.

Imported from <https://github.com/danil179/GraphCounting> (commit
`5ea1c401356856b13e14e1dbeb9d4240126af375`, Lean/Mathlib v4.38.0-rc1) and ported to Lean
Pool's v4.36.0.
-/
