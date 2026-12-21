/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Main

/-!
# Ordinary Chowla correlations of all orders

Source: url:https://github.com/Vlado-V/ordinary-chowla/tree/843dda52c32d74b2e6d7ad7901c478af935a7d9c
Authors: Vlado Vojdanovski
Status: verified
Main declarations: `OrdinaryChowla.shifts`, `OrdinaryChowla.patternsInProgression`,
  `OrdinaryChowla.affineRealCutoff`, `OrdinaryChowla.localCriterionReal`,
  `OrdinaryChowla.localUniformityReal`
Tags: number-theory, liouville-function, moebius-function, chowla-conjecture, gowers-norms
MSC: 11N37, 11N32, 11B30
-/

/-!
## Statement and scope

For the Liouville function `λ` and a fixed nonempty finite set `S` of natural numbers,
the sum of `∏ h ∈ S, λ(n + h)` over `1 ≤ n ≤ N` is `o(N)`. The limit is through all
positive integer cutoffs, with no logarithmic weight. A shift of zero is allowed.
`OrdinaryChowla.indexedShifts` gives the equivalent statement for an injective family
`Fin k → ℕ`. Both `OrdinaryChowla.signedShifts` and the relative sign-pattern
density allow negative shifts. The affine theorem uses real cutoffs. It requires
at least one main form, positive slopes and pairwise distinct rational roots
among the main forms. The additional even Möbius powers may use repeated forms.
These results give no rate of convergence and make no assertion about
higher-degree irreducible polynomials.

The source is Vlado Vojdanovski’s [Ordinary Chowla correlations of all orders](https://github.com/Vlado-V/ordinary-chowla/blob/843dda52c32d74b2e6d7ad7901c478af935a7d9c/paper/chowla.pdf).
The first three declarations cover Theorem 1 and its sign-pattern consequence.
The last two cover the equivalence of Theorem 2(i) and (ii) and the first
conclusion of Theorem A.1, with real starting scales and integer lengths.
For (ii) and (iii), `Chowla.realIntervalLocal_iff` reduces the local criterion
to integer scales. Then `Chowla.localUniformity_iff_paperMain` identifies it
with the affine statement. The sharper fixed-order implication in Theorem 2
is outside these claims.

## Reading the proof

* `Chowla.Law.correlation_eq_zero` proves vanishing along each ultrafilter of
  ordinary cutoffs. Recovery on prime progressions uses one observation whose
  sliding blocks belong to a finite dictionary. The logarithm of its size is
  small compared with the number of primes. `Chowla.Law.shifted_of_recovery_detection`
  passes from those limits to convergence along all cutoffs.
* `Chowla.Direct.exists_source` detects a large interval Gowers norm by correlation
  with a test from a finite family of rational nilmanifold models. The models and
  the observable nets are fixed before choosing the interval length. Polynomial
  orbits can still vary.
* `Chowla.Minimax.approximations` treats the small and large prime scales.
  It approximates weighted averages of tests on residue classes by elements
  of a scaled closed convex hull of global tests.
* `Chowla.Terminal.Descent.exclude` is the induction on dimension. In the graph
  case, `Chowla.Terminal.clean` either finds a common rational horizontal form
  or retains a graph of linked edges. `Chowla.PrimeTwist.Spectrum.projection`
  supplies the obstruction in the latter case. `Chowla.Horizontal.elimination`
  then reduces the dimension.
* `Chowla.shift_chowla` applies `Chowla.Minimax.ordinary_of_native`. It supplies
  `GRH.LFunction_ne_zero_of_half_lt_re` from `LeanPool.GeneralizedRiemannHypothesis.Main`
  to both `Chowla.Ladder.theta_of_grh` and `Chowla.Terminal.terminal_estimate`.
  This discharges the analytic hypothesis of the original Lean source.
* The local results use `OrdinaryChowla.intervalNorm`. Its denominator counts all
  ordered cubes contained in the interval, including those with repeated vertices.
  `OrdinaryChowla.intervalNorm_eq` identifies this expression with the block norm
  used in the proof.

## Sources and modifications

Vlado Vojdanovski directed the investigation and chose the sources and scope.
OpenAI Codex agents developed the argument, wrote the manuscript, adapted the
dependencies and formalized the proofs. This port updates the modules, imports and
proofs for Lean Pool. See `formalization.yaml` for the source relationships.

The `Progressions` directory adapts the part of OpenAI’s *Quasipolynomial Bounds
for Arithmetic Progressions* used for interval inversion and orbit estimates.
Copyright (c) 2026 OpenAI. The source is
<https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions>.

The `ErdosGRH.Bridge` modules adapt Rahil Banthia’s *grh-bridge-lean*,
copyright (c) 2026 Rahil Banthia. The contour argument allows a general regular
term. `PrimeTwist.Pole` and `PrimeTwist.TwistedEngine` treat a translated pole.
The source is
<https://github.com/anotb/grh-bridge-lean/tree/ab0e8163e21bc233c03754a61094256d8d1bb962>.

The proof uses `GRH.entireL`, its analyticity and the von Mangoldt series identity
directly from Lean Pool. The definition of `regularL` and the growth estimates
include adaptations of *grh-lean*, copyright (c) 2026 Anthropic, PBC,
a rewriting of Levent Alpöge’s Lean proof. That work in turn credits the Mathlib
authors for the estimates adapted from `Mathlib.NumberTheory.LSeries.SumCoeff`,
`Mathlib.NumberTheory.LSeries.PrimesInAP` and
`Mathlib.NumberTheory.LSeries.DirichletContinuation`.
These contributions are licensed under the Apache License, Version 2.0.
The [upstream notice](https://github.com/Vlado-V/ordinary-chowla/blob/843dda52c32d74b2e6d7ad7901c478af935a7d9c/ErdosGRH/NOTICE)
identifies the individual adaptations.
-/
