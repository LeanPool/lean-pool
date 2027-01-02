/-
Copyright (c) 2026 Wen Yang, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wen Yang, Michel Hua
-/

module

public import LeanPool.JorgensenInequality.Criterion

/-!
# Jørgensen's inequality for discrete subgroups of SL(2, C)

Source: url:https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/DiscreteGroups/Jorgensen/JorgensenInequality.lean
Authors: Wen Yang, Michel Hua
Status: verified
Main declarations: `LeanPool.JorgensenInequality.one_le_defect`,
  `LeanPool.JorgensenInequality.shimizu`, `LeanPool.JorgensenInequality.defect_modular`,
  `LeanPool.JorgensenInequality.discreteTopology_iff_closure_pair`
Tags: kleinian-groups, discrete-groups, mobius-transformations, hyperbolic-geometry
MSC: 30F40, 20H10, 22E40
-/

/-!
## Overview

Let `A` and `B` be two elements of a discrete subgroup of `SL(2, ℂ)`, such that no set of one or
two points of the Riemann sphere is stable under both. Jørgensen's inequality (1976) says that

  `|tr² A - 4| + |tr [A, B] - 2| ≥ 1`.

* `LeanPool.JorgensenInequality.Iteration`: the iteration `Bₙ₊₁ = Bₙ A Bₙ⁻¹`, the recurrences
  satisfied by its coefficients, and its convergence when the left-hand side is less than one.
* `LeanPool.JorgensenInequality.Inequality`: the inequality (`one_le_defect`), Shimizu's lemma on
  the discrete groups which contain `z ↦ z + 1` (`shimizu`), and the equality case of the modular
  group (`defect_modular`).
* `LeanPool.JorgensenInequality.Criterion`: Jørgensen's criterion. A subgroup of `SL(2, ℂ)` without
  invariant set of one or two points on the sphere is discrete if and only if all its subgroups
  with two generators are discrete (`discreteTopology_iff_closure_pair`).

The hypothesis on `A` and `B` is weaker than the usual one, that `A` and `B` generate a
non-elementary group. Mathlib supplies the action of `GL(2, ℂ)` on `OnePoint ℂ`.

The iteration and its limits are adapted from Wen Yang's *Low-dimensional topology and geometry in
Lean*, with the author's agreement. That library proves the inequality both for determinant-one
complex matrices and for Möbius transformations. This port uses Mathlib's matrix groups and
projective-line action directly. Its hypothesis excludes invariant sets of one or two boundary
points. Tau Ceti proves real Fuchsian versions of the inequality and Shimizu's lemma.

References: T. Jørgensen, *On discrete groups of Möbius transformations*, Amer. J. Math. 98 (1976),
739–749; H. Shimizu, *On discontinuous groups operating on the product of the upper half planes*,
Ann. of Math. 77 (1963), 33–71; A. F. Beardon, *The Geometry of Discrete Groups*, Springer, 1983,
§ 5.4.
-/
