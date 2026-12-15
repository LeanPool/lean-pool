/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
module

public import LeanPool.CircularArcChoosability.ChromaticNumber

/-!
# Circular-arc graphs are chromatic-choosable

Source: arxiv:2611.20947, url:https://github.com/koolkao/tao-circular-arc-lean/tree/9caa3a4b6f3a6573e2c131ed03342c025069d401
Authors: Ming-Chih Kao
Status: verified
Main declarations: `CircularArcChoosability.isKChoosable_of_colorable`,
  `CircularArcChoosability.tao_theorem_1_1`
Tags: graph-theory, list-colouring, choosability, circular-arc-graphs, combinatorial-nullstellensatz
MSC: 05C15
-/

/-!
## Mathematical overview

`CircularArcChoosability.isKChoosable_of_colorable` proves R. Tao's theorem (arXiv:2611.20947,
Theorem 1.1): a finite `k`-colourable circular-arc graph is `k`-choosable, so its list chromatic
number equals its chromatic number (the Prowse–Woodall conjecture, MathOverflow 456166).
`CircularArcChoosability.tao_theorem_1_1` restates it with arcs of `AddCircle 1`, Mathlib's
`SimpleGraph.chromaticNumber` and a list chromatic number defined from scratch.

`Coefficient` proves an equal-size case of Schauz's coefficient formula, `GraphPolynomial` the
graph-polynomial argument through Mathlib's combinatorial Nullstellensatz, `ArcExtension` the
extension of each arc to the next start of its colour class (encoded as a strict minimiser of
the forward distance), and `Main` assembles them.
-/
