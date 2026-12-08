/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/Inequalities.lean, used under the Apache License 2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.PercolationEvents

/-!
# Correlation inequalities for Bernoulli bond percolation

Throughout, `G : SimpleGraph V` is an arbitrary simple graph, `p : unitInterval`, and `μ =
bondPercolation G p = setBer(G.edgeSet, p)` is Bernoulli bond percolation on `G`
(`bondPercolation`), a product measure on `BondConfig V = Set (Sym2 V)` under which edges of `G` are
open independently with probability `p` and non-edges are a.s. closed. Increasing events are
Mathlib's `IsUpperSet`; local events, pivotality and disjoint occurrence are those of
`PercolationEvents`.

## Contents

* The Harris–FKG inequality `P_p(A) P_p(B) ≤ P_p(A ∩ B)` for increasing measurable events
  (`harrisFkg`), proved in `InequalitiesProofs.lean`.

## Design choices

* Configurations carry the (a.s. closed) non-edge coordinates of `Sym2 V`. Harris–FKG and
  BK/Reimer are insensitive to this (they hold for any product of Bernoulli measures, degenerate
  ones included).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation

open MeasureTheory LatticeModels
open scoped LatticeModels

variable {V : Type*}

/-! ### Harris–FKG -/

/-- **Harris–FKG inequality for events** (Harris, *Proc. Camb. Phil. Soc.* 56
(1960), Lemma; Fortuin–Kasteleyn–Ginibre, *Comm. Math. Phys.* 22 (1971); Grimmett,
*Percolation* (1999), Thm. 2.4). Under Bernoulli bond percolation `P_p` on any graph `G`,
increasing measurable events are positively correlated: `P_p(A) P_p(B) ≤ P_p(A ∩ B)`. [cite:
GrimmettPercolation1999, Thm. 2.4] [cite: HarrisPCPS1960, Lemma] [cite:
FortuinKasteleynGinibreCMP1971] -/
def harrisFkg : Prop :=
  ∀ (G : SimpleGraph V) (p : unitInterval) {A B : Set (BondConfig V)} (_hA : IsUpperSet A) (_hB
      : IsUpperSet B) (_hAm : MeasurableSet A) (_hBm : MeasurableSet B),
    (bondPercolation G p).real A * (bondPercolation G p).real B ≤
      (bondPercolation G p).real (A ∩ B)

/-! ### Russo's formula -/

end AhlbergHoffman.Strict.Percolation
