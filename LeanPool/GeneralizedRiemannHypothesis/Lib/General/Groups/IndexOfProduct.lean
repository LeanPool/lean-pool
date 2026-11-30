/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.CM.Sigma.PadicSeriesDefs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.CuspKernel.BesselSchurBound
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Periods.DegreeOfT

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `index_pi_univ` adapts `Subgroup.index_pi` from `Mathlib/GroupTheory/Index.lean`.

/-! General lemmas of group theory (textbook or folklore).

This file: Index of a finite product of subgroups is the product of indices. -/

@[expose] public section

namespace GRH

lemma index_pi_univ {I G} [Fintype I] [∀ i, Group (G i)] H :
    (@Subgroup.pi I G _ .univ H).index = ∏ i, (H i).index :=
  (Nat.card_congr (QuotientGroup.leftRel_pi H ▸ Setoid.piQuotientEquiv _) ▸ Nat.card_pi :)

end GRH
