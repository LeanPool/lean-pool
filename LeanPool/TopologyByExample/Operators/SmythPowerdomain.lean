/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Basic
public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Countable
public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Rat
public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Scott
public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Sober

/-!
# The Smyth powerdomain (upper Vietoris hyperspace)

Aggregator module re-exporting `TopologyByExample.SmythPowerdomain` and its transfer theorems
(`t0Space`, `secondCountableTopology`, `soberSpace`, `scottTopologySpace`) together with the
rational counterexample theorems (`rat_not_coreCompactSpace`, `rat_not_baireSpace`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.SmythPowerdomain

/-- `SmythPowerdomain ℚ` is not core-compact. -/
theorem rat_not_coreCompactSpace : ¬ CoreCompactSpace (SmythPowerdomain ℚ) :=
  not_coreCompactSpace

/-- `SmythPowerdomain ℚ` is not a Baire space. -/
theorem rat_not_baireSpace : ¬ BaireSpace (SmythPowerdomain ℚ) :=
  not_baireSpace

end TopologyByExample.SmythPowerdomain
