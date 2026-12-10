/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NonUrysohn
public import LeanPool.TopologyByExample.Theorems.CountableT1Metacompact
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet

/-!
# The Knaster–Kuratowski bouquet over the countable non-Urysohn space

Applying `KnasterDowkerBouquet` to the countable Hausdorff non-Urysohn space `NonUrysohn` yields a
ZFC example of a Hausdorff, countably metacompact space with a dispersion point that is neither
Urysohn, strongly connected, nor locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Knaster–Kuratowski bouquet over `NonUrysohn`. -/
abbrev KnasterNonUrysohnBouquet : Type := KnasterDowkerBouquet NonUrysohn

namespace KnasterNonUrysohnBouquet

private theorem nonempty_base : Nonempty NonUrysohn := ⟨NonUrysohn.pole false⟩

/-- `KnasterNonUrysohnBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterNonUrysohnBouquet := inferInstance

/-- `KnasterNonUrysohnBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterNonUrysohnBouquet :=
  have := nonempty_base
  inferInstance

/-- `KnasterNonUrysohnBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterNonUrysohnBouquet := inferInstance

/-- `KnasterNonUrysohnBouquet` is not Urysohn (`T25Space`). -/
theorem not_t25Space : ¬T25Space KnasterNonUrysohnBouquet :=
  KnasterDowkerBouquet.not_t25Space_of_not NonUrysohn.not_t25Space

/-- `KnasterNonUrysohnBouquet` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace KnasterNonUrysohnBouquet := by
  have : MetacompactSpace NonUrysohn := metacompactSpace_of_countable_of_t1Space
  exact inferInstance

/-- `KnasterNonUrysohnBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterNonUrysohnBouquet := inferInstance

/-- `KnasterNonUrysohnBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterNonUrysohnBouquet :=
  have := nonempty_base
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterNonUrysohnBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterNonUrysohnBouquet :=
  have := nonempty_base
  KnasterDowkerBouquet.not_locallyConnectedSpace

end KnasterNonUrysohnBouquet

end TopologyByExample
