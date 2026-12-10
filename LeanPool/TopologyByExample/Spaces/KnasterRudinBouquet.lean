/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
public import LeanPool.TopologyByExample.Theorems.PSpaces

/-!
# The Knaster–Kuratowski bouquet over Rudin's Dowker space

Applying `KnasterDowkerBouquet` to Rudin's Dowker space yields a ZFC example of a Hausdorff,
normal space with a dispersion point that is neither completely normal, countably metacompact,
strongly connected, nor locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Knaster–Kuratowski bouquet over Rudin's Dowker space. -/
abbrev KnasterRudinBouquet : Type := KnasterDowkerBouquet RudinDowker.Space

namespace KnasterRudinBouquet

/-- `KnasterRudinBouquet` is nonempty. -/
theorem nonempty : Nonempty KnasterRudinBouquet := inferInstance

/-- `KnasterRudinBouquet` is nontrivial. -/
theorem nontrivial : Nontrivial KnasterRudinBouquet := inferInstance

/-- `KnasterRudinBouquet` is Hausdorff. -/
theorem t2Space : T2Space KnasterRudinBouquet := inferInstance

/-- `KnasterRudinBouquet` is normal. -/
theorem normalSpace : NormalSpace KnasterRudinBouquet := inferInstance

/-- `KnasterRudinBouquet` is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace KnasterRudinBouquet :=
  KnasterDowkerBouquet.not_completelyNormalSpace_of_not RudinDowker.not_completelyNormalSpace

/-- `KnasterRudinBouquet` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace KnasterRudinBouquet := by
  refine KnasterDowkerBouquet.not_countablyMetacompactSpace_of_not fun h ↦ ?_
  let := h
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

/-- `KnasterRudinBouquet` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint KnasterRudinBouquet := by
  have : TotallySeparatedSpace RudinDowker.Space := PSpace.totallySeparatedSpace
  exact inferInstance

/-- `KnasterRudinBouquet` is not strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace KnasterRudinBouquet :=
  KnasterDowkerBouquet.not_stronglyConnectedSpace

/-- `KnasterRudinBouquet` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace KnasterRudinBouquet :=
  KnasterDowkerBouquet.not_locallyConnectedSpace

end KnasterRudinBouquet

end TopologyByExample
