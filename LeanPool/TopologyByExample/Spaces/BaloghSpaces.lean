/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BaloghDiagonal
public import LeanPool.TopologyByExample.Spaces.BaloghLayers
public import LeanPool.TopologyByExample.Theorems.CompleteArcSpace
public import LeanPool.TopologyByExample.Theorems.CompleteBernsteinSpace
public import LeanPool.TopologyByExample.Theorems.KnasterDowkerBouquet

/-!
# Balogh's Dowker space and three connected spaces over it

The diagonal transformation is chosen from its existence theorem. Its layered space
and its complete arc, complete Bernstein and Knaster–Kuratowski constructions all contain
a closed copy of the same space failing countable metacompactness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample.Balogh

/-- Balogh's continuum-sized layered Dowker space. -/
abbrev Space := Layers exists_diagonal.choose

/-- The complete arc space with Balogh's space as its vertex set. -/
abbrev Arcs := CompleteArcSpace Space

/-- The complete Bernstein space with Balogh's space as its vertex set. -/
abbrev Bernstein := CompleteBernsteinSpace Space

/-- The Knaster–Kuratowski bouquet indexed by Balogh's space. -/
abbrev Bouquet := KnasterDowkerBouquet Space

/-- Some countable open cover of Balogh's space has no point-finite open refinement. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace Space :=
  not_countablyMetacompactSpace_of_diagonal _ exists_diagonal.choose_spec

/-- The closed vertex space obstructs countable metacompactness of the arc space. -/
theorem not_countablyMetacompactArcs : ¬CountablyMetacompactSpace Arcs :=
  CompleteArcSpace.not_countablyMetacompactSpace_of_not not_countablyMetacompactSpace

/-- The closed vertex space obstructs countable metacompactness of the Bernstein space. -/
theorem not_countablyMetacompactBernstein : ¬CountablyMetacompactSpace Bernstein :=
  CompleteBernsteinSpace.not_countablyMetacompactSpace_of_not not_countablyMetacompactSpace

/-- The closed subspace of feet obstructs countable metacompactness of the bouquet. -/
theorem not_countablyMetacompactBouquet : ¬CountablyMetacompactSpace Bouquet :=
  KnasterDowkerBouquet.not_countablyMetacompactSpace_of_not not_countablyMetacompactSpace

end TopologyByExample.Balogh
