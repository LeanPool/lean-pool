/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Theorems.UniformConeLocalProperties
public import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
public import LeanPool.TopologyByExample.Theorems.HewittBaseCondensation

/-!
# The Hewitt base condensation over the uniform cone of Bernstein's connected set

Applying `TopologyByExample.HewittBaseCondensation` to the uniform-height cone
`TopologyByExample.UniformCone TopologyByExample.BernsteinPlane.carrier` over Bernstein's
connected set produces a ZFC example of a nontrivial regular Hausdorff, strongly connected,
path-connected (hence arc-connected), locally connected, countably metacompact space that is not
locally path connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- The Hewitt base condensation over the uniform-height cone of Bernstein's connected set. -/
abbrev HewittCondensedBernsteinCone : Type :=
  HewittBaseCondensation (UniformCone BernsteinPlane.carrier)

namespace HewittCondensedBernsteinCone

/-- `HewittCondensedBernsteinCone` is nonempty. -/
theorem nonempty : Nonempty HewittCondensedBernsteinCone := inferInstance

/-- `HewittCondensedBernsteinCone` is nontrivial. -/
theorem nontrivial : Nontrivial HewittCondensedBernsteinCone := inferInstance

/-- `HewittCondensedBernsteinCone` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton HewittCondensedBernsteinCone :=
  HewittBaseCondensation.not_subsingleton

/-- `HewittCondensedBernsteinCone` is regular. -/
theorem regularSpace : RegularSpace HewittCondensedBernsteinCone :=
  HewittBaseCondensation.regularSpace

/-- `HewittCondensedBernsteinCone` is Hausdorff. -/
theorem t2Space : T2Space HewittCondensedBernsteinCone :=
  HewittBaseCondensation.t2Space

/-- `HewittCondensedBernsteinCone` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace HewittCondensedBernsteinCone :=
  inferInstance

/-- `HewittCondensedBernsteinCone` is path preconnected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace HewittCondensedBernsteinCone :=
  inferInstance

/-- `HewittCondensedBernsteinCone` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace HewittCondensedBernsteinCone :=
  HewittBaseCondensation.arcConnectedSpace

/-- `HewittCondensedBernsteinCone` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace HewittCondensedBernsteinCone := by
  let _ := BernsteinPlane.locallyConnectedSpace
  let _ := UniformCone.locallyConnectedSpace (X := BernsteinPlane.carrier)
  exact HewittBaseCondensation.locallyConnectedSpace

/-- `HewittCondensedBernsteinCone` is not locally path connected. -/
theorem not_locallyPathConnectedSpace :
    ¬LocallyPathConnectedSpace HewittCondensedBernsteinCone := by
  refine HewittBaseCondensation.not_locallyPathConnectedSpace_of_not fun hcone ↦ ?_
  let _ := hcone
  let _ : LocallyPathConnectedSpace BernsteinPlane.carrier :=
    UniformCone.locallyPathConnectedSpace_of
  let _ : PathPreconnectedSpace BernsteinPlane.carrier :=
    pathPreconnectedSpace_of_locallyPathConnectedSpace
  obtain ⟨x, hx, hxA⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 0)
  obtain ⟨y, hy, hyA⟩ := BernsteinPlane.meets (BernsteinPlane.vertical 1)
  have he : x = y := congrArg Subtype.val
    (BernsteinPlane.totally_path_disconnected.eq_of_joined ⟨x, hxA⟩ ⟨y, hyA⟩
      (PathPreconnectedSpace.joined _ _))
  have hx0 : x.1 = 0 := hx
  have hy1 : y.1 = 1 := hy
  rw [he, hy1] at hx0
  norm_num at hx0

/-- `HewittCondensedBernsteinCone` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace HewittCondensedBernsteinCone := by
  let _ : CountablyMetacompactSpace (UniformCone BernsteinPlane.carrier) :=
    UniformCone.countablyMetacompactSpace
  exact HewittBaseCondensation.countablyMetacompactSpace

end HewittCondensedBernsteinCone

end TopologyByExample
