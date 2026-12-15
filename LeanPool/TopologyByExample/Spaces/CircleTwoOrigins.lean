/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins

/-!
# The circle with two origins

The circle with two origins is the circle with the point `1` replaced by two points: the space
`TopologyByExample.WithOrigins Circle 1 Bool`. It is T₁, compact, second countable, path connected,
locally path connected and a Baire space, but not semiregular, since any neighbourhood of one
origin meets any neighbourhood of the other; and it is not strongly connected. It is the
one-point compactification of the line with two origins.

## Main statements

* `TopologyByExample.CircleTwoOrigins.t1Space`, `.compactSpace`, `.secondCountableTopology`,
  `.pathPreconnectedSpace`, `.locallyPathConnectedSpace`, `.baireSpace`, `.not_semiregularSpace`,
  `.not_stronglyConnectedSpace`: its values.
* `TopologyByExample.CircleTwoOrigins.nonempty_homeomorph_onePoint`: it is the one-point
  compactification of the line with two origins.

## Tags

circle with two origins, non-Hausdorff manifold, one-point compactification

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped OnePoint

namespace TopologyByExample

/-- The *circle with two origins*: the circle with the point `1` replaced by two points. -/
abbrev CircleTwoOrigins : Type :=
  WithOrigins Circle 1 Bool

namespace CircleTwoOrigins

open WithOrigins

instance : (𝓝[≠] (1 : Circle)).NeBot :=
  have := Circle.nontrivial
  inferInstance

/-- The circle with two origins is T₁. -/
theorem t1Space : T1Space CircleTwoOrigins :=
  inferInstance

/-- The circle with two origins is compact. -/
theorem compactSpace : CompactSpace CircleTwoOrigins :=
  WithOrigins.compactSpace

/-- The circle with two origins is second countable. -/
theorem secondCountableTopology : SecondCountableTopology CircleTwoOrigins :=
  WithOrigins.secondCountableTopology

/-- The circle with two origins is path connected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace CircleTwoOrigins :=
  have := Circle.nontrivial
  WithOrigins.pathPreconnectedSpace

/-- The circle with two origins is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace CircleTwoOrigins :=
  have := Circle.locallyPathConnectedSpace
  inferInstance

/-- The circle with two origins is a Baire space. -/
theorem baireSpace : BaireSpace CircleTwoOrigins :=
  WithOrigins.baireSpace

/-- The circle with two origins is not semiregular. -/
theorem not_semiregularSpace : ¬SemiregularSpace CircleTwoOrigins :=
  WithOrigins.not_semiregularSpace

/-- Any neighbourhood of one origin meets any neighbourhood of the other. -/
theorem inter_nonempty_of_mem_nhds {U V : Set CircleTwoOrigins} (hU : U ∈ 𝓝 (origin false))
    (hV : V ∈ 𝓝 (origin true)) : (U ∩ V).Nonempty :=
  let ⟨_, _, h⟩ := exists_mk_mem_inter hU hV
  ⟨_, h⟩

/-- The circle with two origins is the one-point compactification of the line with two
origins. -/
theorem nonempty_homeomorph_onePoint :
    Nonempty (OnePoint (LineWithOrigins Bool) ≃ₜ CircleTwoOrigins) := by
  obtain ⟨e⟩ := Circle.nonempty_onePoint_real_homeomorph
  let r : Circle ≃ₜ Circle := Homeomorph.mulLeft (e ((0 : ℝ) : OnePoint ℝ))⁻¹
  exact ⟨onePointHomeomorph.trans (WithOrigins.congr (e.trans r) (by simp [r]))⟩

/-- The circle with two origins is not strongly connected: the real part of the projection to the
circle is a nonconstant continuous real function. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace CircleTwoOrigins := by
  intro ⟨h⟩
  have := h ⟨fun q ↦ ((proj q : Circle) : ℂ).re, by fun_prop⟩ (mk 1 false) (mk (-1) false)
  norm_num at this

end CircleTwoOrigins

end TopologyByExample
