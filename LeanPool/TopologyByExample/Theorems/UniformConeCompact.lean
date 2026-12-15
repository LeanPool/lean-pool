/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformConeProduct
public import LeanPool.TopologyByExample.Theorems.UniformConeLocalProperties
public import LeanPool.TopologyByExample.Theorems.PerfectlyNormalCompact
public import LeanPool.TopologyByExample.Operators.Product

/-!
# Compact perfectly normal uniform cones

The registered uniform cone uses the bounded height interval `(0, 1]`.
Its existing continuous cylinder collapse gives compactness and perfect
normality. Local connectedness is reflected by the open positive cylinder.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A second-countable compact second factor preserves compact perfect normality. -/
theorem perfectlyNormalSpace_prod_of_secondCountable_right
    [CompactSpace X] [T2Space X] [PerfectlyNormalSpace X]
    [CompactSpace Y] [T2Space Y] [PerfectlyNormalSpace Y] [SecondCountableTopology Y] :
    PerfectlyNormalSpace (X × Y) := by
  let : PerfectlyNormalSpace (Y × X) := SuslinCantorCone.perfectlyNormalSpace_prod
  exact (Homeomorph.prodComm X Y).isInducing.perfectlyNormalSpace

namespace UniformCone

omit [TopologicalSpace X] in
/-- A nonempty base gives distinct apex and height-one points. -/
theorem nontrivial [Nonempty X] : Nontrivial (UniformCone X) :=
  ⟨⟨apex, base (Classical.arbitrary X), (of_ne_apex _).symm⟩⟩

/-- The bounded uniform cone over a nonempty compact space is compact. -/
theorem compactSpace [Nonempty X] [CompactSpace X] : CompactSpace (UniformCone X) :=
  surjective_collapse.compactSpace continuous_collapse

/-- The bounded uniform cone over a nonempty compact perfectly normal Hausdorff
space is perfectly normal. -/
theorem perfectlyNormalSpace [Nonempty X] [CompactSpace X] [T2Space X]
    [PerfectlyNormalSpace X] : PerfectlyNormalSpace (UniformCone X) := by
  let : PerfectlyNormalSpace (X × unitInterval) :=
    perfectlyNormalSpace_prod_of_secondCountable_right
  exact SuslinCantorCone.perfectlyNormalSpace_image continuous_collapse surjective_collapse

/-- Local connectedness of the uniform cone forces local connectedness of its base. -/
theorem locallyConnectedSpace_of [LocallyConnectedSpace (UniformCone X)] :
    LocallyConnectedSpace X := by
  let : LocallyConnectedSpace (X × ConeHeight) := isOpenEmbedding_of.locallyConnectedSpace
  let : Nonempty ConeHeight := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  exact locallyConnectedSpace_of_prod_left (Y := ConeHeight)

/-- Metrizability of the cone passes to its embedded height-one copy. -/
theorem metrizableSpace_of [MetrizableSpace (UniformCone X)] : MetrizableSpace X :=
  isEmbedding_base.metrizableSpace

end UniformCone
end TopologyByExample
