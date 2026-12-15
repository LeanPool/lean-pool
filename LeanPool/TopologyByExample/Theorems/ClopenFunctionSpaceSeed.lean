/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenFunctionSpaceReflection
public import LeanPool.TopologyByExample.Theorems.ClopenTransversalSeedPorts

/-!
# Binary function spaces of the Cantor-transversal seed

The actual seed and the seed with its upper ports removed have countable discrete
Polish binary function spaces, through their surviving compact Cantor section.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample.ClopenTransversalSeed

open Conj5ThinSeed ClopenFunctionSpace

/-- Binary maps on the seed are exactly binary maps on its Cantor reflection. -/
def binaryMapHomeomorph : C(Space, Bool) ≃ₜ C(Horizontal, Bool) :=
  binaryFunctionHomeomorph ⟨projection, continuous_projection⟩
    ⟨sectionMap, continuous_sectionMap⟩ projection_sectionMap
    (fun f ↦ binary_factor f f.continuous)

/-- Binary maps on the seed with upper ports removed have the same reflection. -/
def puncturedBinaryMapHomeomorph : C(Punctured, Bool) ≃ₜ C(Horizontal, Bool) :=
  binaryFunctionHomeomorph
    ⟨fun x ↦ projection x.val, continuous_projection.comp continuous_subtype_val⟩
    ⟨puncturedSectionMap, continuous_puncturedSectionMap⟩ (fun _ ↦ rfl)
    (fun f ↦ punctured_binary_factor f f.continuous)

instance : DiscreteTopology C(Space, Bool) := by
  let : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let := discreteTopology_binary (K := Horizontal)
  exact binaryMapHomeomorph.isEmbedding.discreteTopology

instance : Countable C(Space, Bool) := by
  let : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let := countable_binary (K := Horizontal)
  exact binaryMapHomeomorph.injective.countable

instance : PolishSpace C(Space, Bool) := by infer_instance

instance : DiscreteTopology C(Punctured, Bool) := by
  let : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let := discreteTopology_binary (K := Horizontal)
  exact puncturedBinaryMapHomeomorph.isEmbedding.discreteTopology

instance : Countable C(Punctured, Bool) := by
  let : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let := countable_binary (K := Horizontal)
  exact puncturedBinaryMapHomeomorph.injective.countable

instance : PolishSpace C(Punctured, Bool) := by infer_instance

end TopologyByExample.ClopenTransversalSeed
