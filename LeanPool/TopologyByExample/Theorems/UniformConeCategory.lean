/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.Category
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Category and real functions on the uniform cone

Height is a nonconstant real function when the base is inhabited. An isolated
base point supplies an open interval spine, so the cone is not meagre in itself.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology
namespace TopologyByExample.UniformCone

variable {X : Type*} [TopologicalSpace X]

/-- Height distinguishes the apex from every height-one point. -/
theorem not_stronglyConnectedSpace [Nonempty X] : ¬StronglyConnectedSpace (UniformCone X) := by
  intro h
  let := h
  have he := StronglyConnectedSpace.apply_eq_apply
    (⟨height, continuous_height⟩ : C(UniformCone X, ℝ)) apex
    (base (Classical.arbitrary X))
  norm_num [height, apex, base, of] at he

/-- A spine over an isolated point is an open embedded copy of the positive interval. -/
theorem isOpenEmbedding_spine {x : X} (hx : IsOpen ({x} : Set X)) :
    IsOpenEmbedding (fun t : ConeHeight ↦ of (x, t)) := by
  have he : IsOpenEmbedding (Prod.mk x : ConeHeight → X × ConeHeight) := by
    refine ⟨isEmbedding_prodMkRight x, ?_⟩
    have hr : range (Prod.mk x : ConeHeight → X × ConeHeight) = {x} ×ˢ univ := by
      ext p
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨rfl, mem_univ _⟩
      · rintro ⟨hp, _⟩
        exact ⟨p.2, Prod.ext (mem_singleton_iff.mp hp).symm rfl⟩
    rw [hr]
    exact hx.prod isOpen_univ
  exact isOpenEmbedding_of.comp he

/-- An isolated base point ensures that the uniform cone is of second category. -/
theorem not_isMeagre_univ [HasIsolatedPoint X] :
    ¬IsMeagre (univ : Set (UniformCone X)) := by
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := X)
  let : LocallyCompactSpace ConeHeight := isLocallyClosed_Ioc.locallyCompactSpace
  let : Nonempty ConeHeight := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  have he := isOpenEmbedding_spine hx
  intro hm
  exact not_isMeagre_univ_of_baireSpace (X := ConeHeight)
    (hm.preimage_of_isOpenMap he.continuous he.isOpenMap)

end TopologyByExample.UniformCone
