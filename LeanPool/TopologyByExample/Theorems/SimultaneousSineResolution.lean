/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SineResolutionAtomic
public import Mathlib.Topology.Metrizable.Basic

/-!
# Simultaneous sine resolution at a set of distinct points

Use one height coordinate for each point of the selected set. The resulting
closed subset of the product has an interval fibre over every selected point
and a singleton fibre elsewhere. Distinct point indices are essential: no
exceptional fibre becomes a product of several intervals.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Real

namespace TopologyByExample.SineInsertion

variable {X : Type*} [MetricSpace X] (D : Set X)

/-- The bounded sine height around a specified centre. -/
def sineHeight (p x : X) : Height :=
  ⟨sin (dist x p)⁻¹, neg_one_le_sin _, sin_le_one _⟩

/-- The actual simultaneous graph relation, indexed by distinct selected points. -/
def simultaneousCarrier : Set (X × (D → Height)) :=
  {z | ∀ d : D, z.1 = d.val ∨ (z.2 d).val = sin (dist z.1 d.val)⁻¹}

/-- Simultaneous resolution with its product subspace topology. -/
abbrev Simultaneous := simultaneousCarrier D

/-- The simultaneous graph relation is closed. -/
theorem isClosed_simultaneousCarrier : IsClosed (simultaneousCarrier D) := by
  have he : simultaneousCarrier D = ⋂ d : D,
      {z | z.1 = d.val ∨ (z.2 d).val = sin (dist z.1 d.val)⁻¹} := by
    ext z
    simp [simultaneousCarrier]
  rw [he]
  apply isClosed_iInter
  intro d
  have h := SineCurves.isClosed_setOf_le_or_eq.preimage
    ((continuous_fst.dist continuous_const).prodMk
      (continuous_subtype_val.comp ((continuous_apply d).comp continuous_snd)) :
      Continuous (fun z : X × (D → Height) ↦ (dist z.1 d.val, (z.2 d).val)))
  simpa only [preimage_ofPred_eq, dist_le_zero] using h

instance [CompactSpace X] : CompactSpace (Simultaneous D) :=
  isCompact_iff_compactSpace.mp (isClosed_simultaneousCarrier D).isCompact

/-- Forget all the inserted height coordinates. -/
def simultaneousProjection : C(Simultaneous D, X) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- The canonical sine graph point over any point of the original space. -/
def simultaneousGraphPoint (x : X) : Simultaneous D :=
  ⟨(x, fun d ↦ sineHeight d.val x), fun _ ↦ Or.inr rfl⟩

/-- Simultaneous projection is onto. -/
theorem surjective_simultaneousProjection : Function.Surjective (simultaneousProjection D) :=
  fun x ↦ ⟨simultaneousGraphPoint D x, rfl⟩

/-- One selected point's height varies while all its other coordinates remain forced. -/
def simultaneousFiberEmbedding (d : D) : C(Height, Simultaneous D) := by
  classical
  refine ⟨fun t ↦ ⟨(d.val, Function.update (fun e : D ↦ sineHeight e.val d.val) d t), ?_⟩, ?_⟩
  · intro e
    by_cases he : e = d
    · exact Or.inl (congrArg Subtype.val he.symm)
    · exact Or.inr (by simp [Function.update_of_ne he, sineHeight])
  · apply Continuous.subtype_mk
    apply continuous_const.prodMk
    apply continuous_pi
    intro e
    by_cases he : e = d
    · subst e
      exact (continuous_id : Continuous (fun t : Height ↦ t)).congr
        (fun t ↦ by simp only [Function.update_self, id_eq])
    · simpa only [Function.update_of_ne he] using
        (continuous_const : Continuous (fun _ : Height ↦ sineHeight e.val d.val))

/-- The exceptional interval parametrization is injective. -/
theorem injective_simultaneousFiberEmbedding (d : D) :
    Function.Injective (simultaneousFiberEmbedding D d) := by
  classical
  intro s t he
  simpa only [simultaneousFiberEmbedding, ContinuousMap.coe_mk, Function.update_self] using
    congrArg (fun z : Simultaneous D ↦ z.val.2 d) he

/-- The image of the interval parametrization is exactly the selected point's fibre. -/
theorem range_simultaneousFiberEmbedding (d : D) :
    range (simultaneousFiberEmbedding D d) = simultaneousProjection D ⁻¹' {d.val} := by
  classical
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hz
    change z.val.1 = d.val at hz
    refine ⟨z.val.2 d, ?_⟩
    apply Subtype.ext
    apply Prod.ext hz.symm
    funext e
    by_cases he : e = d
    · subst e
      simp [simultaneousFiberEmbedding]
    · apply Subtype.ext
      have hne : z.val.1 ≠ e.val := by
        intro h
        exact he (Subtype.ext (h.symm.trans hz))
      have hy := z.property e |>.resolve_left hne
      simpa [simultaneousFiberEmbedding, Function.update_of_ne he, sineHeight, hz] using hy.symm

/-- An unselected point has exactly one lift. -/
theorem simultaneousFiber_eq_singleton {x : X} (hx : x ∉ D) :
    simultaneousProjection D ⁻¹' {x} = {simultaneousGraphPoint D x} := by
  ext z
  constructor
  · intro hz
    change z.val.1 = x at hz
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    apply Prod.ext hz
    funext d
    apply Subtype.ext
    have hne : z.val.1 ≠ d.val := fun he ↦ hx (he.symm.trans hz ▸ d.property)
    simpa [simultaneousGraphPoint, sineHeight, hz] using (z.property d).resolve_left hne
  · rintro rfl
    rfl

/-- All simultaneous projection fibres are connected. -/
theorem hasConnectedFibers_simultaneousProjection :
    HasConnectedFibers (simultaneousProjection D) := by
  intro x
  by_cases hx : x ∈ D
  · rw [← range_simultaneousFiberEmbedding D ⟨x, hx⟩]
    let : PreconnectedSpace Height := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range (simultaneousFiberEmbedding D ⟨x, hx⟩).continuous
  · rw [simultaneousFiber_eq_singleton D hx]
    exact isPreconnected_singleton

instance [CompactSpace X] [ConnectedSpace X] : ConnectedSpace (Simultaneous D) := by
  have h : IsPreconnected (univ : Set (Simultaneous D)) := by
    simpa using isPreconnected_preimage_of_connectedFibers
      (simultaneousProjection D).continuous.isClosedMap
      (hasConnectedFibers_simultaneousProjection D) isPreconnected_univ
      (by simp [range_eq_univ.mpr (surjective_simultaneousProjection D)])
  let : PreconnectedSpace (Simultaneous D) := preconnectedSpace_iff_univ.mpr h
  exact ⟨(surjective_simultaneousProjection D).nonempty⟩

/-- Forgetting all but one height gives the corresponding actual single-point resolution. -/
def singleCoordinate (d : D) : C(Simultaneous D, Resolution d.val) :=
  ⟨fun z ↦ ⟨(z.val.1, (z.val.2 d).val), (z.val.2 d).property, z.property d⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp ((continuous_apply d).comp
        (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩

end TopologyByExample.SineInsertion
