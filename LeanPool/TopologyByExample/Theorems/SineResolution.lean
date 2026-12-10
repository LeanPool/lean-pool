/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Theorems.MonotoneMapsAndLimits

/-!
# Radial sine resolution of a point

Replace a point of a metric space by a full interval, with the complement
lifted to the graph of the sine of the reciprocal distance to that point.
This constructs the replacement space itself, its compact monotone projection,
and the homeomorphism away from the inserted interval.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Real

namespace TopologyByExample.SineInsertion

variable {X : Type*} [MetricSpace X]

/-- Heights of the inserted vertical interval. -/
abbrev Height := Set.Icc (-1 : ℝ) 1

/-- The radial sine graph with a full interval over its exceptional point. -/
def carrier (p : X) : Set (X × ℝ) :=
  {z | z.2 ∈ Icc (-1 : ℝ) 1 ∧ (z.1 = p ∨ z.2 = sin (dist z.1 p)⁻¹)}

/-- The actual point-resolution space with the product subspace metric. -/
abbrev Resolution (p : X) := carrier p

/-- The radial sine relation is closed even at its exceptional fibre. -/
theorem isClosed_carrier (p : X) : IsClosed (carrier p) := by
  have h := SineCurves.isClosed_setOf_le_or_eq.preimage
    ((continuous_fst.dist continuous_const).prodMk continuous_snd :
      Continuous (fun z : X × ℝ ↦ (dist z.1 p, z.2)))
  convert ((isClosed_Icc : IsClosed (Icc (-1 : ℝ) 1)).preimage continuous_snd).inter h using 1
  ext z
  simp [carrier, dist_le_zero]

/-- Resolving a point of a compact metric space gives a compact space. -/
theorem isCompact_carrier [CompactSpace X] (p : X) : IsCompact (carrier p) :=
  (isCompact_univ.prod isCompact_Icc).of_isClosed_subset (isClosed_carrier p)
    (fun _ hz ↦ ⟨mem_univ _, hz.1⟩)

instance [CompactSpace X] (p : X) : CompactSpace (Resolution p) :=
  isCompact_iff_compactSpace.mp (isCompact_carrier p)

/-- The continuous projection collapsing just the inserted interval. -/
def projection (p : X) : C(Resolution p, X) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- The sine graph supplies a point over every point of the original space. -/
def graphPoint (p x : X) : Resolution p :=
  ⟨(x, sin (dist x p)⁻¹), ⟨neg_one_le_sin _, sin_le_one _⟩, Or.inr rfl⟩

/-- Every point of the original space is in the image of the projection. -/
theorem surjective_projection (p : X) : Function.Surjective (projection p) :=
  fun x ↦ ⟨graphPoint p x, rfl⟩

/-- The inserted interval parametrized by its height. -/
def fiberEmbedding (p : X) : C(Height, Resolution p) :=
  ⟨fun t ↦ ⟨(p, t.val), t.property, Or.inl rfl⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

/-- The height parametrization is injective. -/
theorem injective_fiberEmbedding (p : X) : Function.Injective (fiberEmbedding p) := by
  intro s t h
  exact Subtype.ext (congrArg (fun z : Resolution p ↦ z.val.2) h)

/-- Exactly the fibre over the exceptional point is the inserted interval. -/
theorem range_fiberEmbedding (p : X) : range (fiberEmbedding p) = projection p ⁻¹' {p} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hz
    refine ⟨⟨z.val.2, z.property.1⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext hz.symm rfl

/-- Every other projection fibre is a singleton. -/
theorem fiber_eq_singleton (p : X) {x : X} (hx : x ≠ p) :
    projection p ⁻¹' {x} = {graphPoint p x} := by
  ext z
  constructor
  · intro hz
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    have he : z.val.1 = x := hz
    have hy := z.property.2.resolve_left (fun h ↦ hx (he.symm.trans h))
    exact Prod.ext he (by simpa [graphPoint, he] using hy)
  · rintro rfl
    rfl

/-- The projection has connected fibres. -/
theorem hasConnectedFibers_projection (p : X) : HasConnectedFibers (projection p) := by
  intro x
  by_cases hx : x = p
  · subst x
    rw [← range_fiberEmbedding]
    let : PreconnectedSpace Height := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range (fiberEmbedding p).continuous
  · rw [fiber_eq_singleton p hx]
    exact isPreconnected_singleton

instance [CompactSpace X] [ConnectedSpace X] (p : X) : ConnectedSpace (Resolution p) := by
  have h : IsPreconnected (univ : Set (Resolution p)) := by
    simpa using isPreconnected_preimage_of_connectedFibers (projection p).continuous.isClosedMap
      (hasConnectedFibers_projection p) isPreconnected_univ
      (by simp [range_eq_univ.mpr (surjective_projection p)])
  let : PreconnectedSpace (Resolution p) := preconnectedSpace_iff_univ.mpr h
  exact ⟨⟨graphPoint p p⟩⟩

/-- Away from the inserted interval, projection is an actual homeomorphism. -/
def offPointHomeomorph (p : X) :
    {z : Resolution p // projection p z ≠ p} ≃ₜ {x : X // x ≠ p} where
  toFun z := ⟨projection p z.val, z.property⟩
  invFun x := ⟨graphPoint p x.val, x.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (z.val.property.2.resolve_left z.property).symm
  right_inv _ := rfl
  continuous_toFun := ((projection p).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hd : Continuous (fun x : {x : X // x ≠ p} ↦ dist x.val p) :=
      continuous_subtype_val.dist continuous_const
    have hs : Continuous (fun x : {x : X // x ≠ p} ↦ sin (dist x.val p)⁻¹) :=
      continuous_sin.comp (hd.inv₀ fun x ↦ dist_ne_zero.mpr x.property)
    exact ((continuous_subtype_val.prodMk hs).subtype_mk _).subtype_mk _

end TopologyByExample.SineInsertion
