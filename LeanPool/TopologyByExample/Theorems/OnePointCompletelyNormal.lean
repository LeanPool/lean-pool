/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.Regular

/-!
# Complete normality of a one-point compactification

A regular space in which the complement of some point is a completely normal open subspace is
completely normal: separated sets avoiding the point are separated inside the complement, and if
the point lies in one of them, regularity separates it from the closure of the other.

Consequently the one-point compactification of a completely normal, Hausdorff, weakly locally
compact space is completely normal: it is compact Hausdorff, hence regular, and the complement of
the point at infinity is the space itself.

## Main statements

* `TopologyByExample.completelyNormalSpace_of_isOpenEmbedding`: the criterion.
* `TopologyByExample.completelyNormalSpace_onePoint`: the one-point compactification.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology OnePoint

namespace TopologyByExample

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **A regular space whose complement of a point is completely normal is completely normal.**
Let `e : Z → Y` be an open embedding of a completely normal space whose range is the complement
of a point `y`. Separated sets of `Y` lose at most `y`; without it they are separated in `Z`, and
if one of them contains `y`, then `y` is not in the closure of the other, from which regularity
separates it. -/
theorem completelyNormalSpace_of_isOpenEmbedding [RegularSpace Y] [CompletelyNormalSpace Z]
    {e : Z → Y} (he : IsOpenEmbedding e) {y : Y} (hrange : range e = {y}ᶜ) :
    CompletelyNormalSpace Y := by
  refine ⟨fun s t hst hts ↦ ?_⟩
  -- the parts of `s` and `t` other than `y` have disjoint neighbourhoods
  have hmain : Disjoint (𝓝ˢ (s \ {y})) (𝓝ˢ (t \ {y})) := by
    have h₁ : Disjoint (closure (e ⁻¹' s)) (e ⁻¹' t) :=
      (hst.preimage e).mono_left (he.continuous.closure_preimage_subset s)
    have h₂ : Disjoint (e ⁻¹' s) (closure (e ⁻¹' t)) :=
      (hts.preimage e).mono_right (he.continuous.closure_preimage_subset t)
    obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ :=
      separatedNhds_iff_disjoint.2 (completely_normal h₁ h₂)
    have himage (A : Set Y) : A \ {y} ⊆ e '' (e ⁻¹' A) := by
      rintro a ⟨ha, hay⟩
      obtain ⟨z, rfl⟩ : a ∈ range e := hrange ▸ hay
      exact mem_image_of_mem e ha
    refine separatedNhds_iff_disjoint.1 ⟨e '' U, e '' V, he.isOpenMap U hU, he.isOpenMap V hV,
      (himage s).trans (image_mono hsU), (himage t).trans (image_mono htV), ?_⟩
    exact (disjoint_image_iff he.injective).2 hUV
  have hsplit (A : Set Y) : 𝓝ˢ A ≤ 𝓝ˢ (A \ {y}) ⊔ 𝓝 y := by
    rw [← nhdsSet_singleton, ← nhdsSet_union]
    exact nhdsSet_mono fun a ha ↦ by
      by_cases hay : a = y
      · exact Or.inr hay
      · exact Or.inl ⟨ha, hay⟩
  by_cases hys : y ∈ s
  · -- `y ∉ closure t`, so regularity separates `y` from `t`
    have hyt : Disjoint (𝓝 y) (𝓝ˢ t) := disjoint_nhds_nhdsSet.2 (disjoint_left.1 hts hys)
    have hsub : t ⊆ t \ {y} := fun a ha ↦
      ⟨ha, fun h ↦ disjoint_left.1 hts hys ((mem_singleton_iff.1 h) ▸ subset_closure ha)⟩
    exact Disjoint.mono_left (hsplit s)
      (disjoint_sup_left.2 ⟨hmain.mono_right (nhdsSet_mono hsub), hyt⟩)
  · by_cases hyt : y ∈ t
    · have hys' : Disjoint (𝓝ˢ s) (𝓝 y) := disjoint_nhdsSet_nhds.2 (disjoint_right.1 hst hyt)
      have hsub : s ⊆ s \ {y} := fun a ha ↦ ⟨ha, fun h ↦ hys ((mem_singleton_iff.1 h) ▸ ha)⟩
      exact Disjoint.mono_right (hsplit t)
        (disjoint_sup_right.2 ⟨hmain.mono_left (nhdsSet_mono hsub), hys'⟩)
    · have hs : s = s \ {y} := (sdiff_singleton_eq_self hys).symm
      have ht : t = t \ {y} := (sdiff_singleton_eq_self hyt).symm
      rw [hs, ht]
      exact hmain

/-- **The one-point compactification of a completely normal, Hausdorff, weakly locally compact
space is completely normal.** It is compact and Hausdorff, hence regular, and the space is the
complement of the point at infinity. -/
theorem completelyNormalSpace_onePoint [CompletelyNormalSpace X] [T2Space X]
    [WeaklyLocallyCompactSpace X] : CompletelyNormalSpace (OnePoint X) :=
  completelyNormalSpace_of_isOpenEmbedding isOpenEmbedding_coe (y := ∞) <| by
    ext z
    induction z using OnePoint.rec with
    | infty => simp
    | coe x => simp

end TopologyByExample
