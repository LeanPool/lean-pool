/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerGraphRectangles
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The constructed graph boundaries are actual simple closed curves

The convex gauge homeomorphism carries a nondegenerate rectangle boundary
to the complex unit circle. Composing its inverse with the explicit vertical
homeomorphism identifies each graph boundary with the circle itself. The
image equality is retained, so the constructed separator is exactly the
simple closed curve, not merely a set containing some unrelated circle.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Metric

namespace TopologyByExample.MillerGraphs

/-- Every nondegenerate rectangle frame is homeomorphic to the complex unit circle. -/
theorem nonempty_circle_homeomorph_rectangleFrame {a b : ℝ} (hab : a < b) :
    Nonempty (Circle ≃ₜ rectangleFrame a b) := by
  let e : ℂ ≃ₜ (ℝ × ℝ) := Complex.equivRealProdCLM.toHomeomorph
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  let S : Set ℂ := e ⁻¹' R
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRi : interior R = Ioo a b ×ˢ Ioo (0 : ℝ) 1 := by
    simp only [R, interior_prod_eq, interior_Icc]
  have hSc : IsCompact S := e.isCompact_preimage.mpr hRc
  have hSi : (interior S).Nonempty := by
    rw [show interior S = e ⁻¹' interior R from (e.preimage_interior R).symm, hRi]
    refine ⟨e.symm ((a + b) / 2, 1 / 2), ?_⟩
    simp only [mem_preimage, e.apply_symm_apply, mem_prod, mem_Ioo]
    constructor <;> constructor <;> linarith
  have hSconv : Convex ℝ S :=
    ((convex_Icc a b).prod (convex_Icc (0 : ℝ) 1)).linear_preimage
      Complex.equivRealProdCLM.toLinearMap
  obtain ⟨h, _, _, hfront⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hSconv hSi hSc.isBounded
  have hRf : frontier R = rectangleFrame a b := by
    rw [frontier, hRc.isClosed.closure_eq, hRi]
    rfl
  have hSf : e '' frontier S = rectangleFrame a b := by
    rw [show frontier S = e ⁻¹' frontier R from (e.preimage_frontier R).symm,
      e.surjective.image_preimage, hRf]
  let e₁ : frontier S ≃ₜ rectangleFrame a b := (e.image (frontier S)).trans
    (Homeomorph.setCongr hSf)
  let e₂ : frontier S ≃ₜ Circle := (h.image (frontier S)).trans
    (Homeomorph.setCongr hfront)
  exact ⟨e₂.symm.trans e₁⟩

/-- Each actual graph boundary is homeomorphic to the whole circle. -/
theorem nonempty_circle_homeomorph_graphCurve (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b : ℝ} (hab : a < b) : Nonempty (Circle ≃ₜ graphCurve f g hfg a b) := by
  obtain ⟨e⟩ := nonempty_circle_homeomorph_rectangleFrame hab
  exact ⟨e.trans ((verticalHomeomorph f g hfg).image (rectangleFrame a b))⟩

/-- The exact graph boundary is the image of a closed embedding of the circle. -/
theorem exists_circle_embedding_graphCurve (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b : ℝ} (hab : a < b) :
    ∃ e : C(Circle, ℝ × ℝ), IsClosedEmbedding e ∧ range e = graphCurve f g hfg a b := by
  obtain ⟨h⟩ := nonempty_circle_homeomorph_graphCurve f g hfg hab
  let e : C(Circle, ℝ × ℝ) :=
    ⟨fun z ↦ (h z).val, continuous_subtype_val.comp h.continuous⟩
  have hinj : Function.Injective e := Subtype.val_injective.comp h.injective
  refine ⟨e, e.continuous.isClosedEmbedding hinj, ?_⟩
  apply Subset.antisymm
  · rintro p ⟨z, rfl⟩
    exact (h z).property
  · intro p hp
    obtain ⟨z, hz⟩ := h.surjective ⟨p, hp⟩
    exact ⟨z, congrArg Subtype.val hz⟩

end TopologyByExample.MillerGraphs
