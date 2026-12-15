/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerPlaneContinuum
public import LeanPool.TopologyByExample.Theorems.MillerComposants

/-!
# Literal vertical fibres and open strips in the planar continuum

Every Cantor coordinate supports the full closed vertical interval in the
actual carrier. Points of a fibre are joined by an explicit vertical path
and therefore belong to the same composant. Open horizontal Cantor sets
times the open vertical interval give actual open subsets of the carrier.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.MillerPlane

/-- The retained vertical height interval in the literal plane strip. -/
abbrev VerticalHeight := Icc (-1 : ℝ) 1

/-- Every literal Cantor-strip point belongs to the actual plane carrier. -/
theorem mem_carrier_vertical (x : cantorSet) (y : VerticalHeight) :
    ((x : ℝ), (y : ℝ)) ∈ carrier := by
  have h : ((x : ℝ), (y : ℝ)) ∈ carrier ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [carrier_inter_rectangle]
    exact ⟨x.property, y.property⟩
  exact h.1

/-- A literal vertical point, regarded as an element of the actual continuum. -/
def verticalPoint (x : cantorSet) (y : VerticalHeight) : carrier :=
  ⟨((x : ℝ), (y : ℝ)), mem_carrier_vertical x y⟩

/-- Literal strip coordinates depend continuously on both coordinates. -/
theorem continuous_verticalPoint :
    Continuous (fun p : cantorSet × VerticalHeight ↦ verticalPoint p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- Any point of the carrier in the retained vertical band has a Cantor horizontal coordinate. -/
theorem fst_mem_cantorSet {p : ℝ × ℝ} (hp : p ∈ carrier)
    (hy : p.2 ∈ Icc (-1 : ℝ) 1) : p.1 ∈ cantorSet := by
  obtain ⟨q, rfl⟩ := hp
  have hq := middle_time_of_image_band q hy
  rw [parameterMap_of_middle hq]
  exact (MillerCantor.coordinateHomeomorph q.1).property

/-- The explicit vertical path between any two points of one literal fibre. -/
def verticalPath (x : cantorSet) (y z : VerticalHeight) :
    Path (verticalPoint x y) (verticalPoint x z) where
  toFun t := verticalPoint x ⟨(1 - (t : ℝ)) * (y : ℝ) + (t : ℝ) * (z : ℝ), by
    have ht := t.property
    have hy₁ := y.property.1
    have hy₂ := y.property.2
    have hz₁ := z.property.1
    have hz₂ := z.property.2
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ (y : ℝ) + 1 by linarith),
        mul_nonneg ht.1 (show 0 ≤ (z : ℝ) + 1 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1 - (y : ℝ) by linarith),
        mul_nonneg ht.1 (show 0 ≤ 1 - (z : ℝ) by linarith)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  source' := by apply Subtype.ext; simp [verticalPoint]
  target' := by apply Subtype.ext; simp [verticalPoint]

/-- Entire vertical fibres lie in one actual composant. -/
theorem verticalPoint_mem_composant (x : cantorSet) (y z : VerticalHeight) :
    verticalPoint x z ∈ composant (verticalPoint x y) :=
  indecomposable_carrier.path_mem_composant (verticalPath x y z)

/-- A composant meeting one point of a vertical fibre contains every point of that fibre. -/
theorem vertical_fibre_saturated {p : carrier} {x : cantorSet} {y : VerticalHeight}
    (hy : verticalPoint x y ∈ composant p) (z : VerticalHeight) :
    verticalPoint x z ∈ composant p :=
  indecomposable_carrier.mem_composant_trans hy (verticalPoint_mem_composant x y z)

/-- An open Cantor set times the open height interval gives an open subset of the carrier. -/
theorem isOpen_verticalStrip {U : Set cantorSet} (hU : IsOpen U) :
    IsOpen ((fun p : cantorSet × VerticalHeight ↦ verticalPoint p.1 p.2) ''
      (U ×ˢ {y : VerticalHeight | (y : ℝ) ∈ Ioo (-1 : ℝ) 1})) := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have he : (fun p : cantorSet × VerticalHeight ↦ verticalPoint p.1 p.2) ''
      ((Subtype.val ⁻¹' V) ×ˢ {y : VerticalHeight | (y : ℝ) ∈ Ioo (-1 : ℝ) 1}) =
      {p : carrier | p.val.1 ∈ V ∧ p.val.2 ∈ Ioo (-1 : ℝ) 1} := by
    ext p
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      have hC := fst_mem_cantorSet p.property ⟨hy.1.le, hy.2.le⟩
      refine ⟨(⟨p.val.1, hC⟩, ⟨p.val.2, ⟨hy.1.le, hy.2.le⟩⟩), ⟨hx, hy⟩, ?_⟩
      exact Subtype.ext (Prod.eta p.val)
  rw [he]
  exact (hV.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val))

end TopologyByExample.MillerPlane
