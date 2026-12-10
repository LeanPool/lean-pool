/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extending a relative open embedding by the identity

An open embedding of an open subspace extends to an open embedding of the ambient
space when it is locally the identity at every boundary point. The embedding need
not be onto: its omitted set is exactly the omitted set inside the subspace.
This is the gluing step for inserting a slit in a retained strip chart.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.RelativeOpenEmbedding

variable {Y : Type*} {U : Set Y}

/-- Extend a self-map of a subspace by the identity on its complement. -/
def extend (g : U → U) (x : Y) : Y := by
  classical
  exact if hx : x ∈ U then (g ⟨x, hx⟩ : Y) else x

/-- On the subspace the extended map agrees with the given map. -/
@[simp] theorem extend_apply_mem (g : U → U) (x : U) :
    extend g x = (g x : Y) := by
  classical
  simp [extend, x.property]

/-- Every point outside the subspace is fixed. -/
theorem extend_apply_notMem (g : U → U) {x : Y} (hx : x ∉ U) :
    extend g x = x := by
  classical
  simp [extend, hx]

/-- The extension preserves membership of the subspace. -/
@[simp] theorem extend_mem_iff (g : U → U) (x : Y) : extend g x ∈ U ↔ x ∈ U := by
  by_cases hx : x ∈ U
  · rw [show extend g x = (g ⟨x, hx⟩ : Y) from extend_apply_mem g ⟨x, hx⟩]
    exact iff_of_true (g ⟨x, hx⟩).property hx
  · rw [extend_apply_notMem g hx]

/-- Injectivity on the open piece implies injectivity of the identity extension. -/
theorem injective_extend {g : U → U} (hg : Function.Injective g) :
    Function.Injective (extend g) := by
  intro x y hxy
  have hmem : x ∈ U ↔ y ∈ U := by
    rw [← extend_mem_iff g x, ← extend_mem_iff g y, hxy]
  by_cases hx : x ∈ U
  · have hy := hmem.mp hx
    have he : g ⟨x, hx⟩ = g ⟨y, hy⟩ := Subtype.ext (by
      rw [← extend_apply_mem g ⟨x, hx⟩, ← extend_apply_mem g ⟨y, hy⟩]
      exact hxy)
    exact congrArg Subtype.val (hg he)
  · have hy : y ∉ U := fun hy ↦ hx (hmem.mpr hy)
    simpa only [extend_apply_notMem g hx, extend_apply_notMem g hy] using hxy

variable [TopologicalSpace Y]

/-- Local identity near the boundary is stated in the ambient topology. -/
def BoundaryIdentity (g : U → U) : Prop :=
  ∀ x ∉ U, ∃ W ∈ 𝓝 x, ∀ p : U, p.val ∈ W → (g p : Y) = p.val

omit [TopologicalSpace Y] in
/-- The extension is the identity on every supplied boundary neighborhood. -/
theorem extend_eqOn {g : U → U} {W : Set Y}
    (hW : ∀ p : U, p.val ∈ W → (g p : Y) = p.val) : EqOn (extend g) id W := by
  intro y hy
  by_cases hyU : y ∈ U
  · exact (extend_apply_mem g ⟨y, hyU⟩).trans (hW ⟨y, hyU⟩ hy)
  · exact extend_apply_notMem g hyU

/-- Local identity at the boundary makes the extension continuous. -/
theorem continuous_extend (hU : IsOpen U) {g : U → U} (hg : Continuous g)
    (hfix : BoundaryIdentity g) : Continuous (extend g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · have hc : ContinuousOn (extend g) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun x : U ↦ extend g x)
      simp_rw [extend_apply_mem]
      exact continuous_subtype_val.comp hg
    exact (hc x hx).continuousAt (hU.mem_nhds hx)
  · obtain ⟨W, hW, hfixed⟩ := hfix x hx
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hW] with y hy
    exact extend_eqOn hfixed hy

/-- The extension is open, including at points outside the open piece. -/
theorem isOpenMap_extend (hU : IsOpen U) {g : U → U} (hg : IsOpenMap g)
    (hfix : BoundaryIdentity g) : IsOpenMap (extend g) := by
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hxV, rfl⟩
  by_cases hxU : x ∈ U
  · let W : Set U := Subtype.val ⁻¹' V
    have hW : IsOpen W := hV.preimage continuous_subtype_val
    refine ⟨Subtype.val '' (g '' W), ?_, hU.isOpenMap_subtype_val _ (hg _ hW), ?_⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.val, hp, extend_apply_mem g p⟩
    · exact ⟨g ⟨x, hxU⟩, ⟨⟨x, hxU⟩, hxV, rfl⟩,
        (extend_apply_mem g ⟨x, hxU⟩).symm⟩
  · obtain ⟨W, hW, hfixed⟩ := hfix x hxU
    obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.mp hW
    refine ⟨O ∩ V, ?_, hO.inter hV, ?_⟩
    · intro y hy
      exact ⟨y, hy.2, extend_eqOn hfixed (hOW hy.1)⟩
    · rw [extend_apply_notMem g hxU]
      exact ⟨hxO, hxV⟩

/-- A relative open embedding with boundary identity extends to an ambient open embedding. -/
theorem isOpenEmbedding_extend (hU : IsOpen U) {g : U → U} (hg : IsOpenEmbedding g)
    (hfix : BoundaryIdentity g) : IsOpenEmbedding (extend g) :=
  .of_continuous_injective_isOpenMap (continuous_extend hU hg.continuous hfix)
    (injective_extend hg.injective) (isOpenMap_extend hU hg.isOpenMap hfix)

omit [TopologicalSpace Y] in
/-- The range consists exactly of the fixed complement and the range inside the open piece. -/
theorem range_extend (g : U → U) :
    range (extend g) = Uᶜ ∪ range (fun p : U ↦ (g p : Y)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ U
    · exact Or.inr ⟨⟨x, hx⟩, (extend_apply_mem g ⟨x, hx⟩).symm⟩
    · apply Or.inl
      rw [extend_apply_notMem g hx]
      exact hx
  · rintro (hy | ⟨x, rfl⟩)
    · exact ⟨y, extend_apply_notMem g hy⟩
    · exact ⟨x.val, extend_apply_mem g x⟩

omit [TopologicalSpace Y] in
/-- A parametrized complement inside the open piece remains the exact complement after
identity extension to the ambient space. -/
theorem complementary_range_extend {T : Type*} (g : U → U) (r : T → U)
    (hcomp : range r = (range g)ᶜ) :
    range (fun t ↦ (r t : Y)) = (range (extend g))ᶜ := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩ ⟨x, hx⟩
    have hxU : x ∈ U := (extend_mem_iff g x).mp (hx.symm ▸ (r t).property)
    have htr : r t ∉ range g := show r t ∈ (range g)ᶜ from hcomp ▸ mem_range_self t
    apply htr
    refine ⟨⟨x, hxU⟩, Subtype.ext ?_⟩
    exact (extend_apply_mem g ⟨x, hxU⟩).symm.trans hx
  · intro hy
    have hyU : y ∈ U := by
      by_contra h
      exact hy ⟨y, extend_apply_notMem g h⟩
    have hng : (⟨y, hyU⟩ : U) ∉ range g := by
      rintro ⟨p, hp⟩
      exact hy ⟨p.val, (extend_apply_mem g p).trans (congrArg Subtype.val hp)⟩
    obtain ⟨t, ht⟩ := (show (⟨y, hyU⟩ : U) ∈ range r from hcomp.symm ▸ hng)
    exact ⟨t, congrArg Subtype.val ht⟩

end TopologyByExample.RelativeOpenEmbedding
