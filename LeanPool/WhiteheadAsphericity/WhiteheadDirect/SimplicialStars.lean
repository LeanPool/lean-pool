/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialSpace
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MeshAmbient

/-!
# Open stars in the weak realization

A homotopy on an open subset is continuous if its restrictions to the
simplex charts are continuous. In each simplex containing a given pair of
vertices, interpolation with their midpoint contracts the intersection
of their stars. A single star is the case of two equal vertices.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Simplices

variable {J T : Type*} (D : Simplices J T)

/-- Restrict a simplex chart to the inverse image of a subset of the realization. -/
def restrictChart (S : Set D.Space) (t : T) (x : D.chart t ⁻¹' S) : S :=
  ⟨D.chart t x.val, x.property⟩

theorem restrictQuotient (S : Set D.Space) (hs : IsOpen S) :
    IsQuotientMap (fun p : (Σ t, ↥(D.chart t ⁻¹' S)) => D.restrictChart S p.1 p.2) := by
  refine ⟨isCoinducing_iff.mpr (fun A => ?_), ?_⟩
  · rw [isOpen_sigma_iff, hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
      ← D.quotient.isCoinducing.isOpen_preimage, isOpen_sigma_iff]
    refine forall_congr' fun t => ?_
    have ht : IsOpen (D.chart t ⁻¹' S) := hs.preimage (D.continuous_chart t)
    rw [ht.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
    apply iff_of_eq
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨D.restrictChart S t y, hy, rfl⟩
    · rintro ⟨y, hy, h⟩
      change y.val = D.chart t x at h
      have hx : D.chart t x ∈ S := h ▸ y.property
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      change D.restrictChart S t ⟨x, hx⟩ ∈ A
      rwa [show D.restrictChart S t ⟨x, hx⟩ = y from Subtype.ext h.symm]
  · rintro ⟨x, hx⟩
    obtain ⟨⟨t, z⟩, rfl⟩ := D.quotient.surjective x
    exact ⟨⟨t, ⟨z, hx⟩⟩, rfl⟩

theorem continuous_homotopy {Z : Type*} [TopologicalSpace Z]
    (S : Set D.Space) (hs : IsOpen S) (H : I × S → Z)
    (h : ∀ t, Continuous fun p : ↥(D.chart t ⁻¹' S) × I =>
      H (p.2, D.restrictChart S t p.1)) : Continuous H := by
  apply (D.restrictQuotient S hs).continuous_lift_prod_right
  let e : (Σ t, ↥(D.chart t ⁻¹' S) × I) ≃ₜ I × (Σ t, ↥(D.chart t ⁻¹' S)) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.isQuotientMap.continuous_iff.mpr
  exact continuous_sigma_iff.mpr h

private theorem blend_pos (u : I) (y c : J → ℝ) (i : J) (hy : 0 < y i) (hc : 0 < c i) :
    0 < Nerve.blend u y c i := by
  rcases u.property.2.lt_or_eq with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hy) (mul_nonneg u.property.1 hc.le)
  · simpa only [Nerve.blend, h, sub_self, zero_mul, one_mul, zero_add] using hc

theorem pair_contractible (i j : J) (h : (D.star i ∩ D.star j).Nonempty) :
    ContractibleSpace ↥(D.star i ∩ D.star j) := by
  classical
  let S := D.star i ∩ D.star j
  let c (k : J) := (if i = k then (1 : ℝ) / 2 else 0) + (if j = k then (1 : ℝ) / 2 else 0)
  have ci : 0 < c i := by simp only [c, ite_true]; split <;> norm_num
  have cj : 0 < c j := by simp only [c, ite_true]; split <;> norm_num
  have share (y : S) (t : T) (hy : y.val.val ∈ D.simplex t) : c ∈ D.simplex t := by
    have hi : i ∈ D.face t := by_contra fun hn => ne_of_gt y.property.1 (hy.2.2 i hn)
    have hj : j ∈ D.face t := by_contra fun hn => ne_of_gt y.property.2 (hy.2.2 j hn)
    refine ⟨?_, ?_, ?_⟩
    · intro k
      unfold c
      split_ifs <;> norm_num
    · simp [c, Finset.sum_add_distrib, hi, hj]
      norm_num
    · intro k hk
      have ei : i ≠ k := fun e => hk (e ▸ hi)
      have ej : j ≠ k := fun e => hk (e ▸ hj)
      simp [c, ei, ej]
  have center : ∃ t, c ∈ D.simplex t := by
    obtain ⟨y, hy⟩ := h
    obtain ⟨t, ht⟩ := y.property
    exact ⟨t, share ⟨y, hy⟩ t ht⟩
  let z : S := ⟨⟨c, center⟩, ci, cj⟩
  have segment (u : I) (y : S) (t : T) (hy : y.val.val ∈ D.simplex t) :
      Nerve.blend u y.val.val c ∈ D.simplex t :=
    D.convex t hy (share y t hy) (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel _ _)
  have mem (u : I) (y : S) : ∃ t, Nerve.blend u y.val.val c ∈ D.simplex t := by
    obtain ⟨t, ht⟩ := y.val.property
    exact ⟨t, segment u y t ht⟩
  let H (p : I × S) : S := ⟨⟨_, mem p.1 p.2⟩,
    blend_pos p.1 p.2.val.val c i p.2.property.1 ci, blend_pos p.1 p.2.val.val c j
      p.2.property.2 cj⟩
  have hc : Continuous H := by
    apply D.continuous_homotopy S ((D.opened i).inter (D.opened j)) H
    intro t
    let B (p : ↥(D.chart t ⁻¹' S) × I) : D.simplex t :=
      ⟨_, segment p.2 (D.restrictChart S t p.1) t p.1.val.property⟩
    have cb : Continuous B := by
      exact (Nerve.blend_continuous continuous_snd
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).subtype_mk _
    exact ((D.continuous_chart t).comp cb).subtype_mk _
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨z, ⟨{
    toFun := H
    continuous_toFun := hc
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro y
    exact Subtype.ext (Space.ext (funext fun k => by simp [H, Nerve.blend]))
  · intro y
    exact Subtype.ext (Space.ext (funext fun k => by simp [H, z, Nerve.blend]))

theorem star_contractible (i : J) : ContractibleSpace (D.star i) := by
  exact (congrArg (fun S : Set D.Space => ContractibleSpace S) (inter_self (D.star i))).mp
    (D.pair_contractible i i (by rw [inter_self]; exact D.star_nonempty i))

theorem stars : Mesh.Cover D.star := by
  refine ⟨D.opened, D.covered, ?_, ?_, D.order⟩
  · intro i
    let := D.star_contractible i
    infer_instance
  · intro i j
    by_cases h : (D.star i ∩ D.star j).Nonempty
    · let := D.pair_contractible i j h
      exact (isConnected_iff_connectedSpace.mpr inferInstance).isPreconnected
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact isPreconnected_empty

end WhiteheadDirect.Simplices
