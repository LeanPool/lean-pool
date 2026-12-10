/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CardinalityBounds
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Meagre sets with continuum many points in every interval

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Cardinal Topology
namespace TopologyByExample.BernsteinMeagreReservoir

/-- Nondegenerate closed connected plane sets. -/
abbrev PlaneContinuum :=
  {C : Set (ℝ × ℝ) // IsClosed C ∧ IsPreconnected C ∧ C.Nontrivial}

/-- A closed totally disconnected real set is nowhere dense. -/
theorem nowhereDense_of_closed_totallyDisconnected {S : Set ℝ}
    (hS : IsClosed S) (ht : IsTotallyDisconnected S) : IsNowhereDense S := by
  rw [IsNowhereDense, hS.closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball x r ⊆ S := hball.trans interior_subset
  have he := ht _ hsub Metric.isPreconnected_ball
    (Metric.mem_ball_self hr)
    (show x + r / 2 ∈ Metric.ball x r from by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |x + r / 2 - x| = r / 2 := by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
      rw [this]
      exact half_lt_self hr)
  linarith

/-- The middle-thirds Cantor set is totally disconnected. -/
theorem totallyDisconnected_cantorSet : IsTotallyDisconnected cantorSet := by
  have : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact totallyDisconnectedSpace_subtype_iff.mp this

/-- Rational intervals index the scaled copies. -/
abbrev IntervalIndex := {p : ℚ × ℚ // p.1 < p.2}

/-- The affine map placing the Cantor set inside a rational interval. -/
def affine (p : IntervalIndex) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ ((p.val.2 : ℝ) - p.val.1)
    (sub_ne_zero.mpr (by exact_mod_cast ne_of_gt p.property))).trans
    (Homeomorph.addLeft (p.val.1 : ℝ))

/-- One scaled compact copy of the Cantor set. -/
def copy (p : IntervalIndex) : Set ℝ := affine p '' cantorSet

/-- The countable union of all rationally scaled Cantor copies. -/
def realReservoir : Set ℝ := ⋃ p : IntervalIndex, copy p

/-- Each scaled copy is nowhere dense. -/
theorem nowhereDense_copy (p : IntervalIndex) : IsNowhereDense (copy p) := by
  apply nowhereDense_of_closed_totallyDisconnected
  · exact (isCompact_cantorSet.image (affine p).continuous).isClosed
  · exact (affine p).isEmbedding.isTotallyDisconnected_image.mpr totallyDisconnected_cantorSet

/-- The real reservoir is meagre. -/
theorem isMeagre_realReservoir : IsMeagre realReservoir :=
  isMeagre_iUnion fun p ↦ (nowhereDense_copy p).isMeagre

/-- Every scaled copy has cardinality continuum. -/
theorem cardinal_copy (p : IntervalIndex) : #(copy p) = continuum := by
  rw [copy, mk_image_eq (affine p).injective,
    mk_congr cantorSetHomeomorphNatToBool.toEquiv]
  simp only [mk_arrow, mk_bool, mk_nat, lift_ofNat, lift_aleph0, two_power_aleph0]

/-- A scaled copy lies in its indexing closed interval. -/
theorem copy_subset_interval (p : IntervalIndex) :
    copy p ⊆ Icc (p.val.1 : ℝ) (p.val.2 : ℝ) := by
  rintro z ⟨x, hx, rfl⟩
  have hx' := cantorSet_subset_unitInterval hx
  have hp : (p.val.1 : ℝ) < p.val.2 := by exact_mod_cast p.property
  change (p.val.1 : ℝ) ≤ p.val.1 + (p.val.2 - p.val.1) * x ∧
    p.val.1 + (p.val.2 - p.val.1) * x ≤ p.val.2
  constructor <;> nlinarith [hx'.1, hx'.2]

/-- Every nonempty real open interval contains continuum many reservoir points. -/
theorem cardinal_inter_interval {a b : ℝ} (hab : a < b) :
    #↥(realReservoir ∩ Ioo a b) = continuum := by
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  obtain ⟨r, hqr, hrb⟩ := exists_rat_btwn hqb
  let p : IntervalIndex := ⟨(q, r), by exact_mod_cast hqr⟩
  have hsub : copy p ⊆ realReservoir ∩ Ioo a b := by
    intro z hz
    have hi := copy_subset_interval p hz
    refine ⟨mem_iUnion.mpr ⟨p, hz⟩, ?_, ?_⟩
    · exact haq.trans_le hi.1
    · exact hi.2.trans_lt hrb
  rw [← cardinal_copy p]
  exact mk_le_mk_of_subset hsub

/-- The plane reservoir consists of the horizontal and vertical lines with
reservoir coordinates. -/
def planeReservoir : Set (ℝ × ℝ) :=
  Prod.fst ⁻¹' realReservoir ∪ Prod.snd ⁻¹' realReservoir

/-- The plane reservoir is meagre. -/
theorem isMeagre_planeReservoir : IsMeagre planeReservoir := by
  exact (isMeagre_realReservoir.preimage_of_isOpenMap continuous_fst isOpenMap_fst).union
    (isMeagre_realReservoir.preimage_of_isOpenMap continuous_snd isOpenMap_snd)

/-- A nonconstant real projection of a continuum supplies continuum many
points in the plane reservoir. -/
theorem cardinal_inter_of_projection (C : PlaneContinuum)
    (f : (ℝ × ℝ) → ℝ) (hf : Continuous f)
    (hres : f ⁻¹' realReservoir ⊆ planeReservoir)
    {x y : ℝ × ℝ} (hx : x ∈ C.val) (hy : y ∈ C.val) (hxy : f x < f y) :
    #↥(C.val ∩ planeReservoir) = continuum := by
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  have hi : Icc (f x) (f y) ⊆ f '' C.val :=
    (C.property.2.1.image f hf.continuousOn).Icc_subset
      (mem_image_of_mem f hx) (mem_image_of_mem f hy)
  have hsub : realReservoir ∩ Ioo (f x) (f y) ⊆ f '' (C.val ∩ planeReservoir) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hi (Ioo_subset_Icc_self hz.2)
    exact ⟨w, ⟨hw, hres hz.1⟩, rfl⟩
  have hle := mk_le_mk_of_subset hsub
  rw [cardinal_inter_interval hxy] at hle
  exact hle.trans mk_image_le

/-- Every nondegenerate closed connected plane set has continuum many reservoir points. -/
theorem cardinal_inter_continuum (C : PlaneContinuum) :
    #↥(C.val ∩ planeReservoir) = continuum := by
  obtain ⟨x, hx, y, hy, hxy⟩ := C.property.2.2
  by_cases hfst : x.1 = y.1
  · have hsnd : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext hfst h)
    rcases lt_or_gt_of_ne hsnd with h | h
    · exact cardinal_inter_of_projection C Prod.snd continuous_snd
        (fun _ hz ↦ Or.inr hz) hx hy h
    · exact cardinal_inter_of_projection C Prod.snd continuous_snd
        (fun _ hz ↦ Or.inr hz) hy hx h
  · rcases lt_or_gt_of_ne hfst with h | h
    · exact cardinal_inter_of_projection C Prod.fst continuous_fst
        (fun _ hz ↦ Or.inl hz) hx hy h
    · exact cardinal_inter_of_projection C Prod.fst continuous_fst
        (fun _ hz ↦ Or.inl hz) hy hx h

/-- The meagre plane set meets each nondegenerate closed connected set in
continuum many points. -/
theorem reservoir_properties : IsMeagre planeReservoir ∧
    ∀ C : PlaneContinuum, #↥(C.val ∩ planeReservoir) = continuum :=
  ⟨isMeagre_planeReservoir, cardinal_inter_continuum⟩

/-- A closed nowhere dense set stays nowhere dense in a dense subspace. -/
theorem nowhereDense_preimage_dense {X : Type*} [TopologicalSpace X]
    {S F : Set X} (hS : Dense S) (hF : IsClosed F) (hn : IsNowhereDense F) :
    IsNowhereDense (((↑) : S → X) ⁻¹' F) := by
  rw [IsNowhereDense, (hF.preimage continuous_subtype_val).closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨U, hU, he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_interior : IsOpen (interior (((↑) : S → X) ⁻¹' F)))
  have hxU : x.val ∈ U := by
    change x ∈ ((↑) : S → X) ⁻¹' U
    rwa [he]
  have hd : Dense Fᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    simpa [IsNowhereDense, hF.closure_eq] using hn
  obtain ⟨z, hzU, hzF⟩ := hd.inter_open_nonempty U hU ⟨x.val, hxU⟩
  obtain ⟨w, hw, hwS⟩ := hS.inter_open_nonempty (U ∩ Fᶜ)
    (hU.inter hF.isOpen_compl) ⟨z, hzU, hzF⟩
  have hwI : (⟨w, hwS⟩ : S) ∈ interior (((↑) : S → X) ⁻¹' F) := by
    rw [← he]
    exact hw.1
  have hwF : (⟨w, hwS⟩ : S) ∈ ((↑) : S → X) ⁻¹' F := interior_subset hwI
  exact hw.2 hwF

/-- A dense subspace contained in a meagre ambient set is meagre in itself. -/
theorem meagre_univ_of_dense_subset {X : Type*} [TopologicalSpace X]
    {S M : Set X} (hS : Dense S) (hM : IsMeagre M) (hSM : S ⊆ M) :
    IsMeagre (univ : Set S) := by
  obtain ⟨T, hT, hTc, hcover⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  apply isMeagre_iff_countable_union_isNowhereDense.mpr
  refine ⟨(fun F : Set X ↦ ((↑) : S → X) ⁻¹' closure F) '' T, ?_, hTc.image _, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact nowhereDense_preimage_dense hS isClosed_closure (hT F hF).closure
  · intro x _
    obtain ⟨F, hF, hxF⟩ := hcover (hSM x.property)
    exact mem_sUnion.mpr ⟨_, ⟨F, hF, rfl⟩, subset_closure hxF⟩

end TopologyByExample.BernsteinMeagreReservoir
