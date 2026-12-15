/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart06
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart07
public import Mathlib.Topology.Clopen

/-!
# A Polish totally disconnected space with a compact clopen transversal

The unthinned upper part of the completed-row strip has a compact Cantor
section meeting every nonempty clopen subset. The section is obtained by
applying the radial transformation to a horizontal input level avoiding all
row levels. Binary functions factor through the horizontal projection, by
constancy on generic fibers and density.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.ClopenTransversalSeed

open Conj5ThinSeed Conj5CantorCenters

/-- The explicit completed-row data. -/
abbrev data : StripData := actualStripData

/-- The unthinned upper seed retains all upper fibers and the boundary ports. -/
def carrier : Set Ambient := data.ports 0 ∪ (data.strip ∩ data.upperDomain)

/-- The unthinned upper seed, with its subspace topology. -/
abbrev Space := ↥carrier

/-- The upper seed is a G-delta subset of the Cantor strip. -/
theorem isGδ_carrier : IsGδ carrier :=
  (isGδ_of_isDiscrete (data.isDiscrete_ports 0)).union
    (data.isGδ_strip.inter data.isOpen_upperDomain.isGδ)

instance : PolishSpace Space := by
  have : PolishSpace Horizontal := isClosed_cantorSet.polishSpace
  exact isGδ_carrier.polishSpace

/-- Every point of the upper seed belongs to the full residual strip. -/
theorem carrier_subset_strip : carrier ⊆ data.strip := by
  rintro x (⟨k, rfl⟩ | hx)
  · exact data.port_mem_strip (0, k)
  · exact hx.1

instance : TotallyDisconnectedSpace Space :=
  totallyDisconnectedSpace_subtype_iff.mpr
    (fun S hS ↦ data.isTotallyDisconnected_strip S (hS.trans carrier_subset_strip))

/-- The horizontal projection. -/
def projection (x : Space) : Horizontal := x.val.1

/-- The horizontal projection is continuous. -/
theorem continuous_projection : Continuous projection :=
  continuous_fst.comp continuous_subtype_val

/-- The thinned seed sits in the unthinned seed. -/
theorem thin_subset_carrier : data.thin ⊆ carrier := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr hx.1

/-- Inclusion of the thinned seed. -/
def thinInclusion (x : data.Space) : Space := ⟨x.val, thin_subset_carrier x.property⟩

/-- The thinned-seed inclusion is continuous. -/
theorem continuous_thinInclusion : Continuous thinInclusion :=
  continuous_subtype_val.subtype_mk _

/-- There is an input level above the boundary avoiding every completed row. -/
theorem exists_section_level : ∃ q : ℝ, rowHeight 0 < q ∧ q ∉ range rowHeight := by
  obtain ⟨q, hq, hgt⟩ := ((countable_range rowHeight).dense_compl (𝕜 := ℝ)).exists_mem_open
    isOpen_Ioi (show (Ioi (rowHeight 0)).Nonempty from ⟨rowHeight 0 + 1, by simp⟩)
  exact ⟨q, hgt, hq⟩

/-- A fixed input level for the compact section. -/
def sectionLevel : ℝ := exists_section_level.choose

/-- The section level lies above the boundary level. -/
theorem sectionLevel_gt : rowHeight 0 < sectionLevel := exists_section_level.choose_spec.1

/-- The section level is not a row level. -/
theorem sectionLevel_ne (n : ℕ) : sectionLevel ≠ rowHeight n := by
  intro h
  exact exists_section_level.choose_spec.2 ⟨n, h.symm⟩

/-- The input graph of the section. -/
def sectionInput (c : Horizontal) : ℝ × ℝ := (c, sectionLevel + cantorTilt c)

/-- The input graph is continuous. -/
theorem continuous_sectionInput : Continuous sectionInput :=
  continuous_subtype_val.prodMk (continuous_const.add continuous_cantorTilt)

/-- The input graph misses every singular center. -/
theorem sectionInput_ne (c : Horizontal) (j : ℕ) : sectionInput c ≠ actualCenter j := by
  intro h
  have hc : c = centerFamily (Nat.unpair j) := Subtype.ext (congrArg Prod.fst h)
  have ht := congrArg Prod.snd h
  have he : sectionLevel = rowHeight (Nat.unpair j).1 := by
    simpa only [sectionInput, actualCenter, actualBase, cantorTilt, toInterval, hc,
      add_left_inj] using ht
  exact sectionLevel_ne _ he

/-- The output height of the compact section. -/
def sectionHeight (c : Horizontal) : ℝ :=
  heightTransform actualCenter actualWeight (sectionInput c)

/-- The output section is continuous because its inputs miss all singular centers. -/
theorem continuous_sectionHeight : Continuous sectionHeight := by
  apply continuous_iff_continuousAt.mpr
  intro c
  exact (continuousAt_heightTransform actualCenter actualWeight_nonneg summable_actualWeight
    (fun j ↦ Or.inr (sectionInput_ne c j))).comp continuous_sectionInput.continuousAt

/-- The section misses every completed row. -/
theorem section_notMem_row (c : Horizontal) (n : ℕ) :
    (c, sectionHeight c) ∉ data.row n := by
  intro hp
  change actualLower n c ≤ sectionHeight c ∧ sectionHeight c ≤ actualUpper n c at hp
  rcases lt_or_gt_of_ne (sectionLevel_ne n) with hlt | hgt
  · have h := upperHeight_lt_lowerHeight actualCenter actualWeight_nonneg
      summable_actualWeight (c : ℝ)
      (t := sectionLevel + cantorTilt c) (u := rowHeight n + cantorTilt c) (by linarith)
    change upperHeight actualCenter actualWeight (sectionInput c) < actualLower n c at h
    rw [upperHeight_eq_of_ne actualCenter actualWeight (sectionInput_ne c)] at h
    exact (not_lt_of_ge hp.1) h
  · have h := upperHeight_lt_lowerHeight actualCenter actualWeight_nonneg
      summable_actualWeight (c : ℝ)
      (t := rowHeight n + cantorTilt c) (u := sectionLevel + cantorTilt c) (by linarith)
    change actualUpper n c < lowerHeight actualCenter actualWeight (sectionInput c) at h
    rw [lowerHeight_eq_of_ne actualCenter actualWeight (sectionInput_ne c)] at h
    exact (not_lt_of_ge hp.2) h

/-- The section lies in the open upper residual strip. -/
theorem section_mem_upper (c : Horizontal) :
    (c, sectionHeight c) ∈ data.strip ∩ data.upperDomain := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨n, hn, _⟩ := mem_iUnion.mp h
    exact section_notMem_row c n hn
  · have h := upperHeight_lt_lowerHeight actualCenter actualWeight_nonneg
      summable_actualWeight (c : ℝ)
      (t := rowHeight 0 + cantorTilt c) (u := sectionLevel + cantorTilt c)
      (by linarith [sectionLevel_gt])
    change actualUpper 0 c < lowerHeight actualCenter actualWeight (sectionInput c) at h
    rw [lowerHeight_eq_of_ne actualCenter actualWeight (sectionInput_ne c)] at h
    exact h

/-- A continuous Cantor section of the horizontal projection. -/
def sectionMap (c : Horizontal) : Space := ⟨(c, sectionHeight c), Or.inr (section_mem_upper c)⟩

/-- The Cantor section is continuous. -/
theorem continuous_sectionMap : Continuous sectionMap :=
  (continuous_id.prodMk continuous_sectionHeight).subtype_mk _

/-- Projecting the section recovers its parameter. -/
@[simp] theorem projection_sectionMap (c : Horizontal) : projection (sectionMap c) = c := rfl

/-- The generic actual points are dense in the unthinned seed. -/
theorem dense_generic : Dense {x : Space | x.val ∈ data.genericPoints ∅} := by
  apply IsInducing.subtypeVal.dense_iff.mpr
  have he : (Subtype.val : Space → Ambient) ''
      {x : Space | x.val ∈ data.genericPoints ∅} = data.genericPoints ∅ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hp
      exact ⟨⟨p, thin_subset_carrier (data.genericPoints_subset hp).1⟩, hp, rfl⟩
  rw [he]
  intro x
  rcases x.property with hx | hx
  · exact data.thin_subset_closure_genericPoints countable_empty (Or.inl hx)
  · exact data.upperDomain_subset_closure_genericPoints countable_empty hx.2

/-- Every continuous binary function factors through the compact Cantor section. -/
theorem binary_factor (f : Space → Bool) (hf : Continuous f) (x : Space) :
    f x = f (sectionMap (projection x)) := by
  have he : EqOn f (fun z ↦ f (sectionMap (projection z)))
      {z : Space | z.val ∈ data.genericPoints ∅} := by
    intro z hz
    let a : data.Space := ⟨z.val, (data.genericPoints_subset hz).1⟩
    let b : data.Space := ⟨(z.val.1, sectionHeight z.val.1), Or.inr
      ⟨section_mem_upper _, fun h ↦ hz.2.2 (Or.inl (by
        obtain ⟨k, hk⟩ := h
        exact ⟨(0, k), hk⟩))⟩⟩
    exact data.generic_ray_constant_empty (f ∘ thinInclusion)
      (hf.comp continuous_thinInclusion) a b hz.2.2 rfl
  exact he.closure hf (hf.comp (continuous_sectionMap.comp continuous_projection))
    (dense_generic x)

/-- The compact Cantor transversal. -/
def transversal : Set Space := range sectionMap

/-- The transversal is compact. -/
theorem isCompact_transversal : IsCompact transversal := by
  have : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact isCompact_range continuous_sectionMap

/-- Every nonempty clopen subset meets the compact transversal. -/
theorem clopen_meets_transversal {U : Set Space} (hU : IsClopen U) (hne : U.Nonempty) :
    (U ∩ transversal).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hne
  refine ⟨sectionMap (projection x), ?_, ⟨projection x, rfl⟩⟩
  apply (U.mem_iff_boolIndicator _).mpr
  rw [← binary_factor U.boolIndicator ((continuous_boolIndicator_iff_isClopen U).mpr hU) x]
  exact (U.mem_iff_boolIndicator x).mp hx

/-- The zeroth boundary port is outside the compact transversal. -/
theorem boundary_notMem_transversal : thinInclusion (data.boundaryPort 0) ∉ transversal := by
  rintro ⟨c, hc⟩
  have hp : (c, sectionHeight c) ∈ data.row 0 := by
    have he := congrArg Subtype.val hc
    change (sectionMap c).val ∈ data.row 0
    rw [he]
    exact data.port_mem_row (0, 0)
  exact section_notMem_row c 0 hp

/-- The compact clopen transversal is a proper subset. -/
theorem transversal_ne_univ : transversal ≠ univ := by
  intro h
  exact boundary_notMem_transversal (h.symm ▸ mem_univ _)

/-- The compact transversal is homeomorphic to the middle-thirds Cantor set. -/
def transversalHomeomorph : Horizontal ≃ₜ transversal where
  toFun c := ⟨sectionMap c, mem_range_self c⟩
  invFun x := projection x.val
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨c, hc⟩ := x.property
    apply Subtype.ext
    change sectionMap (projection x.val) = x.val
    rw [← hc]
    rfl
  continuous_toFun := continuous_sectionMap.subtype_mk _
  continuous_invFun := continuous_projection.comp continuous_subtype_val

instance : Nonempty Space := ⟨thinInclusion (data.boundaryPort 0)⟩

instance : Nontrivial Space := by
  refine ⟨⟨thinInclusion (data.boundaryPort 0),
    sectionMap (projection (thinInclusion (data.boundaryPort 0))), ?_⟩⟩
  intro h
  exact boundary_notMem_transversal ⟨_, h.symm⟩

/-- The boundary port and its section point cannot be separated by a clopen set. -/
theorem not_totallySeparatedSpace : ¬TotallySeparatedSpace Space := by
  intro h
  let := h
  let x := thinInclusion (data.boundaryPort 0)
  have hne : x ≠ sectionMap (projection x) := by
    intro he
    exact boundary_notMem_transversal ⟨_, he.symm⟩
  obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated hne
  have he := binary_factor U.boolIndicator ((continuous_boolIndicator_iff_isClopen U).mpr hU) x
  apply hy
  apply (U.mem_iff_boolIndicator _).mpr
  rw [← he]
  exact (U.mem_iff_boolIndicator _).mp hx

/-- The seed has a proper compact Cantor subset meeting every nonempty clopen. -/
theorem exists_compact_cantor_transversal :
    ∃ K : Set Space, IsCompact K ∧ K ≠ univ ∧ Nonempty (Horizontal ≃ₜ K) ∧
      ∀ U : Set Space, IsClopen U → U.Nonempty → (U ∩ K).Nonempty :=
  ⟨transversal, isCompact_transversal, transversal_ne_univ, ⟨transversalHomeomorph⟩,
    fun _ ↦ clopen_meets_transversal⟩

end TopologyByExample.ClopenTransversalSeed
