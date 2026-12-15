/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportPreparation

/-! # Witness-preserving cyclic support conversion
Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Choose section radii below old radii, widths and buffer. Restrict parameters by hit
continuity; shrinkSections retains both local balls, charts, dimensions and hit functions,
hence gap. Construct the core with these equalities.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280.
DAG: G11B_NominalPreparationCoreWitness. -/
theorem NominalSupportPreparation.toCoreWitness
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    (G : NominalSupportPreparation D₀)
    (hhits : ∀ k, ContinuousOn (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContinuousOn (D₀.localData k).unstableCoordinate D₀.parameters) :
    ∃ G' : NominalSupportCore D₀,
      G'.D.parameters ⊆ G.D.parameters ∧
      G'.H = G.H ∧ G'.u = G.u ∧ G'.v = G.v ∧
      (∀ k, (G'.D.localData k).incoming.radius = (G.D.localData k).incoming.radius) ∧
      (∀ k, (G'.D.localData k).outgoing.radius = (G.D.localData k).outgoing.radius) ∧
      (∀ p ∈ G'.D.parameters, HostSectionGaps.gap G'.D p = HostSectionGaps.gap G.D p) := by
  let r : Edge s → ℝ := fun k ↦
    min (G.D.localData k).crossSection.radius (min (G.width k) G.buffer) / 2
  have hrmin (k : Edge s) :
      0 < min (G.D.localData k).crossSection.radius (min (G.width k) G.buffer) :=
    lt_min (G.D.localData k).crossSection.radius_pos
      (lt_min (G.tubes k).2.2.1 G.buffer_pos)
  have hr (k : Edge s) : 0 < r k := half_pos (hrmin k)
  have hrstrict (k : Edge s) :
      r k < min (G.D.localData k).crossSection.radius (min (G.width k) G.buffer) :=
    half_lt_self (hrmin k)
  have hrle (k : Edge s) : r k ≤ (G.D.localData k).crossSection.radius :=
    (hrstrict k).le.trans (min_le_left _ _)
  have hrwidth (k : Edge s) : r k < G.width k :=
    (hrstrict k).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrbuffer (k : Edge s) : r k < G.buffer :=
    (hrstrict k).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcontinuous : ∀ k,
      ContinuousOn (G.D.localData k).stableCoordinate G.D.parameters ∧
      ContinuousOn (G.D.localData k).unstableCoordinate G.D.parameters := by
    intro k
    exact ⟨((hhits k).1.mono G.parameters_sub).congr
        (fun p hp ↦ ((G.sections k).2.2.2 p hp).1),
      ((hhits k).2.mono G.parameters_sub).congr
        (fun p hp ↦ ((G.sections k).2.2.2 p hp).2)⟩
  obtain ⟨W, hW, h0, hsub, hcoordinates⟩ := G.D.exists_hitNeighborhood hcontinuous r hr
  let D' := G.D.shrinkSections W hW h0 hsub r hr hrle hcoordinates
  let N' : Neighborhoods D' := {
    incoming := G.N.incoming
    corner := G.N.corner
    outgoing := G.N.outgoing
    incoming_open := G.N.incoming_open
    corner_open := G.N.corner_open
    outgoing_open := G.N.outgoing_open
    vertex_mem := G.N.vertex_mem
    incoming_reference := G.N.incoming_reference
    outgoing_reference := G.N.outgoing_reference
    corner_incoming_reference := G.N.corner_incoming_reference
    corner_outgoing_reference := G.N.corner_outgoing_reference
    sector := G.N.sector
    sector_open := fun p hp ↦ G.N.sector_open p (hsub hp)
    sector_sub := fun p hp ↦ G.N.sector_sub p (hsub hp)
    sector_avoids_vertex := fun p hp ↦ G.N.sector_avoids_vertex p (hsub hp) }
  let K' : CompactSupports D' := {
    incoming := G.K.incoming
    corner := G.K.corner
    outgoing := G.K.outgoing
    incoming_compact := G.K.incoming_compact
    corner_compact := G.K.corner_compact
    outgoing_compact := G.K.outgoing_compact
    vertex_mem := G.K.vertex_mem
    incoming_reference := G.K.incoming_reference
    outgoing_reference := G.K.outgoing_reference
    corner_incoming_reference := G.K.corner_incoming_reference
    corner_outgoing_reference := G.K.corner_outgoing_reference }
  let tube' := fun e ↦
    (G.tube e).restrOpen (Prod.fst ⁻¹' W) (hW.preimage continuous_fst)
  refine ⟨{
    D := D', N := N', buffer := G.buffer, K := K', H := G.H
    u := G.u, v := G.v, speed := G.speed, A := G.A, B := G.B
    tube := tube', lo := G.lo, hi := G.hi, width := G.width
    parameters_sub := hsub.trans G.parameters_sub
    parameters_open := hW, zero_mem := h0, position := G.position
    sections := fun k ↦ ⟨(hrle k).trans (G.sections k).1, (G.sections k).2.1,
      (G.sections k).2.2.1, fun p hp ↦ (G.sections k).2.2.2 p (hsub hp)⟩
    buffer_pos := G.buffer_pos, radius_buffer := hrbuffer (last s)
    buffer_width := G.buffer_width, widths := fun k ↦ ⟨hrwidth k, G.widths k⟩
    support_sub := G.support_sub
    corner_corner := G.corner_corner, incoming_incoming := G.incoming_incoming
    outgoing_outgoing := G.outgoing_outgoing, incoming_corner := G.incoming_corner
    outgoing_corner := G.outgoing_corner, incoming_outgoing := G.incoming_outgoing
    corner_patch := G.corner_patch, incoming_patch := G.incoming_patch
    outgoing_patch := G.outgoing_patch
    charts := ?_, tubes := ?_ }, hsub, rfl, rfl, rfl,
    (fun _ ↦ rfl), (fun _ ↦ rfl), (fun _ _ ↦ rfl)⟩
  · intro k
    obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hinface, houtface, hquad⟩ :=
      G.charts k
    exact ⟨hu, hv, hs, fun p hp ↦ hbox p (hsub hp),
      hH.mono (Set.prod_mono hsub Subset.rfl),
      hHi.mono (fun z hz ↦ ⟨hsub hz.1, hz.2⟩),
      hA.mono (Set.prod_mono hsub Subset.rfl),
      hB.mono (Set.prod_mono hsub Subset.rfl),
      fun p hp ↦ hfield p (hsub hp), hinface, houtface, hquad⟩
  · intro e
    obtain ⟨hl, hh, hw, hsource, ht, hti, hforward, hback, hbase, hstart, hode⟩ :=
      G.tubes e
    have hsource' : (tube' e).source =
        W ×ˢ (Ioo (G.lo e) (G.hi e) ×ˢ Ioo (-G.width e) (G.width e)) := by
      change (G.tube e).source ∩ (Prod.fst ⁻¹' W) = _
      rw [hsource]
      ext z
      constructor
      · exact fun hz ↦ ⟨hz.2, hz.1.2⟩
      · exact fun hz ↦ ⟨⟨hsub hz.1, hz.2⟩, hz.1⟩
    refine ⟨hl, hh, hw, hsource', ht.mono inter_subset_left,
      hti.mono inter_subset_left, fun z hz ↦ hforward z hz.1,
      fun z hz ↦ hback z hz.1, ?_,
      fun p hp r hr ↦ hstart p (hsub hp) r hr,
      fun p hp t ht r hr ↦ hode p (hsub hp) t ht r hr⟩
    intro z hz
    have hzT := hbase z hz
    change (0, z) ∈ (G.tube e).target ∩
      (G.tube e).symm ⁻¹' (Prod.fst ⁻¹' W)
    exact ⟨hzT, by change ((G.tube e).symm (0, z)).1 ∈ W; rw [hback _ hzT]; exact h0⟩

end Hilbert16.HostCyclicPassage
