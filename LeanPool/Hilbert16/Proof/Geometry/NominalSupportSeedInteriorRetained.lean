/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeedInput
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeed
public import LeanPool.Hilbert16.Topology.FiniteCompactEnlargement

/-! # Interior margins for nominal corner supports

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This step enlarges only the corner supports. All regular supports and every
analytic witness remain fixed, including the nominal tube target containments.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Give nominal closed corner boxes strict interior margins by compact enlargement.

Source: §2.4, lines 253–280, omitted finite support-separation step.
DAG: G11B_NominalSupportSeedInteriorRetained.

Proof: the buffered closed section patch is compact, since its radius is smaller
than the last tube width and hence smaller than the original smooth section radius.
For each corner k, form the closed obstacle consisting of this patch and all incoming
and outgoing compact supports with indices different from k. Finiteness makes this
obstacle compact. The input separation clauses imply that corner k avoids it.
Apply finite compact enlargement to the corner supports, with the whole plane as
allowed domain and inequality of indices as the conflict relation. The resulting
compact corners contain the old ones in their interiors, remain mutually disjoint,
and avoid their obstacles. Keep the regular supports literally unchanged. This
preserves their reference arcs, their mutual separations, their patch exclusions,
and the nominal tube target containments. Monotonicity preserves the vertex and
corner reference tails; nominal closed-box containment now factors through the
interior inclusion. All remaining fields are exactly those of the supplied input.
No construction of charts or trajectories is assumed beyond that explicit input.
Return reflexive equalities of D,H,u,v: the enlargement changes only corner supports,
so additional evidence on the SAME moving boxes and local ball radii is transportable. -/
theorem NominalSupportSeedInput.toSeedRetained
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    (G : NominalSupportSeedInput D₀) : ∃ S : NominalSupportSeed D₀, S.D = G.D ∧ S.H = G.H ∧
      S.u = G.u ∧ S.v = G.v := by
  classical
  let P := (G.D.localData (last s)).crossSection.parametrization '' Icc (-G.buffer) G.buffer
  have hP : IsCompact P := by
    dsimp only [P]
    rw [(G.sections (last s)).2.1]
    apply isCompact_Icc.image_of_continuousOn
    apply (D₀.localData (last s)).crossSection.parametrization_smooth.continuousOn.mono
    have hb := G.buffer_width.trans (G.widths (last s))
    exact Icc_subset_Ioo (neg_lt_neg hb) hb
  let F : Edge s → Set Plane := fun k ↦ P ∪
    (⋃ l ∈ {l | l ≠ k}, G.K.incoming l) ∪ (⋃ l ∈ {l | l ≠ k}, G.K.outgoing l)
  have hF (k) : IsClosed (F k) := by
    apply IsCompact.isClosed
    exact (hP.union (Set.toFinite _ |>.isCompact_biUnion
      (fun l _ ↦ G.K.incoming_compact l))).union
      (Set.toFinite _ |>.isCompact_biUnion (fun l _ ↦ G.K.outgoing_compact l))
  have havoid (k) : Disjoint (G.K.corner k) (F k) := by
    apply Set.disjoint_left.mpr
    intro z hz hobs
    rcases hobs with (hp | hi) | ho
    · exact Set.disjoint_left.mp (G.corner_patch k) hz hp
    · obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp hi
      exact Set.disjoint_left.mp (G.incoming_corner l k hl) hzl hz
    · obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp ho
      exact Set.disjoint_left.mp (G.outgoing_corner l k hl) hzl hz
  obtain ⟨L, hlocal, hpair⟩ := Metric.exists_finite_compact_enlargement
    G.K.corner (fun _ ↦ univ) F (fun k l ↦ k ≠ l) G.K.corner_compact
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_univ _) hF havoid G.corner_corner
  have hsub (k) : G.K.corner k ⊆ L k := (hlocal k).2.1.trans interior_subset
  let K : CompactSupports G.D := {
    incoming := G.K.incoming
    outgoing := G.K.outgoing
    corner := L
    incoming_compact := G.K.incoming_compact
    outgoing_compact := G.K.outgoing_compact
    corner_compact := fun k ↦ (hlocal k).1
    vertex_mem := fun k ↦ hsub k (G.K.vertex_mem k)
    incoming_reference := G.K.incoming_reference
    outgoing_reference := G.K.outgoing_reference
    corner_incoming_reference := fun k t ht ↦ hsub k (G.K.corner_incoming_reference k t ht)
    corner_outgoing_reference := fun k t ht ↦ hsub k (G.K.corner_outgoing_reference k t ht) }
  refine ⟨{
    D := G.D, buffer := G.buffer, K := K, H := G.H
    u := G.u, v := G.v, speed := G.speed, A := G.A, B := G.B
    tube := G.tube, lo := G.lo, hi := G.hi, width := G.width
    parameters_sub := G.parameters_sub, parameters_open := G.parameters_open
    zero_mem := G.zero_mem, position := G.position, sections := G.sections
    buffer_pos := G.buffer_pos, buffer_width := G.buffer_width, widths := G.widths
    corner_corner := hpair
    incoming_incoming := G.incoming_incoming, outgoing_outgoing := G.outgoing_outgoing
    incoming_corner := ?_, outgoing_corner := ?_, incoming_outgoing := G.incoming_outgoing
    corner_patch := ?_, incoming_patch := G.incoming_patch, outgoing_patch := G.outgoing_patch
    charts := G.charts, tubes := G.tubes
    nominal_box_interior := fun k ↦ (G.nominal_box_subset k).trans (hlocal k).2.1 }, rfl,
      rfl, rfl, rfl⟩
  · intro k l hkl
    apply Disjoint.symm
    apply ((hlocal l).2.2.2).mono_right
    intro z hz
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k, hkl, hz⟩))
  · intro k l hkl
    apply Disjoint.symm
    apply ((hlocal l).2.2.2).mono_right
    intro z hz
    exact Or.inr (mem_iUnion₂.mpr ⟨k, hkl, hz⟩)
  · intro k
    apply ((hlocal k).2.2.2).mono_right
    exact fun _ hz ↦ Or.inl (Or.inl hz)

end Hilbert16.HostCyclicPassage
