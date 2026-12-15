/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportEnlargement

/-! # Witness-preserving cyclic support conversion
Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Apply finite compact enlargement inside existing neighborhoods and nominal tube targets,
with the buffered patch as forbidden set. Retain all D, charts and dimensions literally, and
expose their equalities.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280.
DAG: G11B_NominalCoreEnlargementWitness. -/
theorem NominalSupportCore.enlargeWitness {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} (G : NominalSupportCore D₀) :
    ∃ G' : NominalSupportGeometry D₀,
      G'.D.parameters ⊆ G.D.parameters ∧
      G'.H = G.H ∧ G'.u = G.u ∧ G'.v = G.v ∧
      (∀ k, (G'.D.localData k).incoming.radius = (G.D.localData k).incoming.radius) ∧
      (∀ k, (G'.D.localData k).outgoing.radius = (G.D.localData k).outgoing.radius) ∧
      (∀ p ∈ G'.D.parameters, HostSectionGaps.gap G'.D p = HostSectionGaps.gap G.D p) := by
  classical
  let K := G.K
  let N₀ := G.N
  let P := (G.D.localData (last s)).crossSection.parametrization '' Icc (-G.buffer) G.buffer
  have hP : IsClosed P := by
    dsimp only [P]
    rw [(G.sections (last s)).2.1]
    apply IsCompact.isClosed
    apply isCompact_Icc.image_of_continuousOn
    apply (D₀.localData (last s)).crossSection.parametrization_smooth.continuousOn.mono
    have hb := G.buffer_width.trans (G.widths (last s)).2
    exact Icc_subset_Ioo (neg_lt_neg hb) hb
  let Tube : Edge s → Set Plane := fun e ↦ {z | ((0 : Parameters s), z) ∈ (G.tube e).target}
  have hTube : ∀ e, IsOpen (Tube e) := fun e ↦
    (G.tube e).open_target.preimage (continuous_const.prodMk continuous_id)
  let C : Fin 3 × Edge s → Set Plane := fun i ↦
    if i.1 = 0 then K.incoming i.2 else if i.1 = 1 then K.corner i.2 else K.outgoing i.2
  let O : Fin 3 × Edge s → Set Plane := fun i ↦
    if i.1 = 0 then N₀.incoming i.2 ∩ Tube (previous i.2)
    else if i.1 = 1 then N₀.corner i.2 else N₀.outgoing i.2 ∩ Tube i.2
  let F : Fin 3 × Edge s → Set Plane := fun i ↦
    if i.1 = 0 then (if i.2 = ChebyshevGeometry.next (last s) then ∅ else P)
    else if i.1 = 1 then P else (if i.2 = last s then ∅ else P)
  let conflict : (Fin 3 × Edge s) → (Fin 3 × Edge s) → Prop := fun i j ↦
    if i.1 = 0 then
      if j.1 = 2 then i.2 ≠ ChebyshevGeometry.next j.2 else i.2 ≠ j.2
    else if i.1 = 1 then j.1 = 1 ∧ i.2 ≠ j.2
    else (j.1 = 1 ∨ j.1 = 2) ∧ i.2 ≠ j.2
  have hC : ∀ i, IsCompact (C i) := by
    rintro ⟨a, k⟩; fin_cases a <;> simp [C, K.incoming_compact, K.corner_compact,
      K.outgoing_compact]
  have hO : ∀ i, IsOpen (O i) := by
    rintro ⟨a, k⟩
    fin_cases a
    · exact (N₀.incoming_open k).inter (hTube (previous k))
    · exact N₀.corner_open k
    · exact (N₀.outgoing_open k).inter (hTube k)
  have hCO : ∀ i, C i ⊆ O i := by
    rintro ⟨a, k⟩
    fin_cases a
    · intro z hz
      refine ⟨(G.support_sub k).1 hz, ?_⟩
      apply (G.tubes (previous k)).2.2.2.2.2.2.2.2.1 z
      exact Or.inr (by simpa [C, K] using hz)
    · exact (G.support_sub k).2.1
    · intro z hz
      exact ⟨(G.support_sub k).2.2 hz,
        (G.tubes k).2.2.2.2.2.2.2.2.1 z (Or.inl hz)⟩
  have hF : ∀ i, IsClosed (F i) := by
    rintro ⟨a, k⟩; fin_cases a <;> simp only [F] <;> split_ifs <;>
      first | exact isClosed_empty | exact hP
  have hCF : ∀ i, Disjoint (C i) (F i) := by
    rintro ⟨a, k⟩; fin_cases a
    · change Disjoint (K.incoming k) (if k = ChebyshevGeometry.next (last s) then ∅ else P)
      split_ifs with h
      · exact disjoint_empty _
      · exact G.incoming_patch k h
    · simpa [C, F] using G.corner_patch k
    · change Disjoint (K.outgoing k) (if k = last s then ∅ else P)
      split_ifs with h
      · exact disjoint_empty _
      · exact G.outgoing_patch k h
  have hconflict : ∀ i j, conflict i j → Disjoint (C i) (C j) := by
    rintro ⟨a, k⟩ ⟨b, l⟩
    fin_cases a <;> fin_cases b <;> simp only [C, conflict] <;> norm_num <;>
      first | exact G.incoming_incoming k l | exact G.incoming_corner k l |
        exact G.incoming_outgoing k l | exact G.corner_corner k l |
        exact G.outgoing_corner k l | exact G.outgoing_outgoing k l
  obtain ⟨L, hlocal, hpair⟩ :=
    Metric.exists_finite_compact_enlargement C O F conflict hC hO hCO hF hCF hconflict
  have hCL (i) : C i ⊆ L i := (hlocal i).2.1.trans interior_subset
  let K' : CompactSupports G.D := {
    incoming := fun k ↦ L (0, k)
    corner := fun k ↦ L (1, k)
    outgoing := fun k ↦ L (2, k)
    incoming_compact := fun k ↦ (hlocal (0, k)).1
    corner_compact := fun k ↦ (hlocal (1, k)).1
    outgoing_compact := fun k ↦ (hlocal (2, k)).1
    vertex_mem := fun k ↦ hCL (1, k) (K.vertex_mem k)
    incoming_reference := fun k t ht ↦ hCL (0, k) (K.incoming_reference k t ht)
    outgoing_reference := fun k t ht ↦ hCL (2, k) (K.outgoing_reference k t ht)
    corner_incoming_reference := fun k t ht ↦ hCL (1, k) (K.corner_incoming_reference k t ht)
    corner_outgoing_reference := fun k t ht ↦ hCL (1, k) (K.corner_outgoing_reference k t ht) }
  refine ⟨{
    D := G.D, N := G.N, buffer := G.buffer, K := K', H := G.H
    u := G.u, v := G.v, speed := G.speed, A := G.A, B := G.B
    tube := G.tube, lo := G.lo, hi := G.hi, width := G.width
    parameters_sub := G.parameters_sub, parameters_open := G.parameters_open
    zero_mem := G.zero_mem, position := G.position, sections := G.sections
    buffer_pos := G.buffer_pos, radius_buffer := G.radius_buffer
    buffer_width := G.buffer_width, widths := G.widths
    support_sub := ?_
    corner_corner := ?_, incoming_incoming := ?_, outgoing_outgoing := ?_
    incoming_corner := ?_, outgoing_corner := ?_, incoming_outgoing := ?_
    corner_patch := ?_, incoming_patch := ?_, outgoing_patch := ?_
    incoming_interior := ?_, outgoing_interior := ?_, charts := ?_, tubes := ?_ },
      Subset.rfl, rfl, rfl, rfl,
    (fun _ ↦ rfl), (fun _ ↦ rfl), (fun _ _ ↦ rfl)⟩
  · intro k
    exact ⟨fun z hz ↦ ((hlocal (0, k)).2.2.1 hz).1,
      (hlocal (1, k)).2.2.1, fun z hz ↦ ((hlocal (2, k)).2.2.1 hz).1⟩
  · intro k l h; exact hpair (1, k) (1, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (0, k) (0, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (2, k) (2, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (0, k) (1, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (2, k) (1, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (0, k) (2, l) (by simpa [conflict] using h)
  · intro k; exact (hlocal (1, k)).2.2.2
  · intro k h; simpa [F, h] using (hlocal (0, k)).2.2.2
  · intro k h; simpa [F, h] using (hlocal (2, k)).2.2.2
  · intro k t ht
    exact (hlocal (0, k)).2.1 (K.incoming_reference k t ht)
  · intro k t ht
    exact (hlocal (2, k)).2.1 (K.outgoing_reference k t ht)
  · intro k
    obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hinface, houtface, hquad⟩ := G.charts k
    refine ⟨hu, hv, hs, ?_, hH, hHi, hA, hB, hfield, hinface, houtface, hquad⟩
    intro p hp
    obtain ⟨hsource, hzero, hcorner, hsector⟩ := hbox p hp
    exact ⟨hsource, hzero, hcorner.trans (hCL (1, k)), hsector⟩
  · intro e
    obtain ⟨hl, hh, hw, hsource, ht, hti, hforward, hback, hbase, hstart, hode⟩ := G.tubes e
    refine ⟨hl, hh, hw, hsource, ht, hti, hforward, hback, ?_, hstart, hode⟩
    intro z hz
    rcases hz with hz | hz
    · exact ((hlocal (2, e)).2.2.1 hz).2
    · simpa [Tube] using ((hlocal (0, ChebyshevGeometry.next e)).2.2.1 hz).2

end Hilbert16.HostCyclicPassage
