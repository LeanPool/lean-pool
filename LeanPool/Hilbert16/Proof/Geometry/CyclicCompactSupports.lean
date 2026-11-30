/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Topology.FiniteCompactSeparation

/-!
# Expanding compact cyclic supports into separated neighborhoods

Source: §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11B_CyclicCompactSupports. This supplies the finite separation step of the
cyclic neighborhood construction, including the cyclic exceptional edge indices.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Compact reference supports, before choosing open neighborhoods. Adjacent supports
may overlap. Source: the reference contour subdivision in §2.4, lines 269–280. -/
structure CompactSupports {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) where
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : Edge s → Set Plane
  /-- Compact support assigned to each saddle corner. -/
  corner : Edge s → Set Plane
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : Edge s → Set Plane
  incoming_compact : ∀ k, IsCompact (incoming k)
  corner_compact : ∀ k, IsCompact (corner k)
  outgoing_compact : ∀ k, IsCompact (outgoing k)
  vertex_mem : ∀ k, HostSectionGaps.vertexPoint d k ∈ corner k
  incoming_reference : ∀ k, ∀ t ∈
    Icc (D.sectionPosition (previous k)) (D.incomingCut (previous k)),
    HostSectionGaps.edgePoint d (previous k) t ∈ incoming k
  outgoing_reference : ∀ k, ∀ t ∈ Icc (D.outgoingCut k) (D.sectionPosition k),
    HostSectionGaps.edgePoint d k t ∈ outgoing k
  corner_incoming_reference : ∀ k, ∀ t ∈ Icc (D.incomingCut (previous k)) 1,
    HostSectionGaps.edgePoint d (previous k) t ∈ corner k
  corner_outgoing_reference : ∀ k, ∀ t ∈ Icc 0 (D.outgoingCut k),
    HostSectionGaps.edgePoint d k t ∈ corner k

/-- Expand compact cyclic supports within prescribed open neighborhoods, preserving
sectors and obtaining all closure exclusions required by the first-return proof.

Source: §2.4, lines 269–280, expanded finite separation step of
G11B_CyclicNeighborhoodGeometry. Proof: index incoming, corner, outgoing pieces by
Fin 3 × Edge s. The conflict relation lists the six required exclusions; the closed
obstacle is the section patch except at the initial incoming and final outgoing
pieces. Apply exists_finite_compact_separation. Its common open thickenings contain
the reference supports and stay inside the original neighborhoods. Retain the original
sectors, which lie in the corner supports. All nine exclusions are specializations
of the pair and obstacle conclusions. No trajectory or source existence is assumed.
-/
theorem CompactSupports.separate {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} (K : CompactSupports D) (N₀ : Neighborhoods D)
    (hsub : ∀ k, K.incoming k ⊆ N₀.incoming k ∧ K.corner k ⊆ N₀.corner k ∧
      K.outgoing k ⊆ N₀.outgoing k)
    (hsector : ∀ p ∈ D.parameters, ∀ k, N₀.sector p k ⊆ K.corner k)
    (P : Set Plane) (hP : IsClosed P)
    (hcc : ∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l))
    (hii : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l))
    (hoo : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l))
    (hic : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l))
    (hoc : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l))
    (hio : ∀ k l, k ≠ ChebyshevGeometry.next l →
      Disjoint (K.incoming k) (K.outgoing l))
    (hcP : ∀ k, Disjoint (K.corner k) P)
    (hiP : ∀ k, k ≠ ChebyshevGeometry.next (last s) → Disjoint (K.incoming k) P)
    (hoP : ∀ k, k ≠ last s → Disjoint (K.outgoing k) P) :
    ∃ N : Neighborhoods D,
      N.sector = N₀.sector ∧
      (∀ k, K.incoming k ⊆ N.incoming k ∧ K.corner k ⊆ N.corner k ∧
        K.outgoing k ⊆ N.outgoing k) ∧
      (∀ k, N.incoming k ⊆ N₀.incoming k ∧ N.corner k ⊆ N₀.corner k ∧
        N.outgoing k ⊆ N₀.outgoing k) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.corner k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.incoming l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.outgoing l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (closure (N.incoming k)) (closure (N.outgoing l))) ∧
      (∀ k, Disjoint (closure (N.corner k)) P) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) → Disjoint (closure (N.incoming k)) P) ∧
      (∀ k, k ≠ last s → Disjoint (closure (N.outgoing k)) P) := by
  classical
  let C : Fin 3 × Edge s → Set Plane := fun i ↦
    if i.1 = 0 then K.incoming i.2 else if i.1 = 1 then K.corner i.2 else K.outgoing i.2
  let O : Fin 3 × Edge s → Set Plane := fun i ↦
    if i.1 = 0 then N₀.incoming i.2 else if i.1 = 1 then N₀.corner i.2 else N₀.outgoing i.2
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
    rintro ⟨a, k⟩; fin_cases a <;> simp [O, N₀.incoming_open, N₀.corner_open,
      N₀.outgoing_open]
  have hCO : ∀ i, C i ⊆ O i := by
    rintro ⟨a, k⟩; fin_cases a
    · exact (hsub k).1
    · exact (hsub k).2.1
    · exact (hsub k).2.2
  have hF : ∀ i, IsClosed (F i) := by
    rintro ⟨a, k⟩; fin_cases a <;> simp only [F] <;> split_ifs <;>
      first | exact isClosed_empty | exact hP
  have hCF : ∀ i, Disjoint (C i) (F i) := by
    rintro ⟨a, k⟩; fin_cases a
    · change Disjoint (K.incoming k) (if k = ChebyshevGeometry.next (last s) then ∅ else P)
      split_ifs with h
      · exact disjoint_empty _
      · exact hiP k h
    · simpa [C, F] using hcP k
    · change Disjoint (K.outgoing k) (if k = last s then ∅ else P)
      split_ifs with h
      · exact disjoint_empty _
      · exact hoP k h
  have hconflict : ∀ i j, conflict i j → Disjoint (C i) (C j) := by
    rintro ⟨a, k⟩ ⟨b, l⟩
    fin_cases a <;> fin_cases b <;> simp only [C, conflict] <;> norm_num <;>
      first | exact hii k l | exact hic k l | exact hio k l |
        exact hcc k l | exact hoc k l | exact hoo k l
  obtain ⟨δ, hδ, hlocal, hpair⟩ :=
    Metric.exists_finite_compact_separation C O F conflict hC hO hCO hF hCF hconflict
  let N : Neighborhoods D := {
    incoming := fun k ↦ Metric.thickening δ (C (0, k))
    corner := fun k ↦ Metric.thickening δ (C (1, k))
    outgoing := fun k ↦ Metric.thickening δ (C (2, k))
    incoming_open := fun k ↦ (hlocal (0, k)).1
    corner_open := fun k ↦ (hlocal (1, k)).1
    outgoing_open := fun k ↦ (hlocal (2, k)).1
    vertex_mem := fun k ↦ (hlocal (1, k)).2.1 (K.vertex_mem k)
    incoming_reference := fun k t ht ↦ (hlocal (0, k)).2.1 (K.incoming_reference k t ht)
    outgoing_reference := fun k t ht ↦ (hlocal (2, k)).2.1 (K.outgoing_reference k t ht)
    corner_incoming_reference := fun k t ht ↦
      (hlocal (1, k)).2.1 (K.corner_incoming_reference k t ht)
    corner_outgoing_reference := fun k t ht ↦
      (hlocal (1, k)).2.1 (K.corner_outgoing_reference k t ht)
    sector := N₀.sector
    sector_open := N₀.sector_open
    sector_sub := fun p hp k ↦ (hsector p hp k).trans (hlocal (1, k)).2.1
    sector_avoids_vertex := N₀.sector_avoids_vertex }
  refine ⟨N, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(hlocal (0, k)).2.1, (hlocal (1, k)).2.1, (hlocal (2, k)).2.1⟩
  · intro k
    exact ⟨subset_closure.trans (hlocal (0, k)).2.2.1,
      subset_closure.trans (hlocal (1, k)).2.2.1,
      subset_closure.trans (hlocal (2, k)).2.2.1⟩
  · intro k l h; exact hpair (1, k) (1, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (0, k) (0, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (2, k) (2, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (0, k) (1, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (2, k) (1, l) (by simpa [conflict] using h)
  · intro k l h; exact hpair (0, k) (2, l) (by simpa [conflict] using h)
  · intro k; exact (hlocal (1, k)).2.2.2
  · intro k h; simpa [F, h] using (hlocal (0, k)).2.2.2
  · intro k h; simpa [F, h] using (hlocal (2, k)).2.2.2

end Hilbert16.HostCyclicPassage
