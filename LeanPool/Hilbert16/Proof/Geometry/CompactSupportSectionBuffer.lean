/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.CyclicCompactSupports
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeIncidence

/-! # A reserved section patch for arbitrary compact cyclic supports

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
The argument applies after the corner supports have acquired their nominal chart boxes.
Only compactness, the nonincidence exclusions and continuity of the fixed section are used.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

private theorem small_closed_section_patch {E : Type*} [TopologicalSpace E]
    (parametrization : ℝ → E) (hcont : ContinuousAt parametrization 0)
    (M : Set E) (hM : IsClosed M) (hzero : parametrization 0 ∉ M)
    (radius bound : ℝ) (hrad : 0 < radius) (hbound : 0 < bound) :
    ∃ b : ℝ, 0 < b ∧ b < bound ∧ b < radius ∧ parametrization '' Icc (-b) b ⊆ Mᶜ := by
  have havoid : parametrization ⁻¹' Mᶜ ∈ 𝓝 (0 : ℝ) :=
    hcont.preimage_mem_nhds (hM.isOpen_compl.mem_nhds hzero)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp havoid
  let b := min r (min bound radius) / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith [min_le_left r (min bound radius)]
  have hbB : b < bound := by
    dsimp [b]
    linarith [min_le_right r (min bound radius), min_le_left bound radius]
  have hbS : b < radius := by
    dsimp [b]
    linarith [min_le_right r (min bound radius), min_le_right bound radius]
  have hpatch : parametrization '' Icc (-b) b ⊆ Mᶜ := by
    rintro p ⟨x, hx, rfl⟩
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact ⟨b, hb, hbB, hbS, hpatch⟩

private theorem next_edge_ne_self {s : ℕ} (e : Edge s) :
    ChebyshevGeometry.next e ≠ e := by
  intro he
  have hh := congrArg Fin.val he
  change (e.val + 1) % ChebyshevGeometry.size s = e.val at hh
  have hs : 2 ≤ ChebyshevGeometry.size s := by unfold ChebyshevGeometry.size; omega
  have he : e.val < ChebyshevGeometry.size s := e.isLt
  by_cases hlt : e.val + 1 < ChebyshevGeometry.size s
  · rw [Nat.mod_eq_of_lt hlt] at hh
    omega
  · have heq : e.val + 1 = ChebyshevGeometry.size s := by omega
    rw [heq, Nat.mod_self] at hh
    omega

private theorem outside_nonincident_pieces {ι F : Type*}
    (incoming outgoing corner : ι → Set F) {i j : ι} (hne : i ≠ j) {z : F}
    (hin : z ∈ incoming i) (hout : z ∈ outgoing j)
    (hii : ∀ k l, k ≠ l → Disjoint (incoming k) (incoming l))
    (hoo : ∀ k l, k ≠ l → Disjoint (outgoing k) (outgoing l))
    (hic : ∀ k l, k ≠ l → Disjoint (incoming k) (corner l))
    (hoc : ∀ k l, k ≠ l → Disjoint (outgoing k) (corner l)) :
    z ∉ (⋃ k, corner k) ∪ (⋃ k, ⋃ (_ : k ≠ i), incoming k) ∪
      (⋃ k, ⋃ (_ : k ≠ j), outgoing k) := by
  rintro ((hz | hz) | hz)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases he : k = i
    · subst k
      exact Set.disjoint_left.mp (hoc j i hne.symm) hout hk
    · exact Set.disjoint_left.mp (hic i k (Ne.symm he)) hin hk
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    obtain ⟨hki, hmem⟩ := mem_iUnion.mp hk
    exact Set.disjoint_left.mp (hii k i hki) hmem hin
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    obtain ⟨hkj, hmem⟩ := mem_iUnion.mp hk
    exact Set.disjoint_left.mp (hoo k j hkj) hmem hout

private theorem compact_nonincident_pieces {ι F : Type*} [Finite ι] [TopologicalSpace F]
    (incoming outgoing corner : ι → Set F) (i j : ι)
    (hin : ∀ k, IsCompact (incoming k)) (hout : ∀ k, IsCompact (outgoing k))
    (hc : ∀ k, IsCompact (corner k)) :
    IsCompact ((⋃ k, corner k) ∪ (⋃ k, ⋃ (_ : k ≠ i), incoming k) ∪
      (⋃ k, ⋃ (_ : k ≠ j), outgoing k)) := by
  have excluded (pieces : ι → Set F) (h : ∀ k, IsCompact (pieces k)) (endpoint : ι) :
      IsCompact (⋃ k, ⋃ (_ : k ≠ endpoint), pieces k) := by
    apply isCompact_iUnion
    intro k
    classical
    rw [iUnion_eq_if]
    split_ifs
    · exact h k
    · exact isCompact_empty
  exact ((isCompact_iUnion hc).union (excluded incoming hin i)).union (excluded outgoing hout j)

/-- Reserve a closed patch on any physical section, below any prescribed positive bound.

Source: §2.4, lines 253–280, finite separation in the omitted neighborhood construction.
DAG: G11B_CompactSupportSectionBuffer.

Proof: the section origin on edge e belongs to the outgoing support at e and the incoming
support at next e. These indices differ, including when s=0. For each corner, at least one
of those two supports is nonincident, so the origin cannot belong to that corner. Incoming
and outgoing pairwise separation exclude all other regular supports. The finite union of
these forbidden compact sets is closed. Continuity of the section at zero gives an open
interval avoiding it. Halve the minimum of its radius, the original section radius and the
prescribed positive bound to obtain a closed patch with strict margins. No property of the
field, a tube, or a perturbed orbit is required. -/
theorem CompactSupports.exists_section_buffer
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} (K : CompactSupports D) (e : Edge s)
    (bound : ℝ) (hbound : 0 < bound)
    (hii : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l))
    (hoo : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l))
    (hic : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l))
    (hoc : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)) :
    ∃ b : ℝ, 0 < b ∧ b < bound ∧ b < (D.localData e).crossSection.radius ∧
      (∀ k, Disjoint (K.corner k)
        ((D.localData e).crossSection.parametrization '' Icc (-b) b)) ∧
      (∀ k, k ≠ ChebyshevGeometry.next e → Disjoint (K.incoming k)
        ((D.localData e).crossSection.parametrization '' Icc (-b) b)) ∧
      (∀ k, k ≠ e → Disjoint (K.outgoing k)
        ((D.localData e).crossSection.parametrization '' Icc (-b) b)) := by
  have hnext := next_edge_ne_self e
  let z := edgePoint d e (D.sectionPosition e)
  have hin : z ∈ K.incoming (ChebyshevGeometry.next e) := by
    have hh := K.incoming_reference (ChebyshevGeometry.next e)
      (D.sectionPosition e)
    simpa only [previous_next] using hh (by
      simpa only [previous_next, Set.mem_Icc] using
        And.intro (le_refl (D.sectionPosition e)) (D.incomingCut_mem e).1.le)
  have hout : z ∈ K.outgoing e :=
    K.outgoing_reference e _ ⟨(D.outgoingCut_mem e).2.le, le_rfl⟩
  let M : Set Plane := (⋃ k, K.corner k) ∪
    (⋃ k, ⋃ (_ : k ≠ ChebyshevGeometry.next e), K.incoming k) ∪
    (⋃ k, ⋃ (_ : k ≠ e), K.outgoing k)
  have hM : IsCompact M :=
    compact_nonincident_pieces K.incoming K.outgoing K.corner (ChebyshevGeometry.next e) e
      K.incoming_compact K.outgoing_compact K.corner_compact
  have hz : z ∉ M :=
    outside_nonincident_pieces K.incoming K.outgoing K.corner hnext hin hout hii hoo hic hoc
  let S := (D.localData e).crossSection
  have hs : ContinuousAt S.parametrization 0 :=
    S.parametrization_smooth.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr S.radius_pos, S.radius_pos⟩)
  obtain ⟨b, hb, hbB, hbS, hpatch⟩ :=
    small_closed_section_patch S.parametrization hs M hM.isClosed
      (by simpa only [S, D.section_origin] using hz) S.radius bound S.radius_pos hbound
  refine ⟨b, hb, hbB, hbS, ?_, ?_, ?_⟩
  · intro k
    exact Set.disjoint_left.mpr (fun p hp hsec ↦ hpatch hsec
      (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hp⟩))))
  · intro k hk
    exact Set.disjoint_left.mpr (fun p hp hsec ↦ hpatch hsec
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hp⟩⟩))))
  · intro k hk
    exact Set.disjoint_left.mpr (fun p hp hsec ↦ hpatch hsec
      (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hp⟩⟩)))

end Hilbert16.HostCyclicPassage
