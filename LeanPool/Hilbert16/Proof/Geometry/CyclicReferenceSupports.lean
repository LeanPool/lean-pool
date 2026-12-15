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

/-! # Compact reference portions of the cyclic source contour

Source: §2.4, lines 269–280, expanding the reference-contour subdivision omitted
in the source. These supports contain only reference arcs. Enlarging them to contain
moving saddle boxes and regular orbit pieces remains a separate analytic obligation.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}

/-- Reference supports with all nonincidence exclusions and a buffered initial section.
Source: §2.4, the finite cyclic subdivision before perturbing the orbits. -/
structure ReferenceSupportData (D : HostSectionGaps.Data d T) where
  /-- Chosen compact sets supporting the local trajectory pieces. -/
  supports : CompactSupports D
  /-- Positive margin between the chosen section patch and its boundary. -/
  buffer : ℝ
  buffer_pos : 0 < buffer
  buffer_lt : buffer < (D.localData (last s)).crossSection.radius
  corner_corner : ∀ k l, k ≠ l → Disjoint (supports.corner k) (supports.corner l)
  incoming_incoming : ∀ k l, k ≠ l → Disjoint (supports.incoming k) (supports.incoming l)
  outgoing_outgoing : ∀ k l, k ≠ l → Disjoint (supports.outgoing k) (supports.outgoing l)
  incoming_corner : ∀ k l, k ≠ l → Disjoint (supports.incoming k) (supports.corner l)
  outgoing_corner : ∀ k l, k ≠ l → Disjoint (supports.outgoing k) (supports.corner l)
  incoming_outgoing : ∀ k l, k ≠ ChebyshevGeometry.next l →
    Disjoint (supports.incoming k) (supports.outgoing l)
  corner_patch : ∀ k, Disjoint (supports.corner k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  incoming_patch : ∀ k, k ≠ ChebyshevGeometry.next (last s) →
    Disjoint (supports.incoming k)
      ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  outgoing_patch : ∀ k, k ≠ last s → Disjoint (supports.outgoing k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)

/-- The original closed reference arcs have all required nonincidence separations.

Source: §2.4, lines 269–280, support-construction steps 1 and 5. Proof: use the
closed intervals from section to incoming cut, outgoing cut to section, and the two
tails incident to each corner. Their images are compact. The closed-edge incidence
lemma reduces intersections to equal edge parameters or a common endpoint. Strict
ordering of the two cuts and the section excludes every forbidden intersection.
The finite union of middle supports is compact and avoids the initial section origin.
Continuity of that section gives a closed parameter interval in its complement,
strictly smaller than the original section radius. No perturbed path is asserted.
-/
theorem referenceSupportData (D : HostSectionGaps.Data d T) :
    Nonempty (ReferenceSupportData D) := by
  let c := edgePoint d
  have hb (e : Edge s) :
      0 < D.outgoingCut e ∧ D.outgoingCut e < D.sectionPosition e ∧
      D.sectionPosition e < D.incomingCut e ∧ D.incomingCut e < 1 :=
    ⟨(D.outgoingCut_mem e).1, (D.outgoingCut_mem e).2,
      (D.incomingCut_mem e).1, (D.incomingCut_mem e).2⟩
  have hc (e : Edge s) : ContinuousOn (c e) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.continuousAt.comp
      (d.labeling.geometry.edge_smooth e t ht).continuousAt).continuousWithinAt
  have compact (e : Edge s) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
      IsCompact (c e '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn ((hc e).mono (Icc_subset_Icc ha hb))
  let K : CompactSupports D := {
    incoming := fun k ↦ c (previous k) ''
      Icc (D.sectionPosition (previous k)) (D.incomingCut (previous k))
    corner := fun k ↦ (c (previous k) '' Icc (D.incomingCut (previous k)) 1) ∪
      (c k '' Icc 0 (D.outgoingCut k))
    outgoing := fun k ↦ c k '' Icc (D.outgoingCut k) (D.sectionPosition k)
    incoming_compact := fun k ↦ compact _ _ _
      (D.sectionPosition_mem _).1.le (D.incomingCut_mem _).2.le
    corner_compact := fun k ↦ (compact _ _ _
      (le_trans (D.sectionPosition_mem _).1.le (D.incomingCut_mem _).1.le) le_rfl).union
        (compact _ _ _ le_rfl ((D.outgoingCut_mem _).2.le.trans (D.sectionPosition_mem _).2.le))
    outgoing_compact := fun k ↦ compact _ _ _
      (D.outgoingCut_mem _).1.le (D.sectionPosition_mem _).2.le
    vertex_mem := fun k ↦ Or.inr ⟨0, ⟨le_rfl, (D.outgoingCut_mem k).1.le⟩,
      by simp only [c, edgePoint, vertexPoint, d.labeling.geometry.edge_start]⟩
    incoming_reference := fun _ t ht ↦ ⟨t, ht, rfl⟩
    outgoing_reference := fun _ t ht ↦ ⟨t, ht, rfl⟩
    corner_incoming_reference := fun _ t ht ↦ Or.inl ⟨t, ht, rfl⟩
    corner_outgoing_reference := fun _ t ht ↦ Or.inr ⟨t, ht, rfl⟩ }
  have same {e f : Edge s} {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
      (hu : u ∈ Icc (0 : ℝ) 1) (h : c e t = c f u) : e = f ∧ t = u := by
    rcases edgePoint_eq_cases d ⟨ht.1.le, ht.2.le⟩ hu h with h | h | h
    · exact h
    · exact False.elim (ne_of_gt ht.1 h.1)
    · exact False.elim (ne_of_lt ht.2 h.1)
  have hii : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ ⟨u, hu, heq⟩
    have h := same (show t ∈ Ioo (0 : ℝ) 1 by
        have := hb (previous k); constructor <;> linarith [ht.1, ht.2])
      (show u ∈ Icc (0 : ℝ) 1 by
          have := hb (previous l); constructor <;> linarith [hu.1, hu.2]) heq.symm
    exact hkl (by simpa using congrArg ChebyshevGeometry.next h.1)
  have hoo : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ ⟨u, hu, heq⟩
    exact hkl (same (by have := hb k; constructor <;> linarith [ht.1, ht.2])
      (by have := hb l; constructor <;> linarith [hu.1, hu.2]) heq.symm).1
  have hio : ∀ k l, k ≠ ChebyshevGeometry.next l →
      Disjoint (K.incoming k) (K.outgoing l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ ⟨u, hu, heq⟩
    have h := same (show t ∈ Ioo (0 : ℝ) 1 by
        have := hb (previous k); constructor <;> linarith [ht.1, ht.2])
      (show u ∈ Icc (0 : ℝ) 1 by have := hb l; constructor <;> linarith [hu.1, hu.2]) heq.symm
    exact hkl (by simpa using congrArg ChebyshevGeometry.next h.1)
  have hic : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
    · have h := same (show t ∈ Ioo (0 : ℝ) 1 by
        have := hb (previous k); constructor <;> linarith [ht.1, ht.2])
        (show u ∈ Icc (0 : ℝ) 1 by
          have := hb (previous l); constructor <;> linarith [hu.1, hu.2]) heq.symm
      exact hkl (by simpa using congrArg ChebyshevGeometry.next h.1)
    · obtain ⟨he, htu⟩ := same (by have := hb (previous k); constructor <;> linarith [ht.1, ht.2])
        (by have := hb l; constructor <;> linarith [hu.1, hu.2]) heq.symm
      rw [he] at ht
      have := hb l
      linarith [ht.1, hu.2]
  have hoc : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
    · obtain ⟨he, htu⟩ := same (by have := hb k; constructor <;> linarith [ht.1, ht.2])
        (by have := hb (previous l); constructor <;> linarith [hu.1, hu.2]) heq.symm
      rw [he] at ht
      have := hb (previous l)
      linarith [ht.2, hu.1]
    · exact hkl (same (by have := hb k; constructor <;> linarith [ht.1, ht.2])
        (by have := hb l; constructor <;> linarith [hu.1, hu.2]) heq.symm).1
  have hcc : ∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
    · have hk := hb (previous k); have hl := hb (previous l)
      rcases edgePoint_eq_cases d (by constructor <;> linarith [ht.1, ht.2])
        (by constructor <;> linarith [hu.1, hu.2]) heq.symm with h | h | h
      · exact hkl (by simpa using congrArg ChebyshevGeometry.next h.1)
      · linarith [ht.1, h.1]
      · linarith [hu.1, h.2.1]
    · have hk := hb (previous k); have hl := hb l
      rcases edgePoint_eq_cases d (by constructor <;> linarith [ht.1, ht.2])
        (by constructor <;> linarith [hu.1, hu.2]) heq.symm with h | h | h
      · rw [h.1] at ht; have := hb l; linarith [ht.1, hu.2, h.2]
      · linarith [ht.1, h.1]
      · exact hkl (by simpa using h.2.2)
    · have hk := hb k; have hl := hb (previous l)
      rcases edgePoint_eq_cases d (by constructor <;> linarith [ht.1, ht.2])
        (by constructor <;> linarith [hu.1, hu.2]) heq.symm with h | h | h
      · rw [h.1] at ht; have := hb (previous l); linarith [ht.2, hu.1, h.2]
      · exact hkl (by simpa using h.2.2)
      · linarith [ht.2, h.1]
    · have hk := hb k; have hl := hb l
      rcases edgePoint_eq_cases d (by constructor <;> linarith [ht.1, ht.2])
        (by constructor <;> linarith [hu.1, hu.2]) heq.symm with h | h | h
      · exact hkl h.1
      · linarith [hu.2, h.2.1]
      · linarith [ht.2, h.1]
  -- A compact obstacle collects exactly the supports that must avoid the initial patch.
  let M := (⋃ k, K.corner k) ∪
    (⋃ k ∈ {k | k ≠ ChebyshevGeometry.next (last s)}, K.incoming k) ∪
    (⋃ k ∈ {k | k ≠ last s}, K.outgoing k)
  have hM : IsCompact M := by
    exact ((isCompact_iUnion K.corner_compact).union
      (Set.toFinite _ |>.isCompact_biUnion (fun k _ ↦ K.incoming_compact k))).union
      (Set.toFinite _ |>.isCompact_biUnion (fun k _ ↦ K.outgoing_compact k))
  have hbase : c (last s) (D.sectionPosition (last s)) ∉ M := by
    have hin : c (last s) (D.sectionPosition (last s)) ∈
        K.incoming (ChebyshevGeometry.next (last s)) := by
      refine ⟨D.sectionPosition (last s), ?_, ?_⟩
      · simpa only [previous_next, Set.mem_Icc] using
          And.intro (le_refl (D.sectionPosition (last s))) (D.incomingCut_mem (last s)).1.le
      · simp only [previous_next]
    have hout : c (last s) (D.sectionPosition (last s)) ∈ K.outgoing (last s) :=
      ⟨_, ⟨(D.outgoingCut_mem _).2.le, le_rfl⟩, rfl⟩
    rintro ((hz | hz) | hz)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      rcases hk with ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
      · obtain ⟨he, htu⟩ := same (D.sectionPosition_mem _) (by
          have := hb (previous k); constructor <;> linarith [hu.1, hu.2]) heq.symm
        rw [← he] at hu; have := hb (last s); linarith [hu.1]
      · obtain ⟨he, htu⟩ := same (D.sectionPosition_mem _) (by
          have := hb k; constructor <;> linarith [hu.1, hu.2]) heq.symm
        rw [← he] at hu; have := hb (last s); linarith [hu.2]
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      obtain ⟨hne, hmem⟩ := mem_iUnion.mp hk
      exact Set.disjoint_left.mp (hii k _ hne) hmem hin
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      obtain ⟨hne, hmem⟩ := mem_iUnion.mp hk
      exact Set.disjoint_left.mp (hoo k _ hne) hmem hout
  let S := (D.localData (last s)).crossSection
  have hzero : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_lt_zero.mpr S.radius_pos, S.radius_pos⟩
  have hs : ContinuousAt S.parametrization 0 :=
    (S.parametrization_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hzero))
  have havoid : S.parametrization ⁻¹' Mᶜ ∈ 𝓝 (0 : ℝ) :=
    hs.preimage_mem_nhds (hM.isClosed.isOpen_compl.mem_nhds
      (by simpa only [S, D.section_origin, c, Set.mem_compl_iff] using hbase))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp havoid
  have hrad := S.radius_pos
  let b := min r S.radius / 2
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith [min_le_left r S.radius]
  have hbS : b < S.radius := by dsimp [b]; linarith [min_le_right r S.radius]
  have hpatch : S.parametrization '' Icc (-b) b ⊆ Mᶜ := by
    rintro z ⟨x, hx, rfl⟩
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨⟨K, b, hbpos, hbS, hcc, hii, hoo, hic, hoc, hio, ?_, ?_, ?_⟩⟩
  · intro k
    exact Set.disjoint_left.mpr (fun z hz hp ↦ hpatch hp
      (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hz⟩))))
  · intro k hk
    exact Set.disjoint_left.mpr (fun z hz hp ↦ hpatch hp
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hz⟩⟩))))
  · intro k hk
    exact Set.disjoint_left.mpr (fun z hz hp ↦ hpatch hp
      (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hz⟩⟩)))

end Hilbert16.HostCyclicPassage
