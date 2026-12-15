/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalCornerSupportData
public import LeanPool.Hilbert16.Proof.Geometry.CyclicReferenceSupports
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChart
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalOrientedAxisCuts
public import LeanPool.Hilbert16.Proof.Geometry.TerminalBallRecutBoxes
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalInteriorQuadrant

/-! # Remaining nominal corner geometry

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
Regular edge tubes and their common parameter restriction are supplied separately.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct oriented corner charts and separated compact supports containing their
closed nominal boxes, with regular supports exactly the closed reference arcs.

Source: §2.4, lines 253–280, the omitted nominal corner construction.
DAG: G11B_TerminalBallNominalCornerSupports.

Proof: obtain the full exact-field saddle charts from hostNominalSaddleChart and
orient their two axes by hostNominalOrientedAxisCuts. Identify the positive quadrant
with the source interior locally as follows. Compose the physical chart with the
source factor-coordinate corner chart. Along each small positive axis, the factor
of that incident edge vanishes and the other active factor is strictly negative.
The derivative at the origin is invertible, and these axis identities make its
matrix diagonal or antidiagonal with the two corresponding nonzero entries negative.
The same vanishing-factor identity extends to the whole local axis: the axis is an
invariant separatrix, and the two transverse invariant source curves are precisely
the stable and unstable local manifolds, by the confinement clauses and uniqueness
of solutions. Shrink the chart so the corresponding transverse partial derivatives
of the two factor coordinates remain negative. Integrating each partial derivative
from its zero axis shows both active factors are negative in the positive quadrant.
The third factor is negative throughout the source corner chart. Thus the whole small
positive quadrant maps into ChebyshevData.domain. This identifies the same interior
side as the given inward section convention.

For each vertex consider the compact full incoming halves of all other edges
(section to terminal vertex, indexed by their terminal vertex) and the compact full
outgoing halves at all other vertices. Closed-edge incidence says their union avoids
this vertex. Also avoid all fixed section origins. Choose pairwise disjoint open
vertex neighborhoods in these complements. Continuity of the two incident closed
arcs supplies sufficiently short endpoint tails contained in each neighborhood.
Exclude the compact portions of the incident edges before these tails from a still
smaller vertex neighborhood. This forces any incident face center chosen there to
have its full remaining endpoint tail in the original neighborhood. Shrink the chart
square first to satisfy the positive-quadrant inclusion just proved. Apply
terminalBallRecutBoxes with these smaller spatial neighborhoods; its positive face
coordinates, compact closed boxes and actual deeper source cuts satisfy the exact
cyclic face identities. Its common parameter restriction retains the original
sections, coordinate functions, local balls and actual half-orbit witnesses.

Use the closed recut regular arcs as incoming and outgoing supports. The
closed-edge incidence proof of referenceSupportData gives their mutual exclusions.
At each corner unite its two recut compact endpoint tails with its closed chart box.
All three are compact and lie in the selected disjoint vertex neighborhood. The
neighborhood's avoidance of the nonincident full half-arcs gives incoming/corner and
outgoing/corner exclusions; pairwise disjoint neighborhoods give corner/corner
exclusions. The tails contain the vertex and every required reference corner point;
the union contains the closed box by construction. Restrict all chart smoothness,
ratio and exact-field identities to the common parameter neighborhood and the smaller
triple-size rectangles. These data supply every NominalCornerSupportData field.
Use terminalBallRecutBoxes for the actual recutting: it simultaneously bounds the SAME
closed double boxes in the original outgoing balls on the returned parameter neighborhood.
Return this evidence and both unchanged ball radii alongside the explicit corner package.
No flow tube or section buffer is constructed here. -/
theorem terminalBallNominalCornerSupports {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (_hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ G : NominalCornerSupportData D₀,
      (∀ k, (G.D.localData k).outgoing.radius = (D₀.localData k).outgoing.radius ∧
        (G.D.localData k).incoming.radius = (D₀.localData k).incoming.radius) ∧
      (∀ k p, p ∈ G.D.parameters →
        G.H k p '' (Icc (0 : ℝ) (2 * G.u k) ×ˢ Icc (0 : ℝ) (2 * G.v k)) ⊆
          Metric.ball (HostSectionGaps.vertexPoint d k) (G.D.localData k).outgoing.radius) := by
  classical
  have hcharts (k : Edge s) := hostNominalSaddleChart d T hT.le D₀ k
  let C₀ := fun k ↦ Classical.choice (hcharts k)
  have horient (k : Edge s) := hostNominalOrientedAxisCuts d T hT.le (C₀ k)
  choose C a b _ _ _ ha har hb hbr hin hout using horient
  have hinner (k : Edge s) := hostNominalInteriorQuadrant d (C k)
    (a k) (b k) (ha k) (hb k) (hin k) (hout k)
  choose r hr hrad hquad using hinner
  let K₀ := reference.supports
  let F := fun k ↦ (⋃ l ∈ {l | l ≠ k}, K₀.incoming l) ∪
    (⋃ l ∈ {l | l ≠ k}, K₀.outgoing l)
  have hF (k : Edge s) : IsClosed (F k) := by
    exact ((Set.toFinite _).isCompact_biUnion (fun l _ ↦ K₀.incoming_compact l)).isClosed.union
      ((Set.toFinite _).isCompact_biUnion (fun l _ ↦ K₀.outgoing_compact l)).isClosed
  have hKF (k : Edge s) : Disjoint (K₀.corner k) (F k) := by
    apply Set.disjoint_left.mpr
    intro z hz hzF
    rcases hzF with hzF | hzF
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hzF
      obtain ⟨hlk, hzl⟩ := mem_iUnion.mp hl
      exact Set.disjoint_left.mp (reference.incoming_corner l k hlk) hzl hz
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hzF
      obtain ⟨hlk, hzl⟩ := mem_iUnion.mp hl
      exact Set.disjoint_left.mp (reference.outgoing_corner l k hlk) hzl hz
  obtain ⟨δ, _, hlocal, hpair⟩ := Metric.exists_finite_compact_separation
    K₀.corner (fun _ ↦ univ) F (fun k l ↦ k ≠ l) K₀.corner_compact
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_univ _) hF hKF reference.corner_corner
  let O := fun k ↦ Metric.thickening δ (K₀.corner k)
  have hOO (k l : Edge s) (hkl : k ≠ l) : Disjoint (O k) (O l) :=
    (hpair k l hkl).mono subset_closure subset_closure
  have hOi (k l : Edge s) (hlk : l ≠ k) : Disjoint (O k) (K₀.incoming l) :=
    (hlocal k).2.2.2.mono subset_closure (fun z hz ↦
      Or.inl (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨hlk, hz⟩⟩))
  have hOo (k l : Edge s) (hlk : l ≠ k) : Disjoint (O k) (K₀.outgoing l) :=
    (hlocal k).2.2.2.mono subset_closure (fun z hz ↦
      Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨hlk, hz⟩⟩))
  let a' := fun k ↦ min (a k) (r k / 3)
  let b' := fun k ↦ min (b k) (r k / 3)
  obtain ⟨D, u, v, hD, hDC, hposition, hsections, _, hbox, hterminal⟩ := terminalBallRecutBoxes
    d T hT.le D₀ C a' b'
    (fun k ↦ lt_min (ha k) (div_pos (hr k) (by norm_num)))
    (fun k ↦ lt_min (hb k) (div_pos (hr k) (by norm_num)))
    (fun k x hx ↦ hin k x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩)
    (fun k y hy ↦ hout k y ⟨hy.1, hy.2.trans (min_le_left _ _)⟩)
    O (fun k ↦ (hlocal k).1) (fun k ↦ (hlocal k).2.1 (K₀.vertex_mem k))
    univ isOpen_univ (mem_univ _)
  have hcuts (k : Edge s) :
      D₀.incomingCut (previous k) < D.incomingCut (previous k) ∧
      D.outgoingCut k < D₀.outgoingCut k := by
    obtain ⟨hu, hua, hv, hvb, _, _, hfacei, hfaceo, _⟩ := hbox k
    obtain ⟨ti, hti, heqi⟩ := hin k (u k) ⟨hu, hua.le.trans (min_le_left _ _)⟩
    obtain ⟨tout, hto, heqo⟩ := hout k (v k) ⟨hv, hvb.le.trans (min_le_left _ _)⟩
    have hi : ti = D.incomingCut (previous k) :=
      d.labeling.geometry.edge_injective (previous k)
        ⟨((D₀.sectionPosition_mem _).1.trans (D₀.incomingCut_mem _).1).le.trans hti.1.le,
          hti.2.le⟩
        ⟨((D.sectionPosition_mem _).1.trans (D.incomingCut_mem _).1).le,
          (D.incomingCut_mem _).2.le⟩
        ((finTwoArrowEquiv ℝ).symm.injective (heqi.trans hfacei))
    have ho : tout = D.outgoingCut k :=
      d.labeling.geometry.edge_injective k ⟨hto.1.le,
        hto.2.le.trans ((D₀.outgoingCut_mem _).2.trans (D₀.sectionPosition_mem _).2).le⟩
        ⟨(D.outgoingCut_mem _).1.le,
          ((D.outgoingCut_mem _).2.trans (D.sectionPosition_mem _).2).le⟩
        ((finTwoArrowEquiv ℝ).symm.injective (heqo.trans hfaceo))
    exact ⟨hi ▸ hti.1, ho ▸ hto.2⟩
  let c := HostSectionGaps.edgePoint d
  have compact (e : Edge s) (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
      IsCompact (c e '' Icc x y) := by
    apply isCompact_Icc.image_of_continuousOn
    intro t ht
    exact ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.continuousAt.comp
      (d.labeling.geometry.edge_smooth e t
        ⟨hx.trans ht.1, ht.2.trans hy⟩).continuousAt).continuousWithinAt
  let K : CompactSupports D := {
    incoming := fun k ↦ c (previous k) ''
      Icc (D.sectionPosition (previous k)) (D.incomingCut (previous k))
    outgoing := fun k ↦ c k '' Icc (D.outgoingCut k) (D.sectionPosition k)
    corner := fun k ↦ ((c (previous k) '' Icc (D.incomingCut (previous k)) 1) ∪
      (c k '' Icc 0 (D.outgoingCut k))) ∪
        (C k).H 0 '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k))
    incoming_compact := fun k ↦ compact _ _ _
      (D.sectionPosition_mem _).1.le (D.incomingCut_mem _).2.le
    outgoing_compact := fun k ↦ compact _ _ _
      (D.outgoingCut_mem _).1.le (D.sectionPosition_mem _).2.le
    corner_compact := fun k ↦ ((compact _ _ _
      ((D.sectionPosition_mem _).1.trans (D.incomingCut_mem _).1).le le_rfl).union
      (compact _ _ _ le_rfl
        ((D.outgoingCut_mem _).2.trans (D.sectionPosition_mem _).2).le)).union
          (hbox k).2.2.2.2.2.2.2.2.1
    vertex_mem := fun k ↦ Or.inl (Or.inr ⟨0, ⟨le_rfl, (D.outgoingCut_mem k).1.le⟩,
      by simp only [c, HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
        d.labeling.geometry.edge_start]⟩)
    incoming_reference := fun _ t ht ↦ ⟨t, ht, rfl⟩
    outgoing_reference := fun _ t ht ↦ ⟨t, ht, rfl⟩
    corner_incoming_reference := fun _ t ht ↦ Or.inl (Or.inl ⟨t, ht, rfl⟩)
    corner_outgoing_reference := fun _ t ht ↦ Or.inl (Or.inr ⟨t, ht, rfl⟩) }
  have hKO (k : Edge s) : K.corner k ⊆ O k := by
    rintro z ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hz)
    · exact (hlocal k).2.1 (K₀.corner_incoming_reference k t
        ⟨(hcuts k).1.le.trans ht.1, ht.2⟩)
    · exact (hlocal k).2.1 (K₀.corner_outgoing_reference k t
        ⟨ht.1, ht.2.trans (hcuts k).2.le⟩)
    · exact (hbox k).2.2.2.2.2.2.2.2.2 hz
  have hiO (k : Edge s) : K.incoming k ⊆ K₀.incoming k ∪ O k := by
    rintro z ⟨t, ht, rfl⟩
    by_cases h : t ≤ D₀.incomingCut (previous k)
    · exact Or.inl (K₀.incoming_reference k t ⟨by simpa only [hposition] using ht.1, h⟩)
    · exact Or.inr ((hlocal k).2.1 (K₀.corner_incoming_reference k t
        ⟨(lt_of_not_ge h).le, ht.2.trans (D.incomingCut_mem _).2.le⟩))
  have hoO (k : Edge s) : K.outgoing k ⊆ K₀.outgoing k ∪ O k := by
    rintro z ⟨t, ht, rfl⟩
    by_cases h : D₀.outgoingCut k ≤ t
    · exact Or.inl (K₀.outgoing_reference k t ⟨h, by simpa only [hposition] using ht.2⟩)
    · exact Or.inr ((hlocal k).2.1 (K₀.corner_outgoing_reference k t
        ⟨(D.outgoingCut_mem _).1.le.trans ht.1, (lt_of_not_ge h).le⟩))
  obtain ⟨referenceD⟩ := referenceSupportData D
  have hiD (k : Edge s) : K.incoming k ⊆ referenceD.supports.incoming k := by
    rintro z ⟨t, ht, rfl⟩
    exact referenceD.supports.incoming_reference k t ht
  have hoD (k : Edge s) : K.outgoing k ⊆ referenceD.supports.outgoing k := by
    rintro z ⟨t, ht, rfl⟩
    exact referenceD.supports.outgoing_reference k t ht
  refine ⟨{
    D := D, K := K, H := fun k ↦ (C k).H, u := u, v := v,
    speed := fun k ↦ (C k).c, A := fun k ↦ (C k).A, B := fun k ↦ (C k).B,
    parameters_sub := fun p hp ↦ (hD hp).1,
    parameters_open := (D.localData (last s)).parameters_open,
    zero_mem := (D.localData (last s)).zero_mem,
    position := hposition,
    sections := ?_, corner_corner := ?_, incoming_incoming := ?_, outgoing_outgoing := ?_,
    incoming_corner := ?_, outgoing_corner := ?_, incoming_outgoing := ?_, charts := ?_,
    nominal_box_subset := fun _ _ hz ↦ Or.inr hz,
    incoming_eq := fun _ ↦ rfl, outgoing_eq := fun _ ↦ rfl },
    (fun k ↦ ⟨(hsections k).2.2.2.1, (hsections k).2.2.2.2.1⟩),
    (fun k p hp ↦ (hterminal k p hp).1)⟩
  · intro k
    obtain ⟨hsection, hstable, hunstable, _⟩ := hsections k
    refine ⟨by rw [hsection], congrArg _ hsection, congrArg _ hsection, fun p _ ↦ ?_⟩
    exact ⟨congrFun hstable p, congrFun hunstable p⟩
  · exact fun k l hkl ↦ (hOO k l hkl).mono (hKO k) (hKO l)
  · exact fun k l hkl ↦ (referenceD.incoming_incoming k l hkl).mono (hiD k) (hiD l)
  · exact fun k l hkl ↦ (referenceD.outgoing_outgoing k l hkl).mono (hoD k) (hoD l)
  · intro k l hkl
    exact ((hOi l k hkl).symm.union_left (hOO k l hkl)).mono (hiO k) (hKO l)
  · intro k l hkl
    exact ((hOo l k hkl).symm.union_left (hOO k l hkl)).mono (hoO k) (hKO l)
  · exact fun k l hkl ↦ (referenceD.incoming_outgoing k l hkl).mono (hiD k) (hoD l)
  · intro k
    obtain ⟨hu, hua, hv, hvb, hur, hvr, hfacei, hfaceo, _⟩ := hbox k
    obtain ⟨_, _, _, _, hc, hsrc, hH, hinv, hA, hB, hfield, _⟩ := (C k).valid
    have hsmall : Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k) ⊆
        Ioo (-(C k).radius) (C k).radius ×ˢ Ioo (-(C k).radius) (C k).radius := by
      intro z hz
      exact ⟨⟨by linarith [hz.1.1], hz.1.2.trans hur⟩,
        ⟨by linarith [hz.2.1], hz.2.2.trans hvr⟩⟩
    refine ⟨hu, hv, hc, (fun p hp ↦ ⟨hsmall.trans (hsrc p (hDC k hp)).1,
      (hsrc p (hDC k hp)).2⟩),
      hH.mono (fun z hz ↦ ⟨hDC k hz.1, hsmall hz.2⟩),
      hinv.mono (fun z hz ↦ ⟨hDC k hz.1, image_mono hsmall hz.2⟩),
      hA.mono (fun z hz ↦ ⟨hDC k hz.1, hsmall hz.2⟩),
      hB.mono (fun z hz ↦ ⟨hDC k hz.1, hsmall hz.2⟩),
      (fun p hp ↦ ⟨(hfield p (hDC k hp)).1,
        fun z hz ↦ (hfield p (hDC k hp)).2 z (hsmall hz)⟩), hfacei, hfaceo, ?_⟩
    apply subset_trans (image_mono (image_mono ?_)) (hquad k)
    intro z hz
    have huq : u k < r k / 3 := hua.trans_le (min_le_right _ _)
    have hvq : v k < r k / 3 := hvb.trans_le (min_le_right _ _)
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩

end Hilbert16.HostCyclicPassage
