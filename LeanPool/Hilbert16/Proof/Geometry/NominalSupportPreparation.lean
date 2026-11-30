/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportCore
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionShrinking
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Cyclic support preparation before shrinking physical sections

Source: §2.4, lines 253–280. The analytic and spatial choices are separated from
restricting section intervals and the final common parameter neighborhood.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- All the nominal support geometry before the final section shrinking. The retained
sections need not yet fit within the regular tube widths or the reserved initial patch.
Source: §2.4, omitted neighborhood construction, steps 1–6. -/
structure NominalSupportPreparation {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ : HostSectionGaps.Data d T) where
  /-- Section and gap data for the selected family. -/
  D : HostSectionGaps.Data d T
  /-- Local geometric data of the nominal supports. -/
  N : Neighborhoods D
  /-- Positive margin between the chosen section patch and its boundary. -/
  buffer : ℝ
  /-- Quantitative bound used by the accompanying estimates. -/
  K : CompactSupports D
  /-- Parameter-dependent local coordinate homeomorphism. -/
  H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane
  /-- First coordinate radius of the local saddle box. -/
  u : Edge s → ℝ
  /-- Second coordinate radius of the local saddle box. -/
  v : Edge s → ℝ
  /-- Positive scalar speed used to parameterize the local field. -/
  speed : Edge s → ℝ
  /-- Stable coordinate rate in the factorized saddle field. -/
  A : Edge s → Parameters s → (ℝ × ℝ) → ℝ
  /-- Unstable coordinate rate in the factorized saddle field. -/
  B : Edge s → Parameters s → (ℝ × ℝ) → ℝ
  /-- Regular-flow tube chart along the selected edge. -/
  tube : Edge s → OpenPartialHomeomorph
    (Parameters s × (ℝ × ℝ)) (Parameters s × Plane)
  /-- Lower time bound for the regular-flow tube. -/
  lo : Edge s → ℝ
  /-- Upper time bound for the regular-flow tube. -/
  hi : Edge s → ℝ
  /-- Transverse width of the regular-flow tube. -/
  width : Edge s → ℝ
  parameters_sub : D.parameters ⊆ D₀.parameters
  parameters_open : IsOpen D.parameters
  zero_mem : (0 : Parameters s) ∈ D.parameters
  position : D.sectionPosition = D₀.sectionPosition
  sections : ∀ k,
    (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
    (D.localData k).crossSection.parametrization =
      (D₀.localData k).crossSection.parametrization ∧
    (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
    ∀ p ∈ D.parameters,
      (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
      (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p
  buffer_pos : 0 < buffer
  buffer_width : buffer < width (last s)
  widths : ∀ k, width k < (D₀.localData k).crossSection.radius
  support_sub : ∀ k, K.incoming k ⊆ N.incoming k ∧ K.corner k ⊆ N.corner k ∧
    K.outgoing k ⊆ N.outgoing k
  corner_corner : ∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l)
  incoming_incoming : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l)
  outgoing_outgoing : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l)
  incoming_corner : ∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l)
  outgoing_corner : ∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)
  incoming_outgoing : ∀ k l, k ≠ ChebyshevGeometry.next l →
    Disjoint (K.incoming k) (K.outgoing l)
  corner_patch : ∀ k, Disjoint (K.corner k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  incoming_patch : ∀ k, k ≠ ChebyshevGeometry.next (last s) → Disjoint (K.incoming k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  outgoing_patch : ∀ k, k ≠ last s → Disjoint (K.outgoing k)
    ((D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer)
  charts : ∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters,
          (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆ K.corner k ∧
          N.sector p k = H k p '' (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧
            z.2 ∈ H k z.1 '' (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)),
            speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) '' (H k 0 ''
          (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ⊆ ChebyshevData.domain s
  tubes : ∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        (∀ z ∈ K.outgoing e ∪ K.incoming (ChebyshevGeometry.next e),
          ((0 : Parameters s), z) ∈ (tube e).target) ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)

/-- Finish the nominal support construction by shrinking sections on one common open
parameter neighborhood, retaining all geometry and actual ODE witnesses.

Source: §2.4, lines 269–280, final section restriction. Proof: take half the minimum
of the old radius, the tube width and the reserved patch radius. Smooth hit coordinates
vanish at zero, so the finite hit-neighborhood lemma puts all of them inside these
new intervals on a common open neighborhood. Shrink the signed sections and retain
all branch trajectories by section-image inclusion. Keep every support, cut and chart;
restrict the augmented tubes on their parameter factor. The tubes preserve parameters,
so their nominal target containment survives because zero remains in the neighborhood.
Restrict all smoothness, sector and ODE assertions by set inclusion. -/
theorem NominalSupportPreparation.toCore
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    (G : NominalSupportPreparation D₀)
    (hhits : ∀ k, ContinuousOn (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContinuousOn (D₀.localData k).unstableCoordinate D₀.parameters) :
    Nonempty (NominalSupportCore D₀) := by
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
    charts := ?_, tubes := ?_ }⟩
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
