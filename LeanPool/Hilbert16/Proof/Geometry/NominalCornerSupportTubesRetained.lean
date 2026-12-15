/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalCornerSupportData
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalRegularTube
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeIncidence
public import LeanPool.Hilbert16.Proof.Geometry.UnbufferedNominalSupportSeed

/-! # Adjoining complete regular edge tubes to nominal corner supports

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Nominal corner supports with exact reference regular arcs admit all the regular
tubes required by the unbuffered seed, after one common parameter restriction.

Source: §2.4, lines 253–280, regular-edge construction and finite common neighborhood.
DAG: G11B_NominalCornerSupportTubesRetained.
Proof: hostNominalRegularTube constructs one full tube per edge, containing its entire
closed cut-to-cut arc. Intersect the finitely many open parameter neighborhoods with
the corner data's parameter neighborhood. Restrict host data only in parameters and
restrict each tube source by the same parameter projection. The inverse preserves that
projection, so all nominal target inclusions persist. Both regular supports on edge e
are contained in its closed cut-to-cut arc. Every corner and compact-support field is
unchanged, with smoothness restricted to the smaller parameter domain. The tube widths
are smaller than the retained section radii and hence smaller than the original radii.
The conclusion exposes the parameter inclusion, unchanged chart and face sizes, both
local ball radii, whole sections and total hit functions. These follow definitionally
from restrictParameters, rather than from any choice of an old existential witness. -/
theorem NominalCornerSupportData.toUnbufferedRetained
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    (G : NominalCornerSupportData D₀) (hT : 0 ≤ T) :
    ∃ U : UnbufferedNominalSupportSeed D₀,
      U.D.parameters ⊆ G.D.parameters ∧ U.H = G.H ∧ U.u = G.u ∧ U.v = G.v ∧
      (∀ k,
        (U.D.localData k).crossSection = (G.D.localData k).crossSection ∧
        (U.D.localData k).stableCoordinate = (G.D.localData k).stableCoordinate ∧
        (U.D.localData k).unstableCoordinate = (G.D.localData k).unstableCoordinate ∧
        (U.D.localData k).outgoing.radius = (G.D.localData k).outgoing.radius ∧
        (U.D.localData k).incoming.radius = (G.D.localData k).incoming.radius) := by
  classical
  have h (e : Edge s) := hostNominalRegularTube d T hT G.D e
  choose V lo hi width tube hV hV0 hlo hhi hw hwr hsrc ht hti hf hb harc hstart hode using h
  let W := G.D.parameters ∩ ⋂ e, V e
  have hW : IsOpen W := G.parameters_open.inter (isOpen_iInter_of_finite hV)
  have hW0 : (0 : Parameters s) ∈ W := ⟨G.zero_mem, mem_iInter.mpr hV0⟩
  have hsub : W ⊆ G.D.parameters := inter_subset_left
  have hVsub (e : Edge s) : W ⊆ V e := fun p hp ↦ mem_iInter.mp hp.2 e
  let D' := G.D.restrictParameters W hW hW0 hsub
  let K' : CompactSupports D' := {
    incoming := G.K.incoming, corner := G.K.corner, outgoing := G.K.outgoing
    incoming_compact := G.K.incoming_compact, corner_compact := G.K.corner_compact
    outgoing_compact := G.K.outgoing_compact, vertex_mem := G.K.vertex_mem
    incoming_reference := G.K.incoming_reference
    outgoing_reference := G.K.outgoing_reference
    corner_incoming_reference := G.K.corner_incoming_reference
    corner_outgoing_reference := G.K.corner_outgoing_reference }
  let tube' := fun e ↦ (tube e).restrOpen (Prod.fst ⁻¹' W) (hW.preimage continuous_fst)
  refine ⟨{
    D := D', K := K', H := G.H, u := G.u, v := G.v, speed := G.speed, A := G.A, B := G.B
    tube := tube', lo := lo, hi := hi, width := width
    parameters_sub := hsub.trans G.parameters_sub
    parameters_open := hW, zero_mem := hW0, position := G.position
    sections := fun k ↦ ⟨(G.sections k).1, (G.sections k).2.1,
      (G.sections k).2.2.1, fun p hp ↦ (G.sections k).2.2.2 p (hsub hp)⟩
    widths := fun k ↦ (hwr k).trans_le (G.sections k).1
    corner_corner := G.corner_corner, incoming_incoming := G.incoming_incoming
    outgoing_outgoing := G.outgoing_outgoing, incoming_corner := G.incoming_corner
    outgoing_corner := G.outgoing_corner, incoming_outgoing := G.incoming_outgoing
    nominal_box_subset := G.nominal_box_subset
    charts := ?_, tubes := ?_ }, hsub, rfl, rfl, rfl,
    (fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
  · intro k
    obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hinface, houtface, hquad⟩ := G.charts k
    exact ⟨hu, hv, hs, fun p hp ↦ hbox p (hsub hp),
      hH.mono (Set.prod_mono hsub Subset.rfl),
      hHi.mono (fun z hz ↦ ⟨hsub hz.1, hz.2⟩),
      hA.mono (Set.prod_mono hsub Subset.rfl),
      hB.mono (Set.prod_mono hsub Subset.rfl),
      fun p hp ↦ hfield p (hsub hp), hinface, houtface, hquad⟩
  · intro e
    have hsource' : (tube' e).source =
        W ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) := by
      change (tube e).source ∩ (Prod.fst ⁻¹' W) = _
      rw [hsrc e]
      ext z
      constructor
      · exact fun hz ↦ ⟨hz.2, hz.1.2⟩
      · exact fun hz ↦ ⟨⟨hVsub e hz.1, hz.2⟩, hz.1⟩
    refine ⟨hlo e, hhi e, hw e, hsource', (ht e).mono inter_subset_left,
      (hti e).mono inter_subset_left, fun z hz ↦ hf e z hz.1,
      fun z hz ↦ hb e z hz.1, ?_,
      fun p hp r hr ↦ hstart e p (hVsub e hp) r hr,
      fun p hp t ht r hr ↦ hode e p (hVsub e hp) t ht r hr⟩
    intro z hz
    have hzT : ((0 : Parameters s), z) ∈ (tube e).target := by
      change z ∈ G.K.outgoing e ∪ G.K.incoming (ChebyshevGeometry.next e) at hz
      rw [G.outgoing_eq, G.incoming_eq, previous_next] at hz
      rcases hz with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact harc e r ⟨hr.1, hr.2.trans (G.D.incomingCut_mem e).1.le⟩
      · exact harc e r ⟨(G.D.outgoingCut_mem e).2.le.trans hr.1, hr.2⟩
    change (0, z) ∈ (tube e).target ∩ (tube e).symm ⁻¹' (Prod.fst ⁻¹' W)
    exact ⟨hzT, by change ((tube e).symm (0, z)).1 ∈ W; rw [hb e _ hzT]; exact hW0⟩

end Hilbert16.HostCyclicPassage
