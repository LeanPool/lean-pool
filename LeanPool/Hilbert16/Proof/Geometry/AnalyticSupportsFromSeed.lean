/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportsFromSeed
public import LeanPool.Hilbert16.Topology.FiniteCompactTube

/-! # Witness-preserving cyclic support conversion
Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

private def restrictCompactSupports {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} (K : CompactSupports D) (U : Set (Parameters s))
    (hU : IsOpen U) (h0 : (0 : Parameters s) ∈ U) (hUD : U ⊆ D.parameters) :
    CompactSupports (D.restrictParameters U hU h0 hUD) where
  incoming := K.incoming
  corner := K.corner
  outgoing := K.outgoing
  incoming_compact := K.incoming_compact
  corner_compact := K.corner_compact
  outgoing_compact := K.outgoing_compact
  vertex_mem := K.vertex_mem
  incoming_reference := K.incoming_reference
  outgoing_reference := K.outgoing_reference
  corner_incoming_reference := K.corner_incoming_reference
  corner_outgoing_reference := K.corner_outgoing_reference

private def shrinkNeighborhoods {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} (N : Neighborhoods D) (K : CompactSupports D)
    (U : Set (Parameters s)) (hU : IsOpen U) (h0 : (0 : Parameters s) ∈ U)
    (hUD : U ⊆ D.parameters) (W : Edge s → Set Plane) (hW : ∀ k, IsOpen (W k))
    (hin : ∀ k, K.incoming k ⊆ W (previous k)) (hout : ∀ k, K.outgoing k ⊆ W k) :
    Neighborhoods (D.restrictParameters U hU h0 hUD) where
  incoming := fun k ↦ N.incoming k ∩ W (previous k)
  corner := N.corner
  outgoing := fun k ↦ N.outgoing k ∩ W k
  incoming_open := fun k ↦ (N.incoming_open k).inter (hW _)
  corner_open := N.corner_open
  outgoing_open := fun k ↦ (N.outgoing_open k).inter (hW _)
  vertex_mem := N.vertex_mem
  incoming_reference := fun k t ht ↦ ⟨N.incoming_reference k t ht,
    hin k (K.incoming_reference k t ht)⟩
  outgoing_reference := fun k t ht ↦ ⟨N.outgoing_reference k t ht,
    hout k (K.outgoing_reference k t ht)⟩
  corner_incoming_reference := N.corner_incoming_reference
  corner_outgoing_reference := N.corner_outgoing_reference
  sector := N.sector
  sector_open := fun p hp ↦ N.sector_open p (hUD hp)
  sector_sub := fun p hp ↦ N.sector_sub p (hUD hp)
  sector_avoids_vertex := fun p hp ↦ N.sector_avoids_vertex p (hUD hp)

/-- Apply finiteCompactTube to the compact regular supports and augmented tube targets.
Restrict parameters and intersect regular neighborhoods with the resulting fixed open sets.
Reverify R.realizes using its three compact path supports; keep all section and witness
identities.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280.
DAG: G11B_AnalyticSupportsFromSeed. -/
theorem analyticSupportsFromSeed {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (S : NominalSupportSeed D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
      (ε buffer : ℝ) (R : TransitionMaps D N) (K : CompactSupports D)
      (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
      (u v speed : Edge s → ℝ)
      (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
      (tube : Edge s → OpenPartialHomeomorph
        (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
      (lo hi width : Edge s → ℝ),
      let box := fun k ↦ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
      let closedBox := fun k ↦ Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)
      let quadrant := fun k ↦ Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)
      let initialPatch := (D.localData (last s)).crossSection.parametrization ''
        Icc (-buffer) buffer
      (D.parameters ⊆ S.D.parameters ∧
      H = S.H ∧ u = S.u ∧ v = S.v ∧
      (∀ k, (D.localData k).incoming.radius = (S.D.localData k).incoming.radius) ∧
      (∀ k, (D.localData k).outgoing.radius = (S.D.localData k).outgoing.radius) ∧
      (∀ p ∈ D.parameters, HostSectionGaps.gap D p = HostSectionGaps.gap S.D p)) ∧
      D.parameters ⊆ D₀.parameters ∧ IsOpen D.parameters ∧ (0 : Parameters s) ∈ D.parameters ∧
      D.sectionPosition = D₀.sectionPosition ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      0 < ε ∧ 0 < buffer ∧
      (D.localData (last s)).crossSection.radius < buffer ∧
      buffer < width (last s) ∧
      (∀ k, (D.localData k).crossSection.radius < width k ∧
        width k < (D₀.localData k).crossSection.radius) ∧
      (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
      (∀ k, K.incoming k ⊆ N.incoming k ∧ K.corner k ⊆ N.corner k ∧
        K.outgoing k ⊆ N.outgoing k) ∧
      (∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (K.incoming k) (K.outgoing l)) ∧
      (∀ k, Disjoint (K.corner k) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (K.incoming k) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (K.outgoing k) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ K.corner k ∧
          N.sector p k = H k p '' quadrant k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧ z.2 ∈ H k z.1 '' box k} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ box k, speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) '' (H k 0 '' quadrant k) ⊆ ChebyshevData.domain s) ∧
      (∀ k, ∀ p ∈ D.parameters, ∀ x ∈ Ioo (0 : ℝ) ε,
        ∃ entry exit a b : ℝ,
          0 < entry ∧ entry < exit ∧ exit < R.flight k p x ∧
          a ∈ Ioo (0 : ℝ) (v k) ∧ b ∈ Ioo (0 : ℝ) (u k) ∧
          R.path k p x entry = H k p (u k, a) ∧
          R.path k p x exit = H k p (b, v k) ∧
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ K.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ K.outgoing k)) ∧
      (∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) ⊆
          (tube e).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) := by
  obtain ⟨D, N, ε, buffer, R, K, H, u, v, speed, A, B, tube, lo, hi, width,
    hkeep, hsub, hDopen, hDzero, hposition, hsections, hε, hbuffer, hrbuffer, hbwidth,
    hrwidth, hdomain, hKN, hcc, hii, hoo, hic, hoc, hio, hcP, hiP, hoP,
    hcharts, hpaths, htubes⟩ :=
    nominalSupportsFromSeed d T hT D₀ S hhits hinward
  rcases hkeep with ⟨hseed, hHseed, huseed, hvseed, hriseed, hroseed, hgapseed⟩
  obtain ⟨U, W, hU, h0, hUD, hW⟩ := Hilbert16.finiteCompactTube
    (0 : Parameters s) D.parameters hDopen hDzero
    (fun e ↦ K.outgoing e ∪ K.incoming (ChebyshevGeometry.next e))
    (fun e ↦ (K.outgoing_compact e).union (K.incoming_compact _))
    (fun e ↦ (tube e).target) (fun e ↦ (tube e).open_target)
    (fun e ↦ (htubes e).2.2.2.2.2.2.2.2.1)
  let D' := D.restrictParameters U hU h0 hUD
  have hin (k : Edge s) : K.incoming k ⊆ W (previous k) := by
    intro z hz
    apply (hW (previous k)).2.1
    exact Or.inr (by simpa only [next_previous] using hz)
  have hout (k : Edge s) : K.outgoing k ⊆ W k :=
    fun z hz ↦ (hW k).2.1 (Or.inl hz)
  let K' : CompactSupports D' := restrictCompactSupports K U hU h0 hUD
  let N' : Neighborhoods D' :=
    shrinkNeighborhoods N K U hU h0 hUD W (fun k ↦ (hW k).1) hin hout
  have hKN' (k : Edge s) : K'.incoming k ⊆ N'.incoming k ∧
      K'.corner k ⊆ N'.corner k ∧ K'.outgoing k ⊆ N'.outgoing k :=
    ⟨fun z hz ↦ ⟨(hKN k).1 hz, hin k hz⟩, (hKN k).2.1,
      fun z hz ↦ ⟨(hKN k).2.2 hz, hout k hz⟩⟩
  let R' : TransitionMaps D' N' := {
    domain := fun _ ↦ U ×ˢ Ioo (0 : ℝ) ε
    domain_open := fun _ ↦ hU.prod isOpen_Ioo
    passage := R.passage
    flight := R.flight
    path := R.path
    realizes := by
      rintro k ⟨p, x⟩ ⟨hp, hx⟩
      have hR := R.realizes k (p, x) (by rw [hdomain]; exact ⟨hUD hp, hx⟩)
      obtain ⟨entry, exit, a, b, he, hee, hef, ha, hb, hentry, hexit,
        hpin, hpcorner, hpout⟩ := hpaths k p (hUD hp) x hx
      obtain ⟨_, hpositive, hxcenter, hycenter, hflight, hode, hstart, hend, _⟩ := hR
      refine ⟨hp, hpositive, hxcenter, hycenter, hflight, hode, hstart, hend,
        entry, exit, he, hee, hef, ?_, ?_, ?_⟩
      · exact fun t ht ↦ (hKN' k).1 (hpin t ht)
      · intro t ht
        change R.path k p x t ∈ N.sector p k
        rw [(hcharts k).2.2.2.1 p (hUD hp) |>.2.2.2]
        obtain ⟨z, hz, heq⟩ := hpcorner t ht
        refine ⟨z, ⟨⟨hz.1.1, ?_⟩, ⟨hz.2.1, ?_⟩⟩, heq⟩
        · linarith [(hcharts k).1, hz.1.2]
        · linarith [(hcharts k).2.1, hz.2.2]
      · exact fun t ht ↦ (hKN' k).2.2 (hpout t ht) }
  let tube' := fun e ↦ (tube e).restrOpen (Prod.fst ⁻¹' U) (hU.preimage continuous_fst)
  refine ⟨D', N', ε, buffer, R', K', H, u, v, speed, A, B, tube', lo, hi, width,
    ⟨hUD.trans hseed, hHseed, huseed, hvseed, hriseed, hroseed,
      fun p hp ↦ hgapseed p (hUD hp)⟩,
    hUD.trans hsub, hU, h0, hposition, ?_, hε, hbuffer, hrbuffer, hbwidth,
    hrwidth, (fun _ ↦ rfl), hKN', hcc, hii, hoo, hic, hoc, hio, hcP, hiP, hoP,
    ?_, ?_, ?_⟩
  · intro k
    exact ⟨(hsections k).1, (hsections k).2.1, (hsections k).2.2.1,
      fun p hp ↦ (hsections k).2.2.2 p (hUD hp)⟩
  · intro k
    obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hinface, houtface, hquad⟩ :=
      hcharts k
    exact ⟨hu, hv, hs, fun p hp ↦ hbox p (hUD hp),
      hH.mono (Set.prod_mono hUD Subset.rfl),
      hHi.mono (fun z hz ↦ ⟨hUD hz.1, hz.2⟩),
      hA.mono (Set.prod_mono hUD Subset.rfl),
      hB.mono (Set.prod_mono hUD Subset.rfl),
      fun p hp ↦ hfield p (hUD hp), hinface, houtface, hquad⟩
  · exact fun k p hp x hx ↦ hpaths k p (hUD hp) x hx
  · intro e
    obtain ⟨hl, hh, hw, hsource, ht, hti, hforward, hback, hbase, hstart, hode⟩ := htubes e
    have hsource' : (tube' e).source =
        U ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) := by
      change (tube e).source ∩ (Prod.fst ⁻¹' U) = _
      rw [hsource]
      ext z
      constructor
      · exact fun hz ↦ ⟨hz.2, hz.1.2⟩
      · exact fun hz ↦ ⟨⟨hUD hz.1, hz.2⟩, hz.1⟩
    refine ⟨hl, hh, hw, hsource', ht.mono inter_subset_left,
      hti.mono inter_subset_left, fun z hz ↦ hforward z hz.1,
      fun z hz ↦ hback z hz.1, ?_,
      fun p hp r hr ↦ hstart p (hUD hp) r hr,
      fun p hp t ht r hr ↦ hode p (hUD hp) t ht r hr⟩
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    have hzW : z ∈ W e := by
      rcases hz with hz | hz
      · exact hz.2
      · simpa only [previous_next] using hz.2
    have hzT := (hW e).2.2 ⟨hp, hzW⟩
    change (p, z) ∈ (tube e).target ∩ (tube e).symm ⁻¹' (Prod.fst ⁻¹' U)
    exact ⟨hzT, by change ((tube e).symm (p, z)).1 ∈ U; rw [hback _ hzT]; exact hp⟩

end Hilbert16.HostCyclicPassage
