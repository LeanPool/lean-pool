/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.AnalyticSupportsFromSeed

/-! # Witness-preserving cyclic support conversion
Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Separate the compact supports with the six conflict relations and the initial closed
patch obstacle. Retain the sectors, paths, charts and ball radii. Compact containment
shows that the same paths realize the transitions in the new neighborhoods.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280.
DAG: G11B_NeighborhoodGeometryFromSeed. -/
theorem neighborhoodGeometryFromSeed {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (S : NominalSupportSeed D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
      (ε buffer : ℝ) (R : TransitionMaps D N)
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
      (∀ k l, k ≠ l → Disjoint (closure (N.corner k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.incoming l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.outgoing l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (closure (N.incoming k)) (closure (N.outgoing l))) ∧
      (∀ k, Disjoint (closure (N.corner k)) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (closure (N.incoming k)) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (closure (N.outgoing k)) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ N.corner k ∧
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
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ N.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ N.outgoing k)) ∧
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
  obtain ⟨D, N₀, ε, buffer, R, K, H, u, v, speed, A, B, tube, lo, hi, width, h⟩ :=
    analyticSupportsFromSeed d T hT D₀ S hhits hinward
  rcases h with ⟨hkeep, hsub, hopen, hzero, hposition, hrestrict, hε, hbuffer, hradius,
    hbufferwidth, hwidth, hdomain, hKsub, hcc, hii, hoo, hic, hoc, hio,
    hcP, hiP, hoP, hcharts, hpaths, htubes⟩
  let P := (D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer
  have hP : IsClosed P := by
    have hb : buffer < (D₀.localData (last s)).crossSection.radius :=
      hbufferwidth.trans (hwidth (last s)).2
    change IsClosed ((D.localData (last s)).crossSection.parametrization '' _)
    rw [(hrestrict (last s)).2.1]
    apply IsCompact.isClosed
    apply isCompact_Icc.image_of_continuousOn
    apply (D₀.localData (last s)).crossSection.parametrization_smooth.continuousOn.mono
    intro r hr
    exact ⟨(neg_lt_neg hb).trans_le hr.1, hr.2.trans_lt hb⟩
  have hsectorK : ∀ p ∈ D.parameters, ∀ k, N₀.sector p k ⊆ K.corner k := by
    intro p hp k
    obtain ⟨hu, hv, hs, hbase, hrest⟩ := hcharts k
    obtain ⟨hbox, hzeroH, hclosed, hsector⟩ := hbase p hp
    rw [hsector]
    rintro z ⟨w, hw, rfl⟩
    exact hclosed ⟨w, ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩, rfl⟩
  obtain ⟨N, hsectors, hKN, hNN, hcc', hii', hoo', hic', hoc', hio', hcP', hiP', hoP'⟩ :=
    K.separate N₀ hKsub hsectorK P hP hcc hii hoo hic hoc hio hcP hiP hoP
  have hsectorN (k : Edge s) (p : Parameters s) (hp : p ∈ D.parameters) :
      N.sector p k = H k p ''
        (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)) := by
    rw [hsectors]
    exact ((hcharts k).2.2.2.1 p hp).2.2.2
  have hsmall (k : Edge s) (p : Parameters s) (hp : p ∈ D.parameters) :
      H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k)) ⊆ N.sector p k := by
    rw [hsectorN k p hp]
    apply image_mono
    intro w hw
    have hu := (hcharts k).1
    have hv := (hcharts k).2.1
    exact ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, ⟨hw.2.1, by linarith [hw.2.2]⟩⟩
  let R' : TransitionMaps D N := {
    domain := R.domain
    domain_open := R.domain_open
    passage := R.passage
    flight := R.flight
    path := R.path
    realizes := by
      intro k z hz
      have hz' : z ∈ D.parameters ×ˢ Ioo (0 : ℝ) ε := by rwa [hdomain k] at hz
      obtain ⟨hp, hx, hxin, hyin, ht, hode, hstart, hend, _⟩ := R.realizes k z hz
      obtain ⟨entry, exit, a, b, he, hex, hxt, ha, hb, hentry, hexit, hin, hcorner, hout⟩ :=
        hpaths k z.1 hz'.1 z.2 hz'.2
      exact ⟨hp, hx, hxin, hyin, ht, hode, hstart, hend, entry, exit, he, hex, hxt,
        fun t ht ↦ (hKN k).1 (hin t ht),
        fun t ht ↦ hsmall k z.1 hz'.1 (hcorner t ht),
        fun t ht ↦ (hKN k).2.2 (hout t ht)⟩ }
  refine ⟨D, N, ε, buffer, R', H, u, v, speed, A, B, tube, lo, hi, width,
    hkeep, hsub, hopen, hzero, hposition, hrestrict, hε, hbuffer, hradius, hbufferwidth,
    hwidth, hdomain, hcc', hii', hoo', hic', hoc', hio', hcP', hiP', hoP', ?_, ?_, ?_⟩
  · intro k
    obtain ⟨hu, hv, hs, hbase, hsmooth, hinverse, hA, hB, hfield, hin, hout, hquad⟩ :=
      hcharts k
    refine ⟨hu, hv, hs, ?_, hsmooth, hinverse, hA, hB, hfield, hin, hout, hquad⟩
    intro p hp
    obtain ⟨hbox, hzeroH, hclosed, hsector⟩ := hbase p hp
    exact ⟨hbox, hzeroH, hclosed.trans (hKN k).2.1, hsectorN k p hp⟩
  · intro k p hp x hx
    obtain ⟨entry, exit, a, b, he, hex, hxt, ha, hb, hentry, hexit, hin, hcorner, hout⟩ :=
      hpaths k p hp x hx
    exact ⟨entry, exit, a, b, he, hex, hxt, ha, hb, hentry, hexit,
      fun t ht ↦ (hKN k).1 (hin t ht), hcorner,
      fun t ht ↦ (hKN k).2.2 (hout t ht)⟩
  · intro e
    obtain ⟨hlo, hhi, hw, hsource, hsmooth, hinverse, hfwd, hback, hcover, hstart, hode⟩ :=
      htubes e
    refine ⟨hlo, hhi, hw, hsource, hsmooth, hinverse, hfwd, hback, ?_, hstart, hode⟩
    intro z hz
    apply hcover
    refine ⟨hz.1, ?_⟩
    rcases hz.2 with h | h
    · exact Or.inl ((hNN e).2.2 h)
    · exact Or.inr ((hNN (ChebyshevGeometry.next e)).1 h)

end Hilbert16.HostCyclicPassage
