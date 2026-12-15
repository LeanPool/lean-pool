/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NeighborhoodConstructionFromSeed
public import LeanPool.Hilbert16.Topology.TimeCoordinateSection

/-! # Witness-preserving cyclic support conversion
Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Apply the specified seed construction. Its chart and ball-radius equalities
transport the terminal closed-box condition, including the sector in that box.
The tube clock and zero-time section identity transfer both whole-section
avoidance clauses. Retain all separated-neighborhood and preservation clauses.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280.
DAG: G11B_TerminalBallSupportRealization. -/
theorem terminalBallSupportRealization {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (S : NominalSupportSeed D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s)
    (hball : ∀ p ∈ S.D.parameters, ∀ k,
      S.H k p '' (Icc (0 : ℝ) (2 * S.u k) ×ˢ Icc (0 : ℝ) (2 * S.v k)) ⊆
        Metric.ball (HostSectionGaps.vertexPoint d k) (S.D.localData k).outgoing.radius) :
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
      (∀ p ∈ D.parameters, HostSectionGaps.gap D p = HostSectionGaps.gap D₀ p) ∧
      (∀ p ∈ D.parameters, ∀ k, N.sector p k ∩ N.outgoing k ⊆
        Metric.ball (HostSectionGaps.vertexPoint d k) (D.localData k).outgoing.radius) ∧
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
              (parameterField d T p (tube e (p, (t, r))).2) t)) ∧
      (∀ e, ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) →
        ∀ t ∈ Icc 0 L,
          ((tube e).symm (p, path t)).2.1 = ((tube e).symm (p, path 0)).2.1 + t ∧
          ((tube e).symm (p, path t)).2.2 = ((tube e).symm (p, path 0)).2.2) ∧
      (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.incoming (ChebyshevGeometry.next (last s))) →
        path 0 ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ioc 0 L, path t ∉ (D.localData (last s)).crossSection.image) ∧
      (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing (last s)) →
        path L ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ico 0 L, path t ∉ (D.localData (last s)).crossSection.image) := by
  obtain ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width, h⟩ :=
    neighborhoodConstructionFromSeed d T hT D₀ S hhits hinward
  dsimp only at h
  rcases h with ⟨hkeep, hsub, hopen, hzero, hposition, hrestrict, hε, hbuffer, hradius,
    hbufferwidth, hwidth, hdomain, hcorners, hincoming, houtgoing, hincorner, houtcorner,
    hinout, hcornerpatch, hinpatch, houtpatch, hcharts, hpaths, htubes, hclock⟩
  have hgap₀ : ∀ p ∈ D.parameters, HostSectionGaps.gap D p = HostSectionGaps.gap D₀ p := by
    intro p hp
    funext k
    simp only [HostSectionGaps.gap, SeparatrixGap.vectorGap, SeparatrixGap.LocalData.gap,
      ((hrestrict k).2.2.2 p hp).1, ((hrestrict k).2.2.2 p hp).2]
  have hball' : ∀ p ∈ D.parameters, ∀ k, N.sector p k ∩ N.outgoing k ⊆
      Metric.ball (HostSectionGaps.vertexPoint d k) (D.localData k).outgoing.radius := by
    rcases hkeep with ⟨hseed, hHseed, huseed, hvseed, _, hroseed, _⟩
    intro p hp k z hz
    have hsector := ((hcharts k).2.2.2.1 p hp).2.2.2
    have hzq := hz.1
    rw [hsector, hHseed, huseed, hvseed] at hzq
    rw [hroseed k]
    apply hball p (hseed hp) k
    exact (Set.image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hzq
  have havoid (p : Parameters s) (hp : p ∈ D.parameters) (L : ℝ) (hL : 0 < L)
      (path : ℝ → Plane)
      (hode : IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L))
      (hcontained : ∀ t ∈ Icc 0 L,
        path t ∈ N.outgoing (last s) ∪ N.incoming (ChebyshevGeometry.next (last s))) :
      (path 0 ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ioc 0 L, path t ∉ (D.localData (last s)).crossSection.image) ∧
      (path L ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ico 0 L, path t ∉ (D.localData (last s)).crossSection.image) := by
    obtain ⟨hlo, hhi, _, hsource, _, _, hparam, _, _, hsection, _⟩ := htubes (last s)
    have hsmall : ∀ r ∈ Ioo (-(D.localData (last s)).crossSection.radius)
        (D.localData (last s)).crossSection.radius,
        r ∈ Ioo (-width (last s)) (width (last s)) := by
      intro r hr
      exact ⟨(neg_lt_neg (hwidth (last s)).1).trans hr.1,
        hr.2.trans (hwidth (last s)).1⟩
    have hsource' : ∀ r ∈ Ioo (-(D.localData (last s)).crossSection.radius)
        (D.localData (last s)).crossSection.radius,
        (p, (0, r)) ∈ (tube (last s)).source := by
      intro r hr
      rw [hsource]
      exact ⟨hp, ⟨hlo, hhi⟩, hsmall r hr⟩
    have hsection' : ∀ r ∈ Ioo (-(D.localData (last s)).crossSection.radius)
        (D.localData (last s)).crossSection.radius,
        tube (last s) (p, (0, r)) =
          (p, (D.localData (last s)).crossSection.parametrization r) := by
      intro r hr
      exact Prod.ext (hparam _ (hsource' r hr)) (hsection p hp r (hsmall r hr))
    exact (tube (last s)).timeCoordinate_section_avoidance p
      (D.localData (last s)).crossSection.parametrization _ hsource' hsection' path L
      (fun t ht ↦ (hclock (last s) p hp L hL path hode hcontained t ht).1)
  refine ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width, ?_⟩
  dsimp only
  refine ⟨hkeep, hgap₀, hball', hsub, hopen, hzero, hposition, hrestrict, hε, hbuffer, hradius,
    hbufferwidth, hwidth, hdomain, hcorners, hincoming, houtgoing, hincorner, houtcorner,
    hinout, hcornerpatch, hinpatch, houtpatch, hcharts, hpaths, htubes, hclock, ?_, ?_⟩
  · intro p hp L hL path hode hcontained hstart
    exact (havoid p hp L hL path hode (fun t ht ↦ Or.inr (hcontained t ht))).1 hstart
  · intro p hp L hL path hode hcontained hend
    exact (havoid p hp L hL path hode (fun t ht ↦ Or.inl (hcontained t ht))).2 hend

end Hilbert16.HostCyclicPassage
