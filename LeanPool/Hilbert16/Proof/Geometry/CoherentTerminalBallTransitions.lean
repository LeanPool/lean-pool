/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TerminalBallSupportSeed
public import LeanPool.Hilbert16.Proof.Geometry.TerminalBallSupportRealization
public import LeanPool.Hilbert16.Proof.Geometry.TransitionTerminalSectionAvoidance

/-! # Coherent terminal-ball transitions for the source host

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280;
coord/PROOF_ROUTE.md, Section 2 items 4–5. The existence witness includes the entire
separated geometry, the original sections and hits, their gap, both whole-section
avoidance conclusions, and full-output endpoint and duration uniqueness.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Construct separated transitions and terminal-ball containment simultaneously.

Source: §2.4, lines 253–280, expanding the finite support choices omitted before the
corrected forward Dulac passage and rescaling. DAG: G11B_CoherentTerminalBallTransitions.

Proof: choose referenceSupportData for the supplied D₀. Apply terminalBallSupportSeed
with those reference supports and the original inward-section condition. Its returned
seed carries uniform containment of its own closed double chart boxes in its own
outgoing saddle balls. Apply terminalBallSupportRealization to exactly that seed and
this containment, along with the original smooth hit hypotheses. Its explicit retained
parameter inclusion, charts, sizes, local ball radii and hits transport containment and
the gap to the same returned D,N,R,H,u,v. Keep every clause of its separated geometry,
including the arbitrary-trajectory departure and arrival conclusions. Apply
separatedTransitionEndpointUniqueness_of_terminal_ball to that geometry and its own
ball containment. Comparing with R.realizes gives both output and duration equality
for every original IsTransition with input in (0,ε); the competing output retains its
entire original centeredInterval. Return this proof with the very same witnesses.
No containment is inferred for arbitrary previously supplied geometry, and no global
return or uniform saddle flight-time bound is claimed.
-/
theorem coherentTerminalBallTransitions {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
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
      (∀ p ∈ D.parameters, HostSectionGaps.gap D p = HostSectionGaps.gap D₀ p) ∧
      (∀ p ∈ D.parameters, ∀ k, N.sector p k ∩ N.outgoing k ⊆
        Metric.ball (HostSectionGaps.vertexPoint d k) (D.localData k).outgoing.radius) ∧
      (∀ p ∈ D.parameters, ∀ k x y duration path,
        IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
        y = R.passage k p x ∧ duration = R.flight k p x) ∧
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
  obtain ⟨reference⟩ := referenceSupportData D₀
  obtain ⟨S, _, hbox, _⟩ := terminalBallSupportSeed d T hT D₀ reference hinward
  obtain ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width, h⟩ :=
    terminalBallSupportRealization d T hT D₀ S hhits hinward
      (fun p hp k ↦ hbox k p hp)
  dsimp only at h
  rcases h with ⟨_, hgap, hball, hseparated⟩
  have horiginal := hseparated
  rcases hseparated with ⟨hsub, hopen, hzero, hposition, hsections, hε, hbuffer,
    hradius, hbufferwidth, hwidth, hdomain, hcc, hii, hoo, hic, hoc, hio,
    hcpatch, hipatch, hopatch, hcharts, hpaths, htubes, hclock, hdepart, harrive⟩
  have hunique := separatedTransitionEndpointUniqueness_of_terminal_ball
    D₀ D N ε buffer R H u v speed A B tube lo hi width
    ⟨hε, hbuffer, hradius, hbufferwidth, hwidth, hdomain, hcc, hii, hoo, hic, hoc, hio,
      hcpatch, hipatch, hopatch, hcharts, hpaths, htubes, hclock⟩ hball
  exact ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width,
    hgap, hball, hunique, horiginal⟩

end Hilbert16.HostCyclicPassage
