/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatedPassageLocalDynamicsOfSmoothCenters
public import LeanPool.Hilbert16.Proof.Geometry.SmoothLocalReturnOfChain

/-! # Separated Passage Dynamics Of Smooth Centers -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Smooth first-return dynamics of the same supplied passages, with explicit center regularity.
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex` §2.4, lines 253–280,
especially the composition in lines 269–280; `coord/PROOF_ROUTE.md` Section 2 items 4–5;
route review §5 F2. DAG: G11_SeparatedPassageDynamicsOfSmoothCenters.

Proof: use separatedPassageLocalDynamicsOfSmoothCenters with the supplied hcenters and hunique.
The section-radius/buffer inequality places the full initial section in the closed initial
patch, so the original outgoing closure separation gives separation of every nonfinal outgoing
support from that full section. For every supported chain, local uniqueness identifies its
outputs and flights with the same R. Apply smoothLocalReturnOfChain with the full closed-path
uniqueness, the outgoing separation and the unchanged arbitrary-transition avoidance. This gives
the same LocalReturn and open smooth physical-time domain, including every closed piece and seam.
No parameter restriction, final-output positivity or extra hypothesis on T is required. -/
theorem separatedPassageDynamicsOfSmoothCenters {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (ε buffer : ℝ) (R : TransitionMaps D N)
    (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : Edge s → ℝ) (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
    (tube : Edge s → OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : Edge s → ℝ)
    (hgeom :
      let box := fun k ↦ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
      let closedBox := fun k ↦ Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)
      let quadrant := fun k ↦ Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)
      let initialPatch := (D.localData (last s)).crossSection.parametrization ''
        Icc (-buffer) buffer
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
          ((tube e).symm (p, path t)).2.2 = ((tube e).symm (p, path 0)).2.2))
    (hsections :
      (∀ p ∈ D.parameters, ∀ k,
        ContDiffOn ℝ ∞ (HostSectionGaps.centeredParametrization D p k)
          (HostSectionGaps.centeredInterval D p k) ∧
        Topology.IsEmbedding (fun x : HostSectionGaps.centeredInterval D p k ↦
          HostSectionGaps.centeredParametrization D p k x) ∧
        ∀ x ∈ HostSectionGaps.centeredInterval D p k,
          deriv (HostSectionGaps.centeredParametrization D p k) x 0 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 1 -
            deriv (HostSectionGaps.centeredParametrization D p k) x 1 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 0 ≠ 0))
    (havoid : ∀ (p : Parameters s) (k : Edge s) (x y duration : ℝ) (path : ℝ → Plane),
      IsTransition D N p k x y duration path →
      ∀ t ∈ Ioo 0 duration, path t ∉ (D.localData (last s)).crossSection.image)
    (hcenters : ∀ k,
      ContDiffOn ℝ ∞ (fun p ↦ HostSectionGaps.movingCenter D p k) D.parameters)
    (hunique : ∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
        (R.domain k)) ∧
      (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2)
        (R.domain k)) ∧
      (∀ x ∈ Ioo 0 δ, IsAdmissible R 0 x) ∧
      (∀ p ∈ D.parameters, ∀ (coordinate : ℕ → ℝ) (flight : Edge s → ℝ)
        (path : Edge s → ℝ → Plane),
        IsTransitionChain D N p coordinate flight path →
        (∀ k : Edge s, coordinate k.val ∈ Ioo 0 ε) →
        (∀ k : Edge s,
          coordinate (k.val + 1) = R.passage k p (coordinate k.val) ∧
          flight k = R.flight k p (coordinate k.val)) ∧
        ∃ (L : LocalReturn D p (last s) (coordinate 0)) (Ω : Set (ℝ × ℝ)),
          L.map (coordinate 0) = coordinate (ChebyshevGeometry.size s) ∧
          L.flight (coordinate 0) = chainDuration flight ∧
          (∀ k : Edge s, ∀ t ∈ Icc 0 (flight k),
            L.path (coordinate 0) ((∑ j : Edge s, if j.val < k.val then flight j else 0) + t) =
              path k t) ∧
          (∀ x ∈ L.domain, IsAdmissible R p x ∧ L.map x = oneTurn R p x ∧
            L.flight x = chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))) ∧
          ContDiffOn ℝ ∞ L.map L.domain ∧ ContDiffOn ℝ ∞ L.flight L.domain ∧
          IsOpen Ω ∧
          (∀ x ∈ L.domain, ∀ t ∈ Icc 0 (L.flight x), (t, x) ∈ Ω) ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ L.path z.2 z.1) Ω ∧
          (∀ z ∈ Ω, HasDerivAt (L.path z.2)
            (parameterField d T p (L.path z.2 z.1)) z.1)) := by
  obtain ⟨δ, hδ, hδε, hpassage, hflight, hnominal, hlocalUnique⟩ :=
    separatedPassageLocalDynamicsOfSmoothCenters D₀ D N ε buffer R H u v speed A B tube lo hi width
      hgeom hsections hcenters hunique
  rcases hgeom with ⟨_, _, hradius, _, _, hdom, _, _, _, _, _, _, _, _, hout, _⟩
  have hpatch : (D.localData (last s)).crossSection.image ⊆
      (D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer := by
    rintro z ⟨r, hr, rfl⟩
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
  have hout' : ∀ k, k ≠ last s →
      Disjoint (N.outgoing k) (D.localData (last s)).crossSection.image :=
    fun k hk ↦ (hout k hk).mono subset_closure hpatch
  refine ⟨δ, hδ, hδε, hpassage, hflight, hnominal, ?_⟩
  intro p hp coordinate flight path hchain hstrip
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk := hlocalUnique p hp k _ _ _ _ (hchain k) (hstrip k)
    exact ⟨hk.1, hk.2.1⟩
  · exact smoothLocalReturnOfChain D N R ε hdom (fun k ↦ ⟨hpassage k, hflight k⟩)
      hlocalUnique hout' havoid p hp coordinate flight path hchain hstrip

end Hilbert16.HostCyclicPassage
