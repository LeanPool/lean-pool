/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SuppliedCornerPhysicalPassage
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedRegularAttachment
public import LeanPool.Hilbert16.Proof.Geometry.CenteredSectionGeometry
public import LeanPool.Hilbert16.Proof.Geometry.PassageSmoothnessOfSmoothCenters

/-! # Supplied corner attachment with explicit endpoint and duration uniqueness

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280;
coord/PROOF_ROUTE.md, Section 2 items 4–5, with the corrected forward Dulac direction.
This conditional consumer implements C1 of flight-interface-route-review, section 5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps ForwardDulac
open Hilbert16Target (Plane)

/-- The original supplied-corner conclusion under explicit full endpoint/time uniqueness.
The entire original prefix is retained; the only added premise is `hunique`. It applies
to every original `IsTransition`, with unrestricted centered output and exact duration.
The same premise is passed down the companion chain. No general uniqueness theorem is
invoked, and this result does not construct a witness for that premise.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280;
coord/PROOF_ROUTE.md, Section 2 items 4–5.
DAG: G11_SeparatedCornerAttachmentOfEndpointUniqueness .

Proof:
1. Apply passageSmoothnessOfSmoothCenters using the supplied full hunique and the stable component
of hhits, with centeredSection_geometry, obtaining smoothness of the original R.passage and R.flight
on their exact domains.

2. Extract hcharts and exact field conjugacy from hgeom. Lift C.actual_passage by the same H using
C.physical_passage, retaining physical duration and the closed-interval positive-quadrant
containment.

3. Apply separatedRegularAttachment to this physical witness. Obtain W, epsilon prime and S with W
subset C.W, the original gap, and actual supported transitions whose output is the regular-corner-
regular composition.

4. Restrict smoothness using W subset C.W subset D.parameters and epsilon prime <= epsilon. Apply
the supplied hunique to both the constructed transition and every competing transition on the
smaller strip. Keep unrestricted allowed y and the original C, E, corner, R, gap and all constants.
-/
theorem separatedCornerAttachmentOfEndpointUniqueness {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D₀ D : HostSectionGaps.Data d T) (N : Neighborhoods D)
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
    (hhits : ∀ j : Edge s,
      ContDiffOn ℝ ∞ (D.localData j).stableCoordinate D.parameters ∧
      ContDiffOn ℝ ∞ (D.localData j).unstableCoordinate D.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ j : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D.localData j).crossSection.parametrization x) ∈
        ChebyshevData.domain s) (k : Edge s)
    (C : SuppliedCornerDulacData D.parameters (A k) (B k) (u k) (v k))
    (hunique : ∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x) :
    ∃ (W : Set (Parameters s)) (ε' : ℝ) (S : RegularSectionChanges (C.E '' W)),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ C.W ∧
      0 < ε' ∧ ε' ≤ ε ∧
      (ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
          (W ×ˢ Ioo (0 : ℝ) ε') ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2)
          (W ×ˢ Ioo (0 : ℝ) ε')) ∧
      (∀ p ∈ W, S.outgoing (C.E p) 0 = gap D p k) ∧
      (∀ p ∈ W, ∀ t ∈ Ioo 0 ε',
        S.incoming (C.E p) t ∈ Ioo 0 C.t₀ ∧
        S.outgoing (C.E p) (C.corner (C.E p) (S.incoming (C.E p) t)) =
          R.passage k p t) ∧
      (∀ p ∈ W, ∀ x y duration path,
        IsTransition D N p k x y duration path → x ∈ Ioo 0 ε' →
        y = R.passage k p x) := by
  obtain ⟨hpassage, hflight⟩ := passageSmoothnessOfSmoothCenters
    D₀ D N ε buffer R H u v speed A B tube lo hi width hgeom
    (fun j ↦ (hhits j).1)
    (fun p hp j ↦ centeredSection_geometry D p hp j) hunique
  have hphysical : ∀ p ∈ C.W, ∀ t ∈ Ioo 0 C.t₀,
      ∃ (L : ℝ) (path : ℝ → Plane),
        0 < L ∧ IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
        path 0 = H k p (C.u₀, t) ∧ path L = H k p (C.corner (C.E p) t, C.v₀) ∧
        ∀ r ∈ Icc 0 L,
          path r ∈ H k p '' (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcharts, _⟩ := hgeom
    obtain ⟨_, _, _, _, hH, _, _, _, hfield, _⟩ := hcharts k
    exact C.physical_passage (H k) hH
      (fun p hp z hz ↦ ((hfield p hp).2 z hz).2.2)
  obtain ⟨W, ε', S, hW, hzero, hWC, hε', hε'ε, hgap, hrealizes⟩ :=
    separatedRegularAttachment hT D₀ D N ε buffer R H u v speed A B tube lo hi width
      hgeom hhits hinward k C hphysical
  have hWP : W ⊆ D.parameters := hWC.trans C.W_sub
  have hdomain : R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε := hgeom.2.2.2.2.2.1 k
  have hstrip : W ×ˢ Ioo (0 : ℝ) ε' ⊆ R.domain k := by
    rw [hdomain]
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    exact ⟨hWP hp, hx.1, hx.2.trans_le hε'ε⟩
  refine ⟨W, ε', S, hW, hzero, hWC, hε', hε'ε,
    ⟨(hpassage k).mono hstrip, (hflight k).mono hstrip⟩, hgap, ?_, ?_⟩
  · intro p hp t ht
    obtain ⟨hin, duration, path, htransition⟩ := hrealizes p hp t ht
    exact ⟨hin, (hunique p (hWP hp) k t _ duration path htransition
      ⟨ht.1, ht.2.trans_le hε'ε⟩).1⟩
  · intro p hp x y duration path htransition hx
    exact (hunique p (hWP hp) k x y duration path htransition
      ⟨hx.1, hx.2.trans_le hε'ε⟩).1

end Hilbert16.HostCyclicPassage
