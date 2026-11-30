/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatedCornerAttachmentOfEndpointUniqueness

/-! # Supplied corner charts with explicit endpoint and duration uniqueness

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280;
coord/PROOF_ROUTE.md, Section 2 items 4–5, with the corrected forward Dulac direction.
This conditional consumer implements C2 of flight-interface-route-review, section 5.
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
DAG: G11_SeparatedCornerChartsOfEndpointUniqueness .

Proof:
1. Extract positivity, smooth factors and conjugacy from the supplied hgeom. Apply
suppliedCornerDulac to these same A, B, u and v and the same parameter domain to construct C with
the corrected forward exponent A(0)/B(0).

2. Apply the attachment companion to this C, passing the exact incoming hunique unchanged along with
all original hypotheses. Retain its factorization, smoothness, gap and local output comparison.

3. Restrict C.expansion and C.nu_continuous to C.E image W. The existing lower exponent bound proves
positivity; C.ratio and hgeom identify the exponent with perturbedRatio. Package the unchanged raw
corner and section maps.
-/
theorem separatedCornerChartsOfEndpointUniqueness {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    (hunique : ∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x) :
    ∃ (W : Set (Parameters s)) (ε' : ℝ) (m : ℕ)
      (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
      (nu coeff : (Fin m → ℝ) → ℝ) (corner : (Fin m → ℝ) → ℝ → ℝ)
      (t₀ eta K : ℝ) (S : RegularSectionChanges (E '' W)),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D.parameters ∧
      0 < ε' ∧ ε' ≤ ε ∧
      (ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
          (W ×ˢ Ioo (0 : ℝ) ε') ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2)
          (W ×ˢ Ioo (0 : ℝ) ε')) ∧
      ContinuousOn nu (E '' W) ∧ (∀ p ∈ E '' W, 0 < nu p) ∧
      HasWeightedExpansion (E '' W) nu (fun _ ↦ 0) coeff corner t₀ eta K ∧
      (∀ p ∈ W, nu (E p) = perturbedRatio d p.2 k) ∧
      (∀ p ∈ W, S.outgoing (E p) 0 = gap D p k) ∧
      (∀ p ∈ W, ∀ t ∈ Ioo 0 ε',
        S.incoming (E p) t ∈ Ioo 0 t₀ ∧
        S.outgoing (E p) (corner (E p) (S.incoming (E p) t)) = R.passage k p t) ∧
      (∀ p ∈ W, ∀ x y duration path,
        IsTransition D N p k x y duration path → x ∈ Ioo 0 ε' →
        y = R.passage k p x) := by
  have hgeometry := hgeom
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcharts, _⟩ := hgeometry
  obtain ⟨hu, hv, hspeed, _, _, _, hA, hB, hconj, _⟩ := hcharts k
  obtain ⟨C⟩ := suppliedCornerDulac D.parameters
    (D.localData k).parameters_open (D.localData k).zero_mem
    (A k) (B k) (u k) (v k) (speed k) hu hv hspeed hA hB
    (fun p hp z hz ↦ ⟨((hconj p hp).2 z hz).1, ((hconj p hp).2 z hz).2.1⟩)
  obtain ⟨W, ε', S, hW, hzero, hWC, hε', hε'ε, hsmooth, hgap, hfactor, hlocalUnique⟩ :=
    separatedCornerAttachmentOfEndpointUniqueness hT D₀ D N ε buffer R H u v speed A B tube
      lo hi width
      hgeom hhits hinward k C hunique
  have hEW : C.E '' W ⊆ C.E '' C.W := image_mono hWC
  refine ⟨W, ε', C.m, C.E, C.nu, C.coeff, C.corner, C.t₀, C.eta, C.K, S,
    hW, hzero, hWC.trans C.W_sub, hε', hε'ε, hsmooth,
    C.nu_continuous.mono hEW, ?_, C.expansion.mono hEW, ?_, hgap, hfactor, hlocalUnique⟩
  · exact fun p hp ↦ C.nu_min_pos.trans_le (C.nu_bound p (hEW hp))
  · intro p hp
    exact (C.ratio p (hWC hp)).trans (hconj p (C.W_sub (hWC hp))).1

end Hilbert16.HostCyclicPassage
