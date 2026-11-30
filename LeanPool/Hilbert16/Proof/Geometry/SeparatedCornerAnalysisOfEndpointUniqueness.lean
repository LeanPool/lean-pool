/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatedCornerChartsOfEndpointUniqueness
public import LeanPool.Hilbert16.Proof.Analysis.CompactCornerTransport
public import LeanPool.Hilbert16.Proof.Analysis.WeightedErrorRegularity

/-! # Supplied corner analysis with explicit endpoint and duration uniqueness

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280;
coord/PROOF_ROUTE.md, Section 2 items 4–5, with the corrected forward Dulac direction.
This conditional consumer implements C3 of flight-interface-route-review, section 5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The original supplied-corner conclusion under explicit full endpoint/time uniqueness.
The entire original prefix is retained; the only added premise is `hunique`. It applies
to every original `IsTransition`, with unrestricted centered output and exact duration.
The same premise is passed down the companion chain. No general uniqueness theorem is
invoked, and this result does not construct a witness for that premise.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280;
coord/PROOF_ROUTE.md, Section 2 items 4–5.
DAG: G11_SeparatedCornerAnalysisOfEndpointUniqueness .

Proof:
1. Invoke the charts companion with the exact incoming hunique and all original geometry. Keep the
resulting W, epsilon prime, E, scalar maps, smooth supplied selectors and local output comparison.

2. Choose a positive closed parameter ball inside W, map it under E, and apply
compactCornerTransport followed by regular_section_transport. Set tStar to min(epsilon prime,
transported radius), preserving positivity and both radius bounds.

3. Rewrite the transported map using the unchanged factorization, original gap and exponent
identities. Pull back its coefficient by E; preserve continuity and strict positivity on W and the
uniform weighted estimate on the closed ball.

4. Restrict smoothness of R.passage to each positive input slice and use weightedError_contDiffOn
with the exact expansion and positive coefficient. Package the original complete conclusion,
including local output comparison, without changing supplied selectors or extending smoothness to
zero.
-/
theorem separatedCornerAnalysisOfEndpointUniqueness {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    ∃ (W : Set (Parameters s)) (ε' r tStar C η : ℝ)
      (κ : Parameters s → ℝ) (error : Parameters s → ℝ → ℝ),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D.parameters ∧
      0 < ε' ∧ ε' ≤ ε ∧ 0 < r ∧ Metric.closedBall (0 : Parameters s) r ⊆ W ∧
      0 < tStar ∧ tStar ≤ ε' ∧ 0 < C ∧ 0 < η ∧
      (ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
          (W ×ˢ Ioo (0 : ℝ) ε') ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2)
          (W ×ˢ Ioo (0 : ℝ) ε')) ∧
      (ContinuousOn κ W ∧ ∀ p ∈ W, 0 < κ p) ∧
      (∀ p ∈ Metric.closedBall (0 : Parameters s) r,
        η < perturbedRatio d p.2 k ∧ ContDiffOn ℝ 1 (error p) (Ioo 0 tStar) ∧
        ∀ t ∈ Ioo 0 tStar,
          R.passage k p t = gap D p k +
            κ p * t ^ perturbedRatio d p.2 k * (1 + error p t) ∧
          |error p t| + t * |deriv (error p) t| ≤ C * t ^ η) ∧
      (∀ p ∈ W, ∀ x y duration path,
        IsTransition D N p k x y duration path → x ∈ Ioo 0 ε' →
        y = R.passage k p x) := by
  obtain ⟨W, ε', m, E, nu, coeff, corner, t₀, eta, K, S,
    hW, hzero, hsub, hε', hε'le, hsmoothR, hnu, hnupos, Hraw, hratio, hgap,
    hpassage, hlocalUnique⟩ :=
    separatedCornerChartsOfEndpointUniqueness hT D₀ D N ε buffer R H u v speed A B tube lo hi width
      hgeom hhits hinward k hunique
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW 0 hzero
  let r := δ / 2
  let P := Metric.closedBall (0 : Parameters s) r
  have hr : 0 < r := half_pos hδ
  have hPW : P ⊆ W := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδW
  have hP : IsCompact P := isCompact_closedBall _ _
  obtain ⟨Atransport, hAP, hAnu, hAin, hAout, _, hcorner, hκcont, hκpos⟩ :=
    compactCornerTransport (hP.image E.continuous) (image_mono hPW)
      nu coeff corner t₀ eta K hnu hnupos Hraw S
  obtain ⟨Btransport⟩ := RegularSectionTransport.regular_section_transport.2 m Atransport
  let tStar := min ε' Btransport.t₁
  have htpos : 0 < tStar := lt_min hε' Btransport.t₁_pos
  have hteps : tStar ≤ ε' := min_le_left _ _
  have htB : tStar ≤ Btransport.t₁ := min_le_right _ _
  have hA (p : Parameters s) (hp : p ∈ P) : E p ∈ Atransport.parameters := by
    rw [hAP]
    exact mem_image_of_mem E hp
  have hmap (p : Parameters s) (hp : p ∈ P) (t : ℝ) (ht : t ∈ Ioo 0 tStar) :
      Atransport.transported (E p) t = R.passage k p t := by
    obtain ⟨hin, heq⟩ := hpassage p (hPW hp) t ⟨ht.1, ht.2.trans_le hteps⟩
    unfold RegularSectionTransport.TransportData.transported
    rw [hAin, hcorner (E p) (mem_image_of_mem E hp) _ hin, hAout]
    exact heq
  have hexp (p : Parameters s) (hp : p ∈ P) (t : ℝ) (ht : t ∈ Ioo 0 tStar) :
      R.passage k p t = gap D p k +
        Atransport.kappa (E p) * t ^ perturbedRatio d p.2 k *
          (1 + Btransport.error (E p) t) := by
    have hexp := Btransport.expansion (E p) (hA p hp) t ⟨ht.1, ht.2.trans_le htB⟩
    rw [hmap p hp t ht, hAout, hgap p (hPW hp), hAnu, hratio p (hPW hp)] at hexp
    exact hexp
  refine ⟨W, ε', r, tStar, Btransport.K₁, Atransport.eta,
    (fun p ↦ Atransport.kappa (E p)), (fun p ↦ Btransport.error (E p)),
    hW, hzero, hsub, hε', hε'le, hr, hPW, htpos, hteps, Btransport.K₁_pos,
    Atransport.eta_pos, hsmoothR, ?_, ?_, hlocalUnique⟩
  · exact ⟨hκcont.comp E.continuous.continuousOn (fun p hp ↦ mem_image_of_mem E hp),
      fun p hp ↦ hκpos (E p) (mem_image_of_mem E hp)⟩
  · intro p hp
    have hη : Atransport.eta < perturbedRatio d p.2 k := by
      rw [← hratio p (hPW hp), ← hAnu]
      exact Atransport.eta_lt_nu.trans_le (Atransport.nu_bounds (E p) (hA p hp)).1
    refine ⟨hη, ?_, fun t ht ↦ ⟨hexp p hp t ht,
      Btransport.error_bound (E p) (hA p hp) t ⟨ht.1, ht.2.trans_le htB⟩⟩⟩
    have hslice : ContDiffOn ℝ 1 (R.passage k p) (Ioo 0 tStar) :=
      (hsmoothR.1.of_le (by simp)).comp
        (contDiffOn_const.prodMk contDiffOn_id)
        (fun t ht ↦ ⟨hPW hp, ht.1, ht.2.trans_le hteps⟩)
    exact weightedError_contDiffOn hslice
      (ne_of_gt (hκpos (E p) (mem_image_of_mem E (hPW hp)))) (hexp p hp)

end Hilbert16.HostCyclicPassage
