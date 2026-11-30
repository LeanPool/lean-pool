/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.SuppliedCornerDulac
public import LeanPool.Hilbert16.Proof.Geometry.SuppliedIncomingRegularGerm
public import LeanPool.Hilbert16.Proof.Geometry.SuppliedOutgoingRegularGerm
public import LeanPool.Hilbert16.Proof.Analysis.RegularSectionChangesOfGerms

/-! # Regular legs between the original sections and supplied internal faces

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
The geometric construction is independent of the corner passage and its expansion.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps ForwardDulac
open Hilbert16Target (Plane)

/-- Construct positively oriented regular maps on a compact parameter control set,
with separate physical legs and their original outer-support cut times.

Source: manuscript §2.4, lines 253–280. DAG: G11_SeparatedRegularLegs.
Proof to be formalized:

1. At parameter zero, use the source edge orbit between the incoming section and
its original cut H(u,0), and append the stable-axis segment from u to C.u₀. The
axis equation is u'=-u*A, and A>=speed>0 on the positive closed axis interval.
Separation of variables gives a finite strictly positive time for this added
segment. For the outgoing leg append the unstable-axis segment from C.v₀ to v
and then the source edge orbit to its section. B>=speed gives a finite positive
axis time. The nominal cut identities in hgeom identify the endpoints exactly.
The original section-to-cut arcs lie in N.incoming and N.outgoing by their
reference clauses; the closed axis segments lie in N.corner by hgeom.

2. Apply localPassage to each finite reference orbit, at the original outer face
as well as the smaller supplied face. The chart and its smooth inverse imply
transversality from the nonzero factorized vector field; the physical sections
are transverse by their LocalData. Retain the same given H, C.E and internal face
constants. Smooth dependence and compactness keep the outer pieces in the given
open incoming/outgoing supports. Strict positivity of both nominal partial
flight times persists, providing 0<entry<incoming-time and
0<exit<outgoing-time. The outgoing exit is measured from its own internal face.

3. Identify the internal-axis zero with the prescribed stable/unstable section
hits. Extend each finite leg by its positive axis half-orbit. The factor bound
implies exponential convergence to the vertex, and differentiability of H gives
the normalized limiting eigenray. The nominal cut and source orbit fix the ray
sign at zero, which persists locally. Apply saddleHalfOrbitComparison in the
whole plane, where parameterField is smooth. Along the regular support, the
inverse tube time increases at speed one; a section hit has tube time zero.
The axis tail stays in the supplied local branch ball, disjoint from the section,
after shrinking parameters. Thus neither continued half-orbit has another hit,
and comparison forces equality of the endpoints. Section injectivity identifies
the incoming zero with stableCoordinate and the outgoing zero with
unstableCoordinate. Use hhits to center the regular maps smoothly; this gives
incoming(p,0)=0 and outgoing(p,0)=gap D p k.

4. At zero, nominalDomainInvariance keeps the given positive section side in the
strict source interior. The chart's quadrant and the incident boundary axes
therefore give positive scalar passage derivatives; transversality excludes
zero. Apply the same argument to the inverse outgoing map. Continuity retains
both derivative signs locally. For positive centered incoming inputs, and for
positive internal outgoing inputs, the portions between the original and internal
faces stay in the positive chart sector: along each finite portion both scalar
coordinates keep their signs by the factorized equations. This retains the outer
cut times from step 2, rather than treating the internal faces as support seams.

5. Choose a closed parameter ball P in C.E coordinates inside all the preceding
open neighborhoods and C.E '' C.W. Let W be the inverse image of a smaller open
ball. Compactness provides one positive signed radius for both smooth regular
maps, section membership, positive partial flight times, and all support clauses.
Further shrink that radius for positivity of the incoming map on positive inputs.
Package the unchanged scalar maps as S on P. The resulting trajectories are
recorded separately; no composed domain, corner trajectory, or transition is
assumed. Scalar weighted transport and finite gluing are separate proved steps
in the parent. This also explains why P has a neighborhood of zero even when
its compact-set interface does not assert openness.
-/
theorem separatedRegularLegs {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    (C : SuppliedCornerDulacData D.parameters (A k) (B k) (u k) (v k)) :
    ∃ (W : Set (Parameters s)) (P : Set (Fin C.m → ℝ)) (S : RegularSectionChanges P),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ C.W ∧
      IsCompact P ∧ C.E '' W ⊆ P ∧ P ⊆ C.E '' C.W ∧
      (∀ p ∈ W, S.outgoing (C.E p) 0 = gap D p k) ∧
      (∀ p ∈ W, ∀ x ∈ Ioo 0 S.radius,
        x ∈ centeredInterval D p (previous k) ∧
        ∃ (L entry : ℝ) (path : ℝ → Plane),
          0 < entry ∧ entry < L ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
          path 0 = centeredParametrization D p (previous k) x ∧
          path L = H k p (C.u₀, S.incoming (C.E p) x) ∧
          (∀ t ∈ Icc 0 entry, path t ∈ N.incoming k) ∧
          (∀ t ∈ Icc entry L, path t ∈ N.sector p k)) ∧
      (∀ p ∈ W, ∀ y ∈ Ioo 0 S.radius,
        S.outgoing (C.E p) y ∈ centeredInterval D p k ∧
        ∃ (L exit : ℝ) (path : ℝ → Plane),
          0 < exit ∧ exit < L ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
          path 0 = H k p (y, C.v₀) ∧
          path L = centeredParametrization D p k (S.outgoing (C.E p) y) ∧
          (∀ t ∈ Icc 0 exit, path t ∈ N.sector p k) ∧
          (∀ t ∈ Icc exit L, path t ∈ N.outgoing k)) := by
  obtain ⟨Uᵢ, rᵢ, f, hUᵢ, h0ᵢ, hUᵢC, hrᵢ, hf, hf0, hfpos, hin⟩ :=
    suppliedIncomingRegularGerm hT D₀ D N ε buffer R H u v speed A B tube lo hi width
      hgeom hhits hinward k C
  obtain ⟨Uₒ, rₒ, g, hUₒ, h0ₒ, hUₒC, hrₒ, hg, hg0, hgpos, hout⟩ :=
    suppliedOutgoingRegularGerm hT D₀ D N ε buffer R H u v speed A B tube lo hi width
      hgeom hhits hinward k C
  let U := Uᵢ ∩ Uₒ
  let r := min rᵢ rₒ
  have hr : 0 < r := lt_min hrᵢ hrₒ
  have hri : Ioo (-r) r ⊆ Ioo (-rᵢ) rᵢ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hro : Ioo (-r) r ⊆ Ioo (-rₒ) rₒ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  obtain ⟨W, P, S, hW, h0W, hWU, hP, hWP, hPU, hSr, hSf, hSg⟩ :=
    regularSectionChangesOfGerms C.E U r f g (hUᵢ.inter hUₒ) ⟨h0ᵢ, h0ₒ⟩ hr
      (hf.mono (prod_mono inter_subset_left hri))
      (hg.mono (prod_mono inter_subset_right hro))
      (fun p hp ↦ hf0 p hp.1) hfpos hgpos
  have hUC : U ⊆ C.W := fun p hp ↦ hUᵢC hp.1
  refine ⟨W, P, S, hW, h0W, hWU.trans hUC, hP, hWP,
    hPU.trans (image_mono hUC), ?_, ?_, ?_⟩
  · intro p hp
    rw [hSg]
    exact hg0 p (hWU hp).2
  · intro p hp x hx
    have hxr : x ∈ Ioo 0 rᵢ :=
      ⟨hx.1, (hSr ▸ hx.2).trans_le (min_le_left _ _)⟩
    simpa only [hSf] using hin p (hWU hp).1 x hxr
  · intro p hp y hy
    have hyr : y ∈ Ioo 0 rₒ :=
      ⟨hy.1, (hSr ▸ hy.2).trans_le (min_le_right _ _)⟩
    simpa only [hSg] using hout p (hWU hp).2 y hyr

end Hilbert16.HostCyclicPassage
