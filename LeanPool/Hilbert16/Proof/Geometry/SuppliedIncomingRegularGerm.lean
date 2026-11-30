/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.SuppliedCornerDulac
public import LeanPool.Hilbert16.Proof.Geometry.SuppliedOuterIncomingGerm
public import LeanPool.Hilbert16.Proof.Analysis.StableFaceRegularPassage
public import LeanPool.Hilbert16.Proof.Analysis.PositiveGermComposition
public import LeanPool.Hilbert16.Analysis.IntegralCurveAppend

/-! # A regular passage to a supplied internal face

Source: manuscript §2.4, lines 253–280; corrected forward draft Lemma 2.3 (published as Lemma 7.1).
The physical support seam remains at the original face, outside the internal face.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps ForwardDulac
open Hilbert16Target (Plane)

/-- A centered smooth incoming germ reaches the specified internal stable face.
Only the nominal scalar derivative is asserted positive. Its trajectories retain
an original incoming-support seam strictly between their endpoints.

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SuppliedIncomingRegularGerm. Proof to be formalized:

1. Use hostSaddleConnections on the preceding edge between sectionPosition and
incomingCut. The strict order of these parameters gives a positive finite time;
N.incoming_reference contains the closed regular arc. At its endpoint the supplied
chart agrees with H k 0 (u k,0). On the positive stable axis integrate
u'=-u*A from u k down to C.u₀. Positivity of C.u₀, the strict inequality C.u₀<u k,
and the positive lower bound speed make this a finite positive regular segment.
The chart conjugacy lifts it to the original field. Glue the two closed segments
using integralCurve_append; their joint is the original outer face.

2. Apply localPassage both to the original section-to-outer-face segment and to
the regular axis segment from outer face to internal face. The smooth chart and
its inverse transfer transverse coordinate faces to transverse physical sections;
the coordinate normal component -u*A is nonzero. Use the original physical
section parametrization and H without selecting new charts. Compose the smooth
scalar passages and append their physical paths. Smooth dependence and openness
of N.incoming retain the first closed segment inside it; compact-product
restriction retains the second segment inside the chart rectangle. Both positive
partial times remain positive after shrinking parameters and signed inputs.

3. Identify the preimage of internal coordinate zero with the supplied stable
hit. Extend its axis endpoint forward by u'=-u*A. The factor bound gives
exponential convergence to the vertex. Differentiability of H identifies its
normalized tangent ray; the nominal cut and host edge identify its sign with the
prescribed stable ray. Continuity preserves that sign locally. Apply
saddleHalfOrbitComparison to this extended solution and the supplied stable tail.
On the regular support the inverse tube time increases at unit speed; section
points have tube time zero. The axis tail remains in the section-avoiding local
branch ball, by compact restriction of the nominal terminal edge arc. Thus both
continued half-orbits have no later section hit. Comparison and ODE uniqueness
identify their section endpoints, and section injectivity identifies their
coordinates. Translate the input by stableCoordinate, smooth by hhits, giving
f(p,0)=0 on an open neighborhood.

4. At nominal parameters a small positive section input lies in the strict source
interior by hinward, and nominalDomainInvariance preserves that interior. The
incident boundary factor vanishes on the stable axis and has nonzero transverse
derivative at the face: the boundary is regular and DH is invertible. Its negative
side is the positive chart side, by the quadrant inclusion in hgeom. Thus the
incoming scalar germ takes positive small inputs to positive values. Its derivative
is nonzero by the inverse local passage, hence strictly positive at zero.
Continuity permits restriction so this derivative stays positive and f(p,x)>0
for positive x. Both coordinate signs persist on the second regular segment by
the factorized scalar ODEs. Its closed image therefore lies in N.sector p k,
including the original face seam and the internal endpoint. Restrict to one open
U contained in C.W and one positive signed radius r so section membership,
all smoothness claims, strict partial times, and both support clauses hold.
No compact parameter set or uniform derivative assertion is needed here.
-/
theorem suppliedIncomingRegularGerm {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    ∃ (U : Set (Parameters s)) (r : ℝ) (f : Parameters s → ℝ → ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ C.W ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ f z.1 z.2)
        (U ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ U, f p 0 = 0) ∧ 0 < deriv (f 0) 0 ∧
      (∀ p ∈ U, ∀ x ∈ Ioo 0 r,
        x ∈ centeredInterval D p (previous k) ∧
        ∃ (L entry : ℝ) (path : ℝ → Plane),
          0 < entry ∧ entry < L ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
          path 0 = centeredParametrization D p (previous k) x ∧
          path L = H k p (C.u₀, f p x) ∧
          (∀ t ∈ Icc 0 entry, path t ∈ N.incoming k) ∧
          (∀ t ∈ Icc entry L, path t ∈ N.sector p k)) := by
  obtain ⟨U, r₁, f, hU, h0U, hUD, hr₁, hf, hf0, hfd, hpath⟩ :=
    suppliedOuterIncomingGerm hT D₀ D N ε buffer R H u v speed A B tube lo hi width
      hgeom hhits hinward k
  have hgeometry := hgeom
  rcases hgeometry with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcharts, _, _, _⟩
  obtain ⟨hu, hv, hs, hchart, hH, _, hA, hB, hfield, _, _, _⟩ := hcharts k
  have hsub : C.W ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) ⊆
      D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) :=
    prod_mono C.W_sub Subset.rfl
  obtain ⟨V, δ, g, hV, h0V, hVW, hδ, hg, hg0, hgd, haxis⟩ :=
    stableFaceRegularPassage C.W 0 C.W_open C.zero_mem (A k) (B k)
      (u k) (v k) C.u₀ (speed k) hu hv C.u₀_pos C.u₀_lt hs
      (hA.mono hsub) (hB.mono hsub)
      (fun p hp z hz ↦ ⟨((hfield p (C.W_sub hp)).2 z hz).1,
        ((hfield p (C.W_sub hp)).2 z hz).2.1⟩)
  obtain ⟨W, r, hW, h0W, hWsub, hr, hrr₁, hcomp, hcomp0, hcompd, himage, hpos⟩ :=
    positiveGermComposition U V 0 r₁ δ f g hU hV h0U h0V hr₁ hδ
      hf hg hf0 hg0 hfd hgd
  refine ⟨W, r, (fun p x ↦ g p (f p x)), hW, h0W,
    (fun p hp ↦ hVW (hWsub hp).2), hr, hcomp, hcomp0, hcompd, ?_⟩
  intro p hp x hx
  have hpU := (hWsub hp).1
  have hpV := (hWsub hp).2
  have hpD := hUD hpU
  have hxr : x ∈ Ioo (-r) r := ⟨(neg_neg_of_pos hr).trans hx.1, hx.2⟩
  have hxr₁ : x ∈ Ioo (-r₁) r₁ :=
    ⟨lt_of_le_of_lt (neg_le_neg hrr₁) hxr.1, hxr.2.trans_le hrr₁⟩
  obtain ⟨hxdom, entry, α, hentry, hα, hα0, hαend, hαsupport⟩ := hpath p hpU x hxr₁
  obtain ⟨L, β, hL, hβ0, hβend, hβbox, hβ⟩ :=
    haxis p hpV (f p x) ⟨hpos p hp x hx, (himage p hp x hxr).2⟩
  have hβlarge (t : ℝ) (ht : t ∈ Icc 0 L) :
      β t ∈ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k) := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hβbox t ht
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hHs : ContDiffOn ℝ ∞ (H k p)
      (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) :=
    hH.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hpD, hz⟩)
  have hHβ : IsIntegralCurveOn (fun t ↦ H k p (β t))
      (fun _ ↦ parameterField d T p) (Icc 0 L) := by
    intro t ht
    have hd := ((hHs.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hβlarge t ht))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hβ t ht)
    rw [((hfield p hpD).2 (β t) (hβlarge t ht)).2.2] at hd
    exact hd.hasDerivWithinAt
  obtain ⟨path, hode, hleft, hright⟩ := integralCurve_append (parameterField d T p)
    entry L hentry.le hL.le α (fun t ↦ H k p (β t)) hα hHβ (by rw [hβ0, hαend])
  refine ⟨hxdom, entry + L, entry, path, hentry, by linarith, hode, ?_, ?_, ?_, ?_⟩
  · exact (hleft 0 ⟨le_rfl, hentry.le⟩).trans hα0
  · rw [hright L ⟨hL.le, le_rfl⟩, hβend]
  · intro t ht
    rw [hleft t ht]
    exact hαsupport t ht
  · intro t ht
    have htL : t - entry ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq := hright (t - entry) htL
    rw [add_sub_cancel] at heq
    rw [heq, (hchart p hpD).2.2.2]
    exact ⟨β (t - entry), hβbox (t - entry) htL, rfl⟩

end Hilbert16.HostCyclicPassage
