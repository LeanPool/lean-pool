/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSaddleConnections
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.NominalDomainInvariance
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Proof.Geometry.OpenIncoming.SupportedIncomingUncentered
public import LeanPool.Hilbert16.Proof.Geometry.OpenIncoming.IncomingPassageCenter
public import LeanPool.Hilbert16.Proof.Geometry.OpenIncoming.IncomingPassageOrientation

/-! # Centered incoming transport to the supplied outer face
Source: manuscript §2.4, lines 253–280, corrected forward draft Lemma 2.3 (published as Lemma 7.1).
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The regular incoming leg to the original supplied face, before extending to
an internal face. Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2
items 4–5. DAG: G11_SuppliedOuterIncomingGerm.
Proof to be formalized:
Use hostSaddleConnections on the preceding edge from sectionPosition to incomingCut.
Their strict order gives a positive finite flight, whose closed image is contained
in N.incoming by incoming_reference. Openness extends this regular corridor at
both ends. Apply localPassage to the physical section and the face y ↦ H(k,p,(u,y)).
The chart and its smooth inverse transfer transversality from (-u*A,0) and (0,1),
which are independent since u and A are positive. Shrink parameters and signed
inputs to keep the closed trajectories inside N.incoming. The resulting scalar
map F is smooth with F(0,0)=0 and nonzero nominal derivative.

Identify its moving root with stableCoordinate. The positive chart stable axis
has a forward tail tending exponentially to the saddle, using A≥speed>0.
The derivative of H at the saddle identifies its normalized tangent with the
stable eigenray. The nominal cut and incident edge fix the positive sign;
continuity preserves it after shrinking parameters. The nominal closed axis
segment from the cut to the vertex is the terminal edge arc in the supplied local
branch ball. Compact restriction keeps the perturbed tail there; that ball avoids
the whole physical section. On the finite incoming leg, the supplied inverse tube
time increases at unit speed, while every section point has tube time zero.
Thus the continued tail has no second section hit. saddleHalfOrbitComparison
with the supplied stable tail, followed by ODE uniqueness, identifies the section
endpoints; a nonzero time shift would force a forbidden later section hit.
Section injectivity identifies the scalar root. Translate by the supplied stable
coordinate, smooth by hhits, to get f(p,0)=0.

At nominal parameters hinward places small positive section inputs in the strict
source domain. nominalDomainInvariance preserves the incident boundary signs.
The stable axis is its incident boundary branch; its transverse factor derivative
is nonzero since the source boundary is regular and DH is invertible. The chart's
positive-quadrant inclusion identifies the negative factor side with positive
face coordinate. Hence f(0,x)>0 for small x>0. Its nonzero derivative implies
strictly positive derivative at zero. Finally shrink the signed input radius
and open parameter set so the centered inputs lie in their physical intervals.
All paths, including signed and zero inputs, remain in the original incoming
support; there is no assertion that this leg is inside the corner sector.
-/
theorem suppliedOuterIncomingGerm {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
        ChebyshevData.domain s) (k : Edge s) :
    ∃ (U : Set (Parameters s)) (r : ℝ) (f : Parameters s → ℝ → ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ D.parameters ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ f z.1 z.2)
        (U ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ U, f p 0 = 0) ∧ 0 < deriv (f 0) 0 ∧
      ∀ p ∈ U, ∀ x ∈ Ioo (-r) r,
        x ∈ centeredInterval D p (previous k) ∧
        ∃ (L : ℝ) (path : ℝ → Plane), 0 < L ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
          path 0 = centeredParametrization D p (previous k) x ∧
          path L = H k p (u k, f p x) ∧
          ∀ t ∈ Icc 0 L, path t ∈ N.incoming k := by
  rcases hgeom with ⟨_, _, _, _, hwidths, _, _, _, _, _, _, _, _, _, _,
    hcharts, _, htubes, _⟩
  let G : OpenIncoming.Geometry D := {
    N := N, H := H, u := u, v := v, speed := speed, A := A, B := B
    tube := tube, lo := lo, hi := hi, width := width
    widths := fun e ↦ (hwidths e).1
    charts := hcharts, tubes := htubes }
  obtain ⟨P⟩ := OpenIncoming.supportedIncomingUncentered hT G k
  let c : Parameters s → ℝ := fun p ↦ movingCenter D p (previous k)
  have hc : ContDiffOn ℝ ∞ c D.parameters := (hhits (previous k)).1
  have hc0 : c 0 = 0 := (D.localData (previous k)).stable_zero
  have hcc : ContinuousAt c 0 :=
    hc.continuousOn.continuousAt (G.parameters_open.mem_nhds G.zero_mem)
  obtain ⟨W, hW, h0W, hWP, hcenter⟩ := OpenIncoming.incomingPassageCenter hT G k P hcc
  have hr : 0 < P.radius / 2 := half_pos P.radius_pos
  have hsmall : {p | c p ∈ Ioo (-(P.radius / 2)) (P.radius / 2)} ∈ nhds 0 :=
    hcc (by rw [hc0]; exact Ioo_mem_nhds (neg_neg_of_pos hr) hr)
  obtain ⟨V, hVsmall, hV, h0V⟩ := mem_nhds_iff.mp hsmall
  let U := W ∩ V
  have hU : IsOpen U := hW.inter hV
  have h0U : (0 : Parameters s) ∈ U := ⟨h0W, h0V⟩
  have hUP : U ⊆ P.parameters := fun p hp ↦ hWP hp.1
  have hUD : U ⊆ D.parameters := hUP.trans P.parameters_sub
  have hshift (p : Parameters s) (hp : p ∈ U) (x : ℝ)
      (hx : x ∈ Ioo (-(P.radius / 2)) (P.radius / 2)) :
      c p + x ∈ Ioo (-P.radius) P.radius := by
    obtain ⟨hcl, hcr⟩ := hVsmall hp.2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let f : Parameters s → ℝ → ℝ := fun p x ↦ P.map p (c p + x)
  let sectionDomain := U ×ˢ Ioo (-(P.radius / 2)) (P.radius / 2)
  have hf : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ f z.1 z.2) sectionDomain := by
    have hcenter := hc.comp (s := sectionDomain) contDiffOn_fst (fun _ hz ↦ hUD hz.1)
    apply P.smooth.comp (contDiffOn_fst.prodMk (hcenter.add contDiffOn_snd))
    intro z hz
    exact ⟨hUP hz.1, hshift z.1 hz.1 z.2 hz.2⟩
  have hpos : 0 < deriv (P.map 0) 0 := by
    apply OpenIncoming.incomingPassageOrientation hT G k P
    obtain ⟨a, ha, hin⟩ := hinward
    exact ⟨a, ha, hin (previous k)⟩
  refine ⟨U, P.radius / 2, f, hU, h0U, hUD, hr, hf, ?_, ?_, ?_⟩
  · intro p hp
    simpa only [f, add_zero] using hcenter p hp.1
  · simpa only [f, hc0, zero_add] using hpos
  · intro p hp x hx
    have hs := hshift p hp x hx
    refine ⟨?_, P.trajectory p (hUP hp) (c p + x) hs⟩
    change -(D.localData (previous k)).crossSection.radius - c p < x ∧
      x < (D.localData (previous k)).crossSection.radius - c p
    exact ⟨by linarith [P.radius_lt, hs.1], by linarith [P.radius_lt, hs.2]⟩

end Hilbert16.HostCyclicPassage
