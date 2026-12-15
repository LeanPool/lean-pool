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
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedRegularLegs
public import LeanPool.Hilbert16.Proof.Geometry.TransitionOfInternalLegs
public import LeanPool.Hilbert16.Paper.FactorizedDulacTransport

/-! # Regular legs attached to supplied internal corner faces

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps ForwardDulac
open Hilbert16Target (Plane)

/-- Construct centered positive regular coordinate changes and supported transitions
through the supplied internal faces. This asserts existence of the composed physical
transitions; it does not identify their outputs or times with the arbitrary selectors R.
The supplied corner path has already been lifted to the original polynomial field.

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SeparatedRegularAttachment. Proof to be formalized:

1. At zero parameters, concatenate the nominal regular source arc with the positive
axis segment between the original face u or v and the internal face C.u₀ or C.v₀.
These are finite regular segments: the coordinate factors are positive and bounded
away from zero on each closed axis interval. Scalar separation of variables gives
finite positive times, and the chart conjugacy gives original-field solutions.
The face tangents are transverse by invertibility of the chart derivative and the
positive factors. Apply localPassage, with parameters expressed by C.E, to obtain
smooth regular maps and times on signed strips around these reference segments.
Compactness and openness retain each portion in its original support or corner.

2. Extend the zero on each internal face by its invariant axis half-orbit. The scalar
factor bound gives exponential convergence to the vertex. The chart differential
identifies the normalized limit with the corresponding simple eigenray. At nominal
parameters the cut identity fixes its sign to the prescribed source ray; continuity
preserves the sign after shrinking parameters. Apply saddleHalfOrbitComparison to
the extended regular orbit and the supplied stable or unstable branch in the globally
smooth polynomial field. Along the regular tube its inverse time increases at speed
one, and the section has time zero; along the axis the local branch ball avoids the
section. Thus both compared half-orbits have no additional section hit. Their endpoints
coincide, and section injectivity identifies the two zero inputs with stableCoordinate
and unstableCoordinate. The smoothness hypothesis hhits permits smooth stable centering.
The incoming centered map vanishes at zero; the outgoing zero is precisely gap D p k.

3. At zero parameters the source field preserves its boundary factors, hence the strict
interior signs. The inward section side and the positive chart quadrant select the
same side of the incident regular boundary. A transverse chart face therefore takes
small positive interior inputs to positive coordinates. Its regular derivative is
nonzero, hence positive. Apply the same argument to the outgoing leg, using the
inverse regular map. Continuity retains both positive derivatives on a neighborhood.

4. Restrict to a parameter ball with compact closure inside C.W and the regular-map
neighborhoods. Compactness gives a common signed radius and upper derivative bounds,
and positive lower slope bounds at zero. The incoming map therefore takes a common
positive input interval into (0,C.t₀). The corner expansion, its positive exponent
lower bound, and bounded continuous coefficient imply that its output tends uniformly
to zero on this compact parameter set. Reduce the common input radius so the corner
output lies in the outgoing signed strip; also require the radius to be at most ε.
Use the restricted smooth maps to form RegularSectionChanges on C.E '' W.

5. For each positive input, concatenate the incoming regular path, the hphysical
corner path at its endpoint, and the outgoing regular path. Matching endpoints and
the original ODE at each seam give one integral curve on the closed total interval
by finiteIntervalGluing. Keep the IsTransition entry and exit at the ORIGINAL outer
faces, not at the smaller internal faces: the portions from an outer face to an
internal face lie in the positive sector. Positivity of the factorized scalar
coordinates retains this sector on those portions. The pre-entry and post-exit
pieces remain in N.incoming k and N.outgoing k by the compact support restriction.
The regular flight pieces and the corner flight have positive lengths, so the two
seam times are strictly ordered inside the total interval. Section membership follows
from the regular local maps. This supplies the stated IsTransition witness with the
composed output. No equality of independently chosen charts or selectors is assumed.
-/
theorem separatedRegularAttachment {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    (hphysical : ∀ p ∈ C.W, ∀ t ∈ Ioo 0 C.t₀, ∃ (L : ℝ) (path : ℝ → Plane),
      0 < L ∧ IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
      path 0 = H k p (C.u₀, t) ∧ path L = H k p (C.corner (C.E p) t, C.v₀) ∧
      ∀ r ∈ Icc 0 L,
        path r ∈ H k p '' (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) :
    ∃ (W : Set (Parameters s)) (ε' : ℝ) (S : RegularSectionChanges (C.E '' W)),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ C.W ∧
      0 < ε' ∧ ε' ≤ ε ∧
      (∀ p ∈ W, S.outgoing (C.E p) 0 = gap D p k) ∧
      (∀ p ∈ W, ∀ t ∈ Ioo 0 ε',
        S.incoming (C.E p) t ∈ Ioo 0 C.t₀ ∧
        ∃ duration path, IsTransition D N p k t
          (S.outgoing (C.E p) (C.corner (C.E p) (S.incoming (C.E p) t)))
          duration path) := by
  obtain ⟨W, P, S, hW, h0W, hWC, hP, hWP, hPC, hgap, hin, hout⟩ :=
    separatedRegularLegs hT D₀ D N ε buffer R H u v speed A B tube lo hi width
      hgeom hhits hinward k C
  have hexp := C.expansion.mono hPC
  obtain ⟨r, K₁, hrt, hrR, hdomain, hr, _⟩ := factorized_dulac_scalar_transport
    P hP C.nu C.coeff C.corner C.t₀ C.nuMin C.eta C.K
    (C.nu_continuous.mono hPC) C.nu_min_pos
    (fun q hq ↦ C.nu_bound q (hPC hq)) C.eta_lt_one C.eta_lt_ratio
    ⟨hexp.t₀_pos, hexp.eta_pos, hexp.K_pos, hexp.delta_continuous,
      hexp.coeff_continuous, hexp.coeff_pos, hexp.map_differentiable,
      hexp.map_continuous, hexp.derivative_continuous, hexp.remainder,
      hexp.coefficient_ratio⟩
    S.radius S.incoming S.outgoing S.radius_pos S.incoming_smooth S.outgoing_smooth
    S.incoming_zero S.incoming_deriv_pos S.outgoing_deriv_pos
  let S' : RegularSectionChanges (C.E '' W) := {
    radius := S.radius
    radius_pos := S.radius_pos
    incoming := S.incoming
    outgoing := S.outgoing
    incoming_smooth := S.incoming_smooth.mono (prod_mono hWP Subset.rfl)
    outgoing_smooth := S.outgoing_smooth.mono (prod_mono hWP Subset.rfl)
    incoming_zero := fun q hq ↦ S.incoming_zero q (hWP hq)
    incoming_deriv_pos := fun q hq ↦ S.incoming_deriv_pos q (hWP hq)
    outgoing_deriv_pos := fun q hq ↦ S.outgoing_deriv_pos q (hWP hq) }
  refine ⟨W, min r ε, S', hW, h0W, hWC, lt_min hr hgeom.1,
    min_le_right _ _, hgap, ?_⟩
  intro p hp x hx
  have hxr : x ∈ Ioo 0 r := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hinput, houtput⟩ := hdomain (C.E p) (hWP (mem_image_of_mem C.E hp)) x hxr
  have hxS : x ∈ Ioo 0 S.radius := ⟨hx.1, hxr.2.trans hrR⟩
  obtain ⟨hxmem, a, entry, α, hentry, hentrya, hα, hα0, hαa, hincoming, hαsector⟩ :=
    hin p hp x hxS
  obtain ⟨b, β, hb, hβ, hβ0, hβb, hβbox⟩ := hphysical p (hWC hp) _ hinput
  obtain ⟨hymem, c, exit, χ, hexit, hexitc, hχ, hχ0, hχc, hχsector, houtgoing⟩ :=
    hout p hp _ houtput
  have hpD : p ∈ D.parameters := C.W_sub (hWC hp)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcharts, _⟩ := hgeom
  obtain ⟨_, _, _, hbox, _⟩ := hcharts k
  have hβsector : ∀ t ∈ Icc 0 b, β t ∈ N.sector p k := by
    intro t ht
    rw [(hbox p hpD).2.2.2]
    exact hβbox t ht
  obtain ⟨path, hpath⟩ := transitionOfInternalLegs D N p k x
    (S.outgoing (C.E p) (C.corner (C.E p) (S.incoming (C.E p) x)))
    a b c entry exit α β χ hpD hx.1 hxmem hymem hentry hentrya hb hexit hexitc
    hα hβ hχ hα0 (hαa.trans hβ0.symm) (hβb.trans hχ0.symm) hχc
    hincoming hαsector hβsector hχsector houtgoing
  exact ⟨hinput, a + b + c, path, hpath⟩

end Hilbert16.HostCyclicPassage
