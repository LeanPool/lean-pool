/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.SupportedIncomingLegGerm
public import LeanPool.Hilbert16.Proof.Geometry.SupportedOutgoingLeg
public import LeanPool.Hilbert16.Proof.Analysis.UniformPositiveLinearControl

/-! # The two supported regular legs of a specified corner

Source: §2.4, lines 269–280, and PROOF_ROUTE Section 2 items 4–5.
This statement supplies only finite regular passages; it does not cross the saddle.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Supported regular transport to and from the prescribed faces, with a uniform
linear upper bound on the incoming face coordinate.

Source: §2.4, lines 269–280. DAG: G11B_SupportedRegularLegs.
Proof: The complete nominal connections from hostSaddleConnections give positive
finite flight times from the incoming section to its cut and from the outgoing cut
to its section. Positivity follows from the strict order of the cut parameters.
Their closed images lie in the specified support interiors by G.incoming_interior
and G.outgoing_interior. Extend both finite time intervals a little inside those
interiors. The chart conjugacy and A,B>=speed>0 make each face transverse; the
smooth inverse chart transfers this assertion to the physical plane. The supplied
sections are transverse by LocalData. Apply localPassage to each reference arc,
with its domain restricted to the corresponding support interior. Restrict the
parameters and scalar inputs so all extended paths stay in those interiors. The
compact-product neighborhood theorem makes this restriction uniform in time.

Identify the incoming regular map's zero with D0's moving stable hit. On the
positive stable chart axis the scalar equation u'=-u*A gives a forward half-orbit
tending to the saddle. Its normalized limiting tangent is the prescribed stable
ray: at zero this follows from the incident edge and the cut identity; the simple
eigenline and continuity retain the sign near zero. Apply saddleHalfOrbitComparison
to this tail and the supplied stable tail. ODE uniqueness then identifies their
finite continuations in the selected corridor and transverse time window. The
no-earlier-section-hit clause of the supplied tail selects precisely that hit.
The same argument with reversed time identifies the outgoing face center with
the supplied unstable section hit. It is essential to use these selected hits,
rather than choosing another global crossing of the section.

The nominal positive section side is in the source interior by hinward. In the
nominal chart this is the positive quadrant: the two chart axes are the incident
boundary branches, and the chart positive quadrant lies in that interior by
G.charts. Hence the incoming scalar passage has positive derivative at zero.
Its derivative is nonzero by transversality; shrink the neighborhood so it stays
positive. Translate the section input by the retained stableCoordinate, which is
smooth by hhits and G.sections. The resulting smooth map f satisfies f(p,0)=0.
On a small compact parameter/input product its x derivative has a finite positive
upper bound M. The mean value theorem gives 0<f(p,x)<=M*x for 0<x<r. Restrict r
so the incoming map stays in the selected face patch and the centered input stays
in the retained physical section. On the outgoing side choose delta>0 inside the
face patch and use continuity at the unstable hit to keep its physical output in
the retained section; subtract the outgoing stable center to define y. The hit
coordinates vanish at parameter zero, and the retained radii are positive, so
these restrictions retain an open neighborhood of zero. Intersect all parameter
neighborhoods with G.D.parameters, preserving positive flight times and supports.
-/
theorem supportedRegularLegs {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s)
    (k : Edge s) :
    ∃ (W : Set (Parameters s)) (r δ M : ℝ),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ G.D.parameters ∧
      0 < r ∧ 0 < δ ∧ 0 < M ∧
      (∀ p ∈ W, ∀ x ∈ Ioo (0 : ℝ) r,
        x ∈ HostSectionGaps.centeredInterval G.D p (previous k) ∧
        ∃ (a time : ℝ) (path : ℝ → Plane), 0 < a ∧ a ≤ M * x ∧ 0 < time ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 time) ∧
          path 0 = HostSectionGaps.centeredParametrization G.D p (previous k) x ∧
          path time = G.H k p (G.u k, a) ∧
          ∀ t ∈ Icc 0 time, path t ∈ G.K.incoming k) ∧
      (∀ p ∈ W, ∀ b ∈ Ioo (0 : ℝ) δ,
        ∃ (y time : ℝ) (path : ℝ → Plane),
          y ∈ HostSectionGaps.centeredInterval G.D p k ∧ 0 < time ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 time) ∧
          path 0 = G.H k p (b, G.v k) ∧
          path time = HostSectionGaps.centeredParametrization G.D p k y ∧
          ∀ t ∈ Icc 0 time, path t ∈ G.K.outgoing k) := by
  obtain ⟨U, R, f, hU, h0U, hUD, hR, hf0, hf, hfc, hfpos, hin⟩ :=
    supportedIncomingLegGerm hT G (fun e ↦ (hhits e).1) hinward k
  obtain ⟨W, r, M, hW, h0W, hWU, hr, hrR, hM, hbound⟩ :=
    uniformPositiveLinearControl U 0 R f (fun p x ↦ deriv (f p) x)
      hU h0U hR hf hf0 hfc hfpos
  obtain ⟨V, δ, hV, h0V, hVD, hδ, hout⟩ := supportedOutgoingLeg hT G k
  refine ⟨W ∩ V, r, δ, M, hW.inter hV, ⟨h0W, h0V⟩,
    fun p hp ↦ hUD (hWU hp.1), hr, hδ, hM, ?_, ?_⟩
  · intro p hp x hx
    have hxR : x ∈ Ioo (-R) R :=
      ⟨(neg_neg_of_pos hR).trans hx.1, hx.2.trans_le hrR⟩
    obtain ⟨hxdom, time, path, htime, hode, hstart, hend, hsupport⟩ :=
      hin p (hWU hp.1) x hxR
    obtain ⟨hpos, hle⟩ := hbound p hp.1 x hx
    exact ⟨hxdom, f p x, time, path, hpos, hle, htime, hode, hstart, hend, hsupport⟩
  · intro p hp b hb
    obtain ⟨z, time, path, hz, htime, hode, hstart, hend, hsupport⟩ :=
      hout p hp.2 b ⟨(neg_neg_of_pos hδ).trans hb.1, hb.2⟩
    refine ⟨z - HostSectionGaps.movingCenter G.D p k, time, path, ?_,
      htime, hode, hstart, ?_, hsupport⟩
    · exact ⟨sub_lt_sub_right hz.1 _, sub_lt_sub_right hz.2 _⟩
    · simpa only [HostSectionGaps.centeredParametrization, add_sub_cancel] using hend

end Hilbert16.HostCyclicPassage
