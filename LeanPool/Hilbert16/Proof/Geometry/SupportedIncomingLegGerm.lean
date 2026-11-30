/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.SupportedIncomingUncentered
public import LeanPool.Hilbert16.Proof.Geometry.IncomingPassageCenter
public import LeanPool.Hilbert16.Proof.Geometry.IncomingPassageOrientation
public import LeanPool.Hilbert16.Proof.Analysis.ScalarFiberDerivative

/-! # The centered germ of the incoming regular passage

Source: §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
This is a regular passage to a prescribed face, before any saddle crossing.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The incoming regular passage has a centered scalar germ, with positive derivative
at the nominal origin, and its actual finite trajectories stay in the incoming support.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
PROOF_ROUTE Section 2 items 4–5. This expands the regular factor implicit in the source.

Proof: Use hostSaddleConnections on the preceding edge at parameter zero. The strict
order sectionPosition < incomingCut gives a positive finite flight between the two
specified points, and G.incoming_interior contains its closed image. Extend the arc
slightly at both ends while remaining in that interior. At the endpoint the coordinate
vector field is (-u*A,0), whose first component is nonzero. The smooth chart and its
smooth inverse transfer this transversality to the face a ↦ H(p,(u,a)). The initial
section is transverse by LocalData. Apply localPassage on the open regular part of
the incoming support interior. It gives a jointly smooth scalar passage F(p,s),
positive flight times, and trajectories confined to that support. Its scalar
derivative is nonzero since it has a smooth backward passage inverse.

Identify F(p,stableCoordinate(p))=0 before translating. The positive stable chart
axis solves u'=-u*A, stays on the axis, and tends to the vertex because A>=speed>0.
Its normalized ray is the normalized image of the positive u direction under DH(0).
At nominal parameters the cut identity and uniqueness on the reference edge identify
this ray with the prescribed incoming edge ray. Both rays vary continuously and
belong to the same one-dimensional stable eigenspace, so after shrinking parameters
their signs agree. Continue the chart-axis tail backward across the selected finite
regular passage to the section. The entire compact incoming support is in G.tube's
nominal target. Compact-product restriction keeps it in that target at nearby
parameters. Its inverse time coordinate increases at unit speed along solutions;
every retained section point has time coordinate zero. Thus a regular leg starting
on this section has no further hit anywhere in the retained section. At nominal
parameters the closed chart-axis segment from the cut to the vertex is the terminal
edge arc in LocalData's open local ball. Its compactness keeps the perturbed axis
segment in that ball, which avoids the whole section. The continued stable tail
therefore also has no further hit. Compare it with LocalData's supplied stable tail
using saddleHalfOrbitComparison, and extend equality by local ODE uniqueness. If one
endpoint occurred strictly later on the other tail it would be a forbidden section
hit; hence the endpoints coincide and section injectivity identifies their
coordinates. The smooth supplied center stays in the local passage's input patch,
so this proves the required identity for all nearby parameters.

The positive nominal section side lies in the source domain by hinward. The nominal
field preserves its incident boundary factors, so these nearby finite transported
points remain on that side. The two coordinate axes are precisely the incident
boundary branches near the saddle: they are the invariant stable and unstable
branches through the source vertex. The source's transverse boundary sector and
G.charts' positive-quadrant inclusion identify its interior with positive face
coordinate near the incoming cut. Thus F(0,s)>0 for small positive s. Its nonzero
derivative at zero is consequently positive. Set f(p,x)=F(p,stableCoordinate(p)+x).
The three geometric steps above are isolated in supportedIncomingUncentered,
incomingPassageCenter and incomingPassageOrientation; they remain named proof
obligations. The proof below performs the following analytic assembly.
The retained and original centers agree by G.sections. Smoothness of the supplied
center and the regular passage gives differentiability in x and continuity of this
derivative at (0,0). Finally shrink to an open parameter neighborhood and symmetric
input interval using continuity of the center, the positive retained section radius,
and compact control of the finite paths. This gives the centered domain, endpoints,
and support assertions also for negative x and for x=0. No linear bound is assumed.
-/
theorem supportedIncomingLegGerm {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (hhits : ∀ e : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData e).stableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ e : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData e).crossSection.parametrization x) ∈
        ChebyshevData.domain s)
    (k : Edge s) :
    ∃ (U : Set (Parameters s)) (R : ℝ) (f : Parameters s → ℝ → ℝ),
      IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ G.D.parameters ∧ 0 < R ∧
      (∀ p ∈ U, f p 0 = 0) ∧
      (∀ p ∈ U, ∀ x ∈ Ioo (-R) R, HasDerivAt (f p) (deriv (f p) x) x) ∧
      ContinuousAt (fun z : Parameters s × ℝ ↦ deriv (f z.1) z.2) (0, 0) ∧
      0 < deriv (f 0) 0 ∧
      ∀ p ∈ U, ∀ x ∈ Ioo (-R) R,
        x ∈ HostSectionGaps.centeredInterval G.D p (previous k) ∧
        ∃ (time : ℝ) (path : ℝ → Plane), 0 < time ∧
          IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 time) ∧
          path 0 = HostSectionGaps.centeredParametrization G.D p (previous k) x ∧
          path time = G.H k p (G.u k, f p x) ∧
          ∀ t ∈ Icc 0 time, path t ∈ G.K.incoming k := by
  obtain ⟨P⟩ := supportedIncomingUncentered hT G k
  let c : Parameters s → ℝ := fun p ↦ HostSectionGaps.movingCenter G.D p (previous k)
  have hc : ContDiffOn ℝ ∞ c G.D.parameters :=
    ((hhits (previous k)).mono G.parameters_sub).congr
      (fun p hp ↦ ((G.sections (previous k)).2.2.2 p hp).1)
  have hc0 : c 0 = 0 := (G.D.localData (previous k)).stable_zero
  have hcc : ContinuousAt c 0 :=
    hc.continuousOn.continuousAt (G.parameters_open.mem_nhds G.zero_mem)
  obtain ⟨W, hW, h0W, hWP, hcenter⟩ := incomingPassageCenter hT G k P hcc
  have hr : 0 < P.radius / 2 := half_pos P.radius_pos
  have hsmall : {p | c p ∈ Ioo (-(P.radius / 2)) (P.radius / 2)} ∈ nhds 0 :=
    hcc (by rw [hc0]; exact Ioo_mem_nhds (neg_neg_of_pos hr) hr)
  obtain ⟨V, hVsmall, hV, h0V⟩ := mem_nhds_iff.mp hsmall
  let U := W ∩ V
  have hU : IsOpen U := hW.inter hV
  have h0U : (0 : Parameters s) ∈ U := ⟨h0W, h0V⟩
  have hUP : U ⊆ P.parameters := fun p hp ↦ hWP hp.1
  have hUD : U ⊆ G.D.parameters := hUP.trans P.parameters_sub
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
  obtain ⟨hderiv, hcontinuous⟩ := scalarFiberDerivative
    (fun z : Parameters s × ℝ ↦ f z.1 z.2)
    (U ×ˢ Ioo (-(P.radius / 2)) (P.radius / 2))
    (hU.prod isOpen_Ioo) (hf.of_le (by simp))
  have hpos : 0 < deriv (P.map 0) 0 := by
    apply incomingPassageOrientation hT G k P
    obtain ⟨a, ha, hin⟩ := hinward
    exact ⟨a, ha, hin (previous k)⟩
  refine ⟨U, P.radius / 2, f, hU, h0U, hUD, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simpa only [f, add_zero] using hcenter p hp.1
  · intro p hp x hx
    exact hderiv (p, x) ⟨hp, hx⟩
  · exact hcontinuous.continuousAt ((hU.prod isOpen_Ioo).mem_nhds
      ⟨h0U, neg_neg_of_pos hr, hr⟩)
  · simpa only [f, hc0, zero_add] using hpos
  · intro p hp x hx
    have hs := hshift p hp x hx
    refine ⟨?_, P.trajectory p (hUP hp) (c p + x) hs⟩
    change -(G.D.localData (previous k)).crossSection.radius - c p < x ∧
      x < (G.D.localData (previous k)).crossSection.radius - c p
    exact ⟨by linarith [P.radius_lt, hs.1], by linarith [P.radius_lt, hs.2]⟩

end Hilbert16.HostCyclicPassage
