/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGermConstruction
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGermIdentification

/-! # Smooth continuation and branch identification for nominal source legs

Source: manuscript §2.4, lines 253–274.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Continue the two supplied nominal regular legs, with their prescribed branch centers.

Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SourceCornerRegularContinuation.
Proof to be formalized:

1. Work first in pair coordinates via the fixed Plane equivalence. On a small
parameter neighborhood contained in C.W, the moving physical sections are the
original parametrizations translated by stableCoordinate(p). They are jointly
smooth by hsmooth. Their valid intervals contain zero uniformly after shrinking,
because the stable coordinate vanishes at zero. The face sections are H(p,(u,x))
and H(p,(y,v)). Restrict x,y to small symmetric intervals inside the chart square.
The chart and its inverse are smooth on these open sets, so their state derivatives
are inverse isomorphisms. The factorized field on the faces has normal component
-u*A<0 or v*B>0, proving face transversality. The physical sections are transverse
by LocalData. Section injectivity is inherited from the supplied section and chart.

2. Apply localPassage to hinpath and houtpath, using the full field domain and
parameterField_contDiff. The nonzero velocities and positive reference times are
explicit hypotheses. Transfer back to Plane, retaining the smooth scalar maps,
smooth positive times and closed-interval original-field paths. Initially the
outgoing physical target is centered at its nominal origin; subtract the supplied
stableCoordinate to center its scalar output. Continuity keeps the output in the
centered interval. No differentiability of a saddle passage at zero is used.

3. Identify the positive chart axis rays. Differentiating the exact conjugacy at
zero makes each chart tangent a nonzero stable or unstable eigenvector. The source
vertex jet has simple real eigenspaces and the supplied rays select these same
spaces. At nominal parameters hin and hout identify the positive tangents with
the actual incident edges. Their normalized rays therefore agree with the supplied
rays. Continuity of both normalized rays retains this sign on a neighborhood of
zero. The scalar axis equations give half-orbits of fixed sign tending to the
vertex; differentiability of H at zero gives precisely these normalized limits.

4. The closed axis segments up to u and v lie at nominal parameters in the
respective LocalData saddle balls: hin and hout place every nonzero point beyond
the old cuts, and the vertex is in its own ball. Compactness retains this inclusion
for nearby parameters. Their tails therefore avoid the entire physical section.
For each nominal finite leg choose a sufficiently small closed physical section
subpatch around zero. Injectivity of the reference trajectory separates the compact
part away from the section endpoint from this subpatch; the transverse section
chart prevents a second hit on the short part near that endpoint. Compact separation
and transversality persist for nearby parameters. Thus each perturbed finite leg
avoids this fixed subpatch except at its selected endpoint. The infinite axis tail
avoids the entire section by the ball inclusion. Continuity of both supplied hit
coordinates and of the implicit root keeps all compared endpoints inside the same
subpatch. No compactness or closedness of the whole open section image is assumed.

5. For the incoming map, its nonzero scalar derivative permits the parameter
implicit function theorem to solve incoming(p,b(p))=0 near b(0)=0. Append the stable
axis tail to the finite leg. Compare this continued forward half-orbit with the
supplied stable hit, applying saddleHalfOrbitComparison in the full field domain
(hglobal). Their common ray and their no-further-hit properties for this subpatch force equal
section endpoints; section injectivity makes b(p)=0 in centered coordinates. For
the outgoing leg append the unstable axis tail backward in time and apply the same
argument to the supplied unstable hit. Its centered endpoint is exactly
unstableCoordinate(p)-stableCoordinate(p), which is gap D₀ p k.

6. At nominal parameters both positive axes bound the source interior sector.
Indeed the two active source factors vanish on the respective axes and their
independent gradients, with hostCornerOrientation, select the quadrant between the
incoming and outgoing rays; the remaining factor is negative. The nominal flow
preserves the source domain. The positive physical coordinate lies in this domain
by hinward. Thus the nonzero scalar derivatives of both regular passages are
positive at zero. Continuity of the derivatives shrinks parameters so their values
at scalar zero remain positive. Intersect the parameter neighborhoods with C.W
and shrink the open map domains about (0,0) to retain all interval, positivity and
endpoint assertions. Extend functions arbitrarily outside those domains. -/
theorem sourceCornerRegularContinuation {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hin : ∀ u ∈ Ioo 0 C.radius, C.H 0 (u, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ v ∈ Ioo 0 C.radius, C.H 0 (0, v) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k))
    (u v : ℝ) (hu : u ∈ Ioo 0 C.radius) (hv : v ∈ Ioo 0 C.radius)
    (hinpath : ∃ (L : ℝ) (α : ℝ → Hilbert16Target.Plane), 0 < L ∧
      α 0 = centeredParametrization D₀ 0 (previous k) 0 ∧
      α L = C.H 0 (u, 0) ∧ Function.Injective α ∧
      (∀ t, HasDerivAt α (parameterField d T 0 (α t)) t) ∧
      (∀ t, parameterField d T 0 (α t) ≠ 0))
    (houtpath : ∃ (L : ℝ) (γ : ℝ → Hilbert16Target.Plane), 0 < L ∧
      γ 0 = C.H 0 (0, v) ∧ γ L = centeredParametrization D₀ 0 k 0 ∧
      Function.Injective γ ∧
      (∀ t, HasDerivAt γ (parameterField d T 0 (γ t)) t) ∧
      (∀ t, parameterField d T 0 (γ t) ≠ 0)) :
      ∃ (W : Set (Parameters s)), IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ C.W ∧
      ∃ (A B : Set (Parameters s × ℝ))
        (incoming outgoing a c : Parameters s → ℝ → ℝ),
        IsOpen A ∧ (0, 0) ∈ A ∧ IsOpen B ∧ (0, 0) ∈ B ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ incoming z.1 z.2) A ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ outgoing z.1 z.2) B ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ a z.1 z.2) A ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ c z.1 z.2) B ∧
        (∀ p ∈ W, (p, 0) ∈ A → incoming p 0 = 0 ∧ 0 < deriv (incoming p) 0) ∧
        (∀ p ∈ W, (p, 0) ∈ B → 0 < deriv (outgoing p) 0) ∧
        (∀ p ∈ W, (p, 0) ∈ B → outgoing p 0 = gap D₀ p k) ∧
        (∀ p ∈ W, ∀ x, (p, x) ∈ A →
          x ∈ centeredInterval D₀ p (previous k) ∧ 0 < a p x ∧
          ∃ α : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 (a p x)) ∧
            α 0 = centeredParametrization D₀ p (previous k) x ∧
            α (a p x) = C.H p (u, incoming p x)) ∧
        (∀ p ∈ W, ∀ y, (p, y) ∈ B →
          outgoing p y ∈ centeredInterval D₀ p k ∧ 0 < c p y ∧
          ∃ γ : ℝ → Hilbert16Target.Plane,
            IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Icc 0 (c p y)) ∧
            γ 0 = C.H p (y, v) ∧
            γ (c p y) = centeredParametrization D₀ p k (outgoing p y)) := by
  obtain ⟨P⟩ := sourceCornerRegularGerms d T hT D₀ hglobal hsmooth k C
    u v hu hv hinpath houtpath
  obtain ⟨hinpos, houtpos, W₀, hW₀, h0W₀, hW₀P, hinzero, houtgap⟩ :=
    sourceCornerRegularGermIdentification d T hT D₀ hglobal hstrip hsmooth hinward
      k C hin hout u v hu hv hinpath houtpath P
  -- Smoothness on an open product-domain germ makes its scalar derivative
  -- continuous in the parameter at zero. Apply this to each regular leg.
  have positive_near (A : Set (Parameters s × ℝ)) (f : Parameters s → ℝ → ℝ)
      (hA : IsOpen A) (h0A : (0, 0) ∈ A)
      (hf : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ f z.1 z.2) A)
      (hpos : 0 < deriv (f 0) 0) :
      ∃ V : Set (Parameters s), IsOpen V ∧ (0 : Parameters s) ∈ V ∧
        ∀ p ∈ V, (p, 0) ∈ A ∧ 0 < deriv (f p) 0 := by
    let F : Parameters s × ℝ → ℝ := fun z ↦ f z.1 z.2
    have hpartial (p : Parameters s) (hp : (p, 0) ∈ A) :
        deriv (f p) 0 = fderiv ℝ F (p, 0) (0, 1) := by
      have hfd := (hf.contDiffAt (hA.mem_nhds hp)).differentiableAt (by simp)
      exact (hfd.hasFDerivAt.comp 0
        (hasFDerivAt_prodMk_right p (0 : ℝ))).hasDerivAt.deriv
    have hi : ContinuousAt (fun p : Parameters s ↦ (p, (0 : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hdf : ContinuousAt (fderiv ℝ F) (0, 0) :=
      (hf.continuousOn_fderiv_of_isOpen hA (by simp)).continuousAt (hA.mem_nhds h0A)
    have hdfp : ContinuousAt (fun p : Parameters s ↦ fderiv ℝ F (p, 0)) 0 :=
      hdf.comp (f := fun p : Parameters s ↦ (p, (0 : ℝ))) hi
    have hc : ContinuousAt (fun p : Parameters s ↦ fderiv ℝ F (p, 0) (0, 1)) 0 :=
      hdfp.clm_apply continuousAt_const
    have hpos' : 0 < fderiv ℝ F (0, 0) (0, 1) := by
      rw [← hpartial 0 h0A]
      exact hpos
    have ha : {p : Parameters s | (p, (0 : ℝ)) ∈ A} ∈ nhds 0 :=
      hi.preimage_mem_nhds (hA.mem_nhds h0A)
    obtain ⟨V, hVsub, hV, h0V⟩ := mem_nhds_iff.mp
      (Filter.inter_mem ha (hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos')))
    refine ⟨V, hV, h0V, ?_⟩
    intro p hp
    obtain ⟨hpA, hpderiv⟩ := hVsub hp
    exact ⟨hpA, by rw [hpartial p hpA]; exact hpderiv⟩
  obtain ⟨Vi, hVi, h0Vi, hi⟩ :=
    positive_near P.A P.incoming P.open_A P.zero_A P.incoming_smooth hinpos
  obtain ⟨Vo, hVo, h0Vo, ho⟩ :=
    positive_near P.B P.outgoing P.open_B P.zero_B P.outgoing_smooth houtpos
  refine ⟨W₀ ∩ (Vi ∩ Vo), hW₀.inter (hVi.inter hVo), ⟨h0W₀, h0Vi, h0Vo⟩,
    fun p hp ↦ P.sub_W (hW₀P hp.1), P.A, P.B, P.incoming, P.outgoing, P.a, P.c,
    P.open_A, P.zero_A, P.open_B, P.zero_B, P.incoming_smooth, P.outgoing_smooth,
    P.a_smooth, P.c_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hpA
    exact ⟨hinzero p hp.1 hpA, (hi p hp.2.1).2⟩
  · intro p hp _
    exact (ho p hp.2.2).2
  · intro p hp hpB
    exact houtgap p hp.1 hpB
  · intro p hp x hx
    exact P.incoming_path p (hW₀P hp.1) x hx
  · intro p hp y hy
    exact P.outgoing_path p (hW₀P hp.1) y hy

end Hilbert16
