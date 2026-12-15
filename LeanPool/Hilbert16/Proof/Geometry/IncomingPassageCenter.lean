/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.IncomingRegularPassage
public import LeanPool.Hilbert16.Proof.Geometry.IncomingAxisTail
public import LeanPool.Hilbert16.Proof.Geometry.IncomingSupportNoReturn
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint
public import LeanPool.Hilbert16.Proof.Analysis.ForwardHalfOrbitGluing
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Identifying the zero of an incoming regular passage

Source: §2.3, lines 239–250, and §2.4, lines 269–280.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- The regular passage's zero is the supplied stable section hit, locally in
parameters. Only continuity of that hit at zero is needed here.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3 lines 239–250,
§2.4 lines 269–280; PROOF_ROUTE Section 2 items 3–5. This expands the branch
identification required when using the source's moving section origin.

Proof: The positive chart axis satisfies u'=-u*A with A>=speed>0. Starting at
(u,0), its solution stays in 0<u(t)<=u, exists for all positive time and tends
exponentially to zero. Smoothness at zero gives the normalized limiting ray as
the normalization of DH(0)(1,0). At zero parameters, uniqueness and the nominal
cut identity identify this axis with the terminal source edge, with the incoming
ray. The chart tangent is a stable eigenvector. The supplied incoming ray is in
the same simple stable eigenspace. Both unit rays are continuous in parameters,
so their sign agrees on a neighborhood of zero.

At nominal parameters the full closed axis segment from vertex to cut is the
terminal reference edge arc: positivity of the edge speed and uniqueness give
the same orbit from the cut, and both approach the vertex. This compact segment
lies in LocalData's open incoming ball, including the vertex because its radius
is positive. Compact-product restriction keeps the perturbed closed segment in
that ball, which is disjoint from the entire retained section.

The smooth scalar passage has nonzero derivative at (0,0). The parameter implicit
function theorem gives a unique small smooth input b(p) with map(p,b(p))=0.
Use its supplied finite path and append the positive-axis tail. The joining
derivatives equal the actual vector field, so this is one forward integral curve.
For all nearby parameters, compactness of K.incoming puts the finite path inside
the augmented preceding-edge tube target. tubeCoordinates_integralCurve says
its inverse time coordinate increases at speed one. Every retained section point
has inverse time coordinate zero by timeCoordinate_section_avoidance, so the path
cannot hit that section after its start. The axis tail stays in the local ball,
and hence also never hits the section.

Compare this continued curve with the supplied stable-hit half-orbit, using
saddleHalfOrbitComparison and their common equilibrium and normalized ray. Use
the globally smooth polynomial field on the full plane for this comparison: enlarge
the BranchRoute domain to the full parameter-plane product, retaining its ray,
equilibrium, ball, corridor and time data, so no unsupported inclusion of K.incoming
in the original local field domain is needed. One endpoint lies on the other
half-orbit. If the time is positive, one of the two no-further-section-hit properties
is contradicted. Thus the endpoints coincide. Section injectivity implies
b(p)=stableCoordinate(p). Finally continuity of the supplied center at zero and
its nominal value zero keep that center in the input patch. Shrink to one open
parameter neighborhood contained in P.parameters; the asserted identity follows.
-/
theorem incomingPassageCenter {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) (P : IncomingRegularPassage G k)
    (_hhit : ContinuousAt (fun p ↦ HostSectionGaps.movingCenter G.D p (previous k)) 0) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ P.parameters ∧
      ∀ p ∈ W, P.map p (HostSectionGaps.movingCenter G.D p (previous k)) = 0 :=
  open Filter in
  open scoped Pointwise in by
  classical
  let F : Parameters s × ℝ → ℝ := fun z ↦ P.map z.1 z.2
  have hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (0, 0) := P.smooth.contDiffAt
    ((P.parameters_open.prod isOpen_Ioo).mem_nhds
      ⟨P.zero_mem, neg_neg_of_pos P.radius_pos, P.radius_pos⟩)
  have hc : fderiv ℝ F (0, 0) (0, 1) ≠ 0 := by
    have hd := ((hF.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (0 : Parameters s) (0 : ℝ))).hasDerivAt
    have he : fderiv ℝ F (0, 0) (0, 1) = deriv (P.map 0) 0 := hd.deriv.symm
    rw [he]
    exact P.deriv_ne_zero
  have hi : (fderiv ℝ F (0, 0) ∘L
      ContinuousLinearMap.inr ℝ (Parameters s) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hc), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change x * fderiv ℝ F (0, 0) (0, 1) = fderiv ℝ F (0, 0) (0, x)
    have hx : ((0 : Parameters s), x) = x • ((0 : Parameters s), (1 : ℝ)) := by simp
    rw [hx, map_smul]
    rfl
  let b := hF.implicitFunction (by simp) hi
  have hb0 : b 0 = 0 := hF.implicitFunction_apply_self (by simp) hi
  have hbcont : ContinuousAt b 0 := (hF.contDiffAt_implicitFunction (by simp) hi).continuousAt
  have hbroot : ∀ᶠ p in nhds (0 : Parameters s), P.map p (b p) = 0 := by
    simpa only [F, P.map_zero] using hF.eventually_apply_implicitFunction (by simp) hi
  have hbmem : ∀ᶠ p in nhds (0 : Parameters s), b p ∈ Ioo (-P.radius) P.radius :=
    hbcont.preimage_mem_nhds (by
      rw [hb0]
      exact Ioo_mem_nhds (neg_neg_of_pos P.radius_pos) P.radius_pos)
  obtain ⟨Wa, hWa, h0Wa, _, haxis⟩ := incomingAxisTail hT G k
  obtain ⟨Wt, hWt, h0Wt, _, htube⟩ := incomingSupportNoReturn G k
  obtain ⟨W, hWsub, hW, h0W⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (P.parameters_open.mem_nhds P.zero_mem)
      (Filter.inter_mem (hWa.mem_nhds h0Wa)
        (Filter.inter_mem (hWt.mem_nhds h0Wt) (hbroot.and hbmem))))
  refine ⟨W, hW, h0W, fun p hp ↦ (hWsub hp).1, ?_⟩
  intro p hp
  obtain ⟨hpP, hpA, hpT, hroot, hb⟩ := hWsub hp
  let D := G.D.localData (previous k)
  have hpD := P.parameters_sub hpP
  obtain ⟨L, α, hL, hα, hα0, hαL, hαK⟩ := P.trajectory p hpP (b p) hb
  obtain ⟨β, hβ, hβ0, hβlim, hβray, hβavoid⟩ := haxis p hpA
  have hshift : IsIntegralCurveOn (fun t ↦ β (t - L))
      (fun _ ↦ parameterField d T p) (Ici L) := by
    apply (hβ.comp_sub L).mono
    intro t ht
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change 0 ≤ -L + t
    linarith [show L ≤ t from ht]
  obtain ⟨γ, hγ, hγleft, hγright⟩ := forwardHalfOrbitGluing
    (fun _ ↦ parameterField d T p) 0 L hL.le α (fun t ↦ β (t - L)) hα hshift
    (by simpa only [sub_self, hβ0, hroot] using hαL)
  have hγ0 : γ 0 = D.crossSection.parametrization (b p) :=
    (hγleft ⟨le_rfl, hL.le⟩).trans hα0
  have hγevent : γ =ᶠ[atTop] (fun t ↦ β (t - L)) :=
    (eventually_ge_atTop L).mono (fun t ht ↦ hγright ht)
  have htime : Tendsto (fun t : ℝ ↦ t - L) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-L)
        (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)
  have hγlim : Tendsto γ atTop (nhds (D.incoming.equilibrium p)) :=
    (hβlim.comp htime).congr' hγevent.symm
  have hγray : Tendsto
      (fun t ↦ ‖γ t - D.incoming.equilibrium p‖⁻¹ • (γ t - D.incoming.equilibrium p))
      atTop (nhds (D.incoming.ray p)) := by
    apply (hβray.comp htime).congr'
    filter_upwards [hγevent] with t ht
    simp only [Function.comp_def, ht, D]
  have hbS : b p ∈ Ioo (-D.crossSection.radius) D.crossSection.radius :=
    ⟨lt_trans (neg_lt_neg P.radius_lt) hb.1, lt_trans hb.2 P.radius_lt⟩
  have hγavoid : ∀ t > 0, γ t ∉ D.crossSection.image := by
    intro t ht
    by_cases htL : t ≤ L
    · rw [hγleft ⟨ht.le, htL⟩]
      exact htube p hpT L hL.le α hα hαK ⟨b p, hbS, hα0.symm⟩ t ⟨ht, htL⟩
    · rw [hγright (le_of_not_ge htL)]
      exact hβavoid _ (sub_nonneg.mpr (le_of_not_ge htL))
  obtain ⟨hs, R, η, _, hη, hη0, hηlim, hηray, _, _, hηavoid⟩ := D.stable_hit p hpD
  -- Compare in the full plane; the supported leg need not lie in D.domain.
  let B : SeparatrixGap.BranchRoute G.D.parameters (parameterField d T)
      Set.univ D.crossSection := {
    D.incoming with
    ball_in_domain := fun _ _ _ _ ↦ Set.mem_univ _
    corridor_in_domain := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hcompare := SeparatrixGap.saddleHalfOrbitComparison isOpen_univ
    (parameterField_contDiff d T).contDiffOn B p hpD (-1) (Or.inr rfl)
    (by simpa only [neg_one_mul, neg_pos] using D.incoming_rate_neg p hpD) γ η
    (hγ.mono (by intro t ht; simpa using ht))
    (hη.mono (by intro t ht; simpa using ht))
    (by simp) (by simp)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hγlim.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hηlim.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hγray.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hηray.comp tendsto_neg_atBot_atTop)
  -- Comparison uses the whole retained section. It identifies the supplied center
  -- without needing its continuity; hhit is retained in the existing interface.
  have heq := SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison
    D.crossSection (-1) (by norm_num) γ η (b p) (D.stableCoordinate p) hbS hs hγ0 hη0
    (fun t ht ↦ hγavoid t (by simpa using ht))
    (fun t ht ↦ hηavoid t (by simpa using ht)) hcompare
  change P.map p (D.stableCoordinate p) = 0
  rw [← heq]
  exact hroot

end Hilbert16.HostCyclicPassage
