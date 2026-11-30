/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGerms
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerAxisTails
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGermNoReturn
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint
public import LeanPool.Hilbert16.Proof.Geometry.SignedSectionRestriction
public import LeanPool.Hilbert16.Proof.Analysis.ForwardHalfOrbitGluing

/-! # Physical endpoint identification for supplied corner regular germs
Source: manuscript §§2.3–2.4, lines 232–274.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Continue the local incoming root and outgoing axis leg to the supplied physical
branch hits, on one parameter neighborhood.

Source: manuscript §§2.3–2.4, lines 232–274; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SourceCornerRegularGermEndpoints.
Proof to be formalized: Differentiate the chart conjugacy at the saddle. The two
axis tangents are nonzero stable/unstable eigenvectors. The simple eigenlines of
sourceEdgeSaddleData identify their normalized directions with the supplied rays
up to sign. The incident-edge assumptions select the positive signs at parameter
zero; continuity preserves them nearby. The scalar axis equations preserve the
positive sign, have the stated exponential bounds and approach zero. The first-order
chart expansion therefore gives physical half-orbits with exactly the supplied
normalized limiting rays. The closed positive segments up to u and v lie inside
the respective supplied saddle balls at zero, by hin, hout and local-arc containment.
Compactness preserves this near zero, so these tails avoid the entire section.

At zero, ODE uniqueness identifies the finite witnesses stored in P with the supplied
injective nominal paths. Their arrival times agree: both reach the same endpoint,
and the global nominal path is injective. Smooth ODE dependence gives continuous
finite paths for nearby parameters and scalar inputs; uniqueness identifies the
existential witnesses in P with these paths. Choose a small closed subpatch of each
physical section around coordinate zero. Transversality excludes a second crossing
on the short part of the nominal path adjacent to the section. On the remaining
compact time interval, injectivity separates the nominal path from its section
endpoint; shrink the section subpatch so it is disjoint from that compact interval.
The local transversality and compact separation persist for all nearby paths.
Continuity of b and the supplied stable/unstable coordinates keeps all compared
endpoints strictly inside the same subpatch. Openness also retains (p,b(p)) in A,
(p,0) in B and p in W, and the assumed root equation remains valid.

Append the stable axis tail to the finite incoming path at b(p), using the root
identity and forwardHalfOrbitGluing. Apply saddleHalfOrbitComparison to this orbit
and the supplied stable-hit orbit on the full field domain. They approach the same
saddle along the same normalized ray. Both avoid the section subpatch at every
strictly positive time, so their ordered half-orbit comparison forces equality of
their endpoints. For the outgoing leg reverse time, append its unstable tail and
apply the same reasoning to the supplied unstable-hit orbit. Restrict SignedSection
to the chosen subpatch before using signedEndpoint_eq_of_halfOrbitComparison;
avoidance of the whole original open section is not claimed for the finite legs.
Take an open parameter neighborhood inside the finite intersection of all these
conditions. The result identifies physical points; the parent uses the original
section left inverse to recover the centered scalar identities. -/
theorem sourceCornerRegularGermEndpoints {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (_hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hglobal : ∀ j, (D₀.localData j).domain = univ)
    (_hstrip : ∀ p ∈ D₀.parameters, |p.2| < ratioRadius d)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (k : Edge s)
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
      (∀ t, parameterField d T 0 (γ t) ≠ 0))
    (P : SourceCornerRegularGerms D₀ k C u v)
    (b : Parameters s → ℝ) (hb0 : b 0 = 0) (hb : ContinuousAt b 0)
    (hroot : ∀ᶠ p in 𝓝 (0 : Parameters s),
      p ∈ P.W ∧ (p, b p) ∈ P.A ∧ P.incoming p (b p) = 0) :
    ∀ᶠ p in 𝓝 (0 : Parameters s),
      p ∈ P.W ∧ (p, b p) ∈ P.A ∧ (p, 0) ∈ P.B ∧
      centeredParametrization D₀ p (previous k) (b p) =
        (D₀.localData (previous k)).stableIntersection p ∧
      centeredParametrization D₀ p k (P.outgoing p 0) =
        (D₀.localData k).unstableIntersection p := by
  obtain ⟨ri, ro, hri, hriR, hro, hroR, hlegs⟩ :=
    sourceCornerRegularGermNoReturn d T D₀ hsmooth k C u v hinpath houtpath P b hb0 hb
  have htails := sourceCornerAxisTails d T D₀ k C hin hout u v hu hv
  -- Continuity keeps both compared endpoints strictly inside the fixed patches.
  have hstable (j : Edge s) : ContinuousAt (D₀.localData j).stableCoordinate 0 :=
    (hsmooth j).2.continuousOn.continuousAt
      ((D₀.localData j).parameters_open.mem_nhds (D₀.localData j).zero_mem)
  have hunstable (j : Edge s) : ContinuousAt (D₀.localData j).unstableCoordinate 0 :=
    (hsmooth j).1.continuousOn.continuousAt
      ((D₀.localData j).parameters_open.mem_nhds (D₀.localData j).zero_mem)
  have houtcont : ContinuousAt (fun p ↦ P.outgoing p 0) 0 :=
    (P.outgoing_smooth.continuousOn.continuousAt (P.open_B.mem_nhds P.zero_B)).comp
      (f := fun p : Parameters s ↦ (p, (0 : ℝ)))
      (continuousAt_id.prodMk continuousAt_const)
  have hsi : ∀ᶠ p in 𝓝 (0 : Parameters s),
      (D₀.localData (previous k)).stableCoordinate p ∈ Ioo (-ri) ri :=
    (hstable (previous k)).eventually (by
      rw [(D₀.localData (previous k)).stable_zero]
      exact Ioo_mem_nhds (neg_lt_zero.mpr hri) hri)
  have hbi : ∀ᶠ p in 𝓝 (0 : Parameters s),
      movingCenter D₀ p (previous k) + b p ∈ Ioo (-ri) ri :=
    ((hstable (previous k)).add hb).eventually (by
      rw [Pi.add_apply, (D₀.localData (previous k)).stable_zero, hb0, zero_add]
      exact Ioo_mem_nhds (neg_lt_zero.mpr hri) hri)
  have huo : ∀ᶠ p in 𝓝 (0 : Parameters s),
      (D₀.localData k).unstableCoordinate p ∈ Ioo (-ro) ro :=
    (hunstable k).eventually (by
      rw [(D₀.localData k).unstable_zero]
      exact Ioo_mem_nhds (neg_lt_zero.mpr hro) hro)
  have hpo : ∀ᶠ p in 𝓝 (0 : Parameters s),
      movingCenter D₀ p k + P.outgoing p 0 ∈ Ioo (-ro) ro :=
    ((hstable k).add houtcont).eventually (by
      rw [Pi.add_apply, (D₀.localData k).stable_zero, P.outgoing_zero, zero_add]
      exact Ioo_mem_nhds (neg_lt_zero.mpr hro) hro)
  filter_upwards [hroot, hlegs, htails, hsi, hbi, huo, hpo] with p hp hleg htail
    hsi hbi huo hpo
  obtain ⟨hpW, hbA, hzeroB, hinleg, houtleg⟩ := hleg
  have hpD := C.valid.2.2.1 (P.sub_W hpW)
  refine ⟨hpW, hbA, hzeroB, ?_, ?_⟩
  · let D := D₀.localData (previous k)
    let L := P.a p (b p)
    let K := D.crossSection.parametrization '' Icc (-ri) ri
    have hKS : K ⊆ D.crossSection.image := by
      rintro z ⟨x, hx, rfl⟩
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only [D] <;> linarith [hx.1, hx.2]
    have hL : 0 < L := (P.incoming_path p hpW (b p) hbA).2.1
    obtain ⟨α, hα, hα0, hαL, hαavoid⟩ := hinleg
    obtain ⟨β, hβ, hβ0, hβlim, hβray, hβavoid⟩ := htail.2.1
    have hshift : IsIntegralCurveOn (fun t ↦ β (t - L))
        (fun _ ↦ parameterField d T p) (Ici L) := by
      apply (hβ.comp_sub L).mono
      intro t ht
      rw [mem_vadd_set_iff_neg_vadd_mem]
      change 0 ≤ -L + t
      linarith [show L ≤ t from ht]
    obtain ⟨γ, hγ, hγleft, hγright⟩ := forwardHalfOrbitGluing
      (fun _ ↦ parameterField d T p) 0 L hL.le α (fun t ↦ β (t - L)) hα hshift
      (by simpa only [sub_self, hβ0, hp.2.2] using hαL)
    have hγ0 : γ 0 = centeredParametrization D₀ p (previous k) (b p) :=
      (hγleft ⟨le_rfl, hL.le⟩).trans hα0
    have hγevent : γ =ᶠ[atTop] (fun t ↦ β (t - L)) :=
      (eventually_ge_atTop L).mono (fun t ht ↦ hγright ht)
    have htime : Tendsto (fun t : ℝ ↦ t - L) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-L)
          (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)
    have hγlim : Tendsto γ atTop (𝓝 (D.incoming.equilibrium p)) :=
      (hβlim.comp htime).congr' hγevent.symm
    have hγray : Tendsto
        (fun t ↦ ‖γ t - D.incoming.equilibrium p‖⁻¹ • (γ t - D.incoming.equilibrium p))
        atTop (𝓝 (D.incoming.ray p)) := by
      apply (hβray.comp htime).congr'
      filter_upwards [hγevent] with t ht
      simp only [Function.comp_def, ht, D]
    have hγavoid : ∀ t > 0, γ t ∉ K := by
      intro t ht
      by_cases htL : t ≤ L
      · rw [hγleft ⟨ht.le, htL⟩]
        exact hαavoid t ⟨ht, htL⟩
      · rw [hγright (le_of_not_ge htL)]
        exact fun hz ↦ hβavoid _ (sub_nonneg.mpr (le_of_not_ge htL)) (hKS hz)
    obtain ⟨_, R, η, _, hη, hη0, hηlim, hηray, _, _, hηavoid⟩ := D.stable_hit p hpD
    have hcompare := SeparatrixGap.saddleHalfOrbitComparison D.domain_open D.field_smooth
      D.incoming p hpD (-1) (Or.inr rfl)
      (by simpa only [neg_one_mul, neg_pos] using D.incoming_rate_neg p hpD) γ η
      (hγ.mono (by intro t ht; simpa using ht))
      (hη.mono (by intro t ht; simpa using ht))
      (by intro t ht; rw [show D.domain = univ from hglobal (previous k)]; trivial)
      (by intro t ht; rw [show D.domain = univ from hglobal (previous k)]; trivial)
      (by simpa only [neg_one_mul, Function.comp_def] using
        hγlim.comp tendsto_neg_atBot_atTop)
      (by simpa only [neg_one_mul, Function.comp_def] using
        hηlim.comp tendsto_neg_atBot_atTop)
      (by simpa only [neg_one_mul, Function.comp_def] using
        hγray.comp tendsto_neg_atBot_atTop)
      (by simpa only [neg_one_mul, Function.comp_def] using
        hηray.comp tendsto_neg_atBot_atTop)
    let S := D.crossSection.shorten ri hri hriR.le
    have hSK : S.image ⊆ K := image_mono Ioo_subset_Icc_self
    have heq := SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison
      S (-1) (by norm_num) γ η _ _ hbi hsi hγ0 hη0
      (fun t ht hz ↦ hγavoid t (by simpa using ht) (hSK hz))
      (fun t ht hz ↦ hηavoid t (by simpa using ht) (hKS (hSK hz))) hcompare
    exact congrArg D.crossSection.parametrization heq
  · let D := D₀.localData k
    let L := P.c p 0
    let K := D.crossSection.parametrization '' Icc (-ro) ro
    have hKS : K ⊆ D.crossSection.image := by
      rintro z ⟨x, hx, rfl⟩
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩ <;> dsimp only [D] <;> linarith [hx.1, hx.2]
    have hL : 0 < L := (P.outgoing_path p hpW 0 hzeroB).2.1
    obtain ⟨α, hα, hα0, hαL, hαavoid⟩ := houtleg
    obtain ⟨β, hβ, hβ0, hβlim, hβray, hβavoid⟩ := htail.2.2
    obtain ⟨δ, hδ, hδleft, hδright⟩ := halfOrbitGluing
      (fun _ ↦ parameterField d T p) 0 L hL.le β α hβ hα (hβ0.trans hα0.symm)
    let γ := fun t ↦ δ (t + L)
    have hγ : IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Iic 0) := by
      apply (hδ.comp_add L).mono
      intro t ht
      rw [mem_vadd_set_iff_neg_vadd_mem]
      change -(-L) + t ≤ L
      linarith [show t ≤ 0 from ht]
    have hγ0 : γ 0 = centeredParametrization D₀ p k (P.outgoing p 0) := by
      change δ (0 + L) = _
      rw [zero_add, hδright ⟨hL.le, le_rfl⟩]
      exact hαL
    have hγevent : γ =ᶠ[atBot] (fun t ↦ β (t + L)) := by
      filter_upwards [eventually_le_atBot (-L)] with t ht
      exact hδleft (show t + L ≤ 0 by linarith)
    have htime : Tendsto (fun t : ℝ ↦ t + L) atBot atBot :=
      tendsto_atBot_add_const_right atBot L tendsto_id
    have hγlim : Tendsto γ atBot (𝓝 (D.outgoing.equilibrium p)) :=
      (hβlim.comp htime).congr' hγevent.symm
    have hγray : Tendsto
        (fun t ↦ ‖γ t - D.outgoing.equilibrium p‖⁻¹ • (γ t - D.outgoing.equilibrium p))
        atBot (𝓝 (D.outgoing.ray p)) := by
      apply (hβray.comp htime).congr'
      filter_upwards [hγevent] with t ht
      simp only [Function.comp_def, ht, D]
    have hγavoid : ∀ t < 0, γ t ∉ K := by
      intro t ht
      change δ (t + L) ∉ K
      by_cases htL : t + L ≤ 0
      · rw [hδleft htL]
        exact fun hz ↦ hβavoid _ htL (hKS hz)
      · have hleft : 0 ≤ t + L := (lt_of_not_ge htL).le
        have hright : t + L < L := by linarith
        rw [hδright ⟨hleft, hright.le⟩]
        exact hαavoid _ ⟨hleft, hright⟩
    obtain ⟨_, R, η, _, hη, hη0, hηlim, hηray, _, _, hηavoid⟩ := D.unstable_hit p hpD
    have hcompare := SeparatrixGap.saddleHalfOrbitComparison D.domain_open D.field_smooth
      D.outgoing p hpD 1 (Or.inl rfl)
      (by simpa only [one_mul] using D.outgoing_rate_pos p hpD) γ η
      (by simpa only [one_mul, Set.Iic] using hγ)
      (by simpa only [one_mul, Set.Iic] using hη)
      (by intro t ht; rw [show D.domain = univ from hglobal k]; trivial)
      (by intro t ht; rw [show D.domain = univ from hglobal k]; trivial)
      (by simpa only [one_mul] using hγlim)
      (by simpa only [one_mul] using hηlim)
      (by simpa only [one_mul] using hγray)
      (by simpa only [one_mul] using hηray)
    let S := D.crossSection.shorten ro hro hroR.le
    have hSK : S.image ⊆ K := image_mono Ioo_subset_Icc_self
    have heq := SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison
      S 1 (by norm_num) γ η _ _ hpo huo hγ0 hη0
      (fun t ht hz ↦ hγavoid t (by simpa using ht) (hSK hz))
      (fun t ht hz ↦ hηavoid t (by simpa using ht) (hKS (hSK hz))) hcompare
    exact congrArg D.crossSection.parametrization heq

end Hilbert16
