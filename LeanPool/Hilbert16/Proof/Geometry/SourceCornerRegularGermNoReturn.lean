/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGerms
public import LeanPool.Hilbert16.Proof.Geometry.RegularSectionFiniteNoReturn
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Closed section patches avoided by the finite regular legs
Source: manuscript §§2.3–2.4, lines 232–274.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- The finite legs of any supplied regular germs avoid fixed small closed patches
of their physical endpoint sections, uniformly for the indicated nearby inputs.

Source: manuscript §§2.3–2.4, lines 232–274; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SourceCornerRegularGermNoReturn.
Proof to be formalized: At zero parameters and scalar input, ODE uniqueness identifies
the incoming witness in P with the supplied global injective incoming reference path
on its finite flight interval. Both curves start at the same point and reach the same
face point; injectivity of the reference path forces a(0,0)=L. The same argument gives
c(0,0)=L for the outgoing path. All source fields are globally smooth, so the comparison
needs no assumption that an arbitrary witness stays in LocalData.domain.

For the incoming reference path, transversality of the physical section at its initial
point gives a flow chart. In a short positive time interval, the flow coordinate
increases at speed one, while every nearby section point has time coordinate zero.
Thus there is no second intersection on that interval. On the rest of the compact
flight interval, injectivity separates the reference path from its starting point.
Continuity of the section parametrization permits a positive closed scalar patch
[-ri,ri], strictly within the original section interval, disjoint from this compact
remainder. Choose a small time extension of the reference solution as well.

Smooth ODE dependence provides jointly continuous finite solutions for nearby
parameters and initial points; continuity of the given a keeps their flight times
in this extension. The local flow-chart argument and compact separation persist on
one parameter/input neighborhood. ODE uniqueness identifies these constructed paths
with the existential witnesses supplied by P, retaining their exact terminal points.
For the outgoing path use the reversed reference orbit and the field -X, with the
physical section as its initial section. Apply the same argument and reverse back;
the resulting avoidance is precisely for 0<=t<c(p,0). Continuity of the outgoing
endpoint map and of c retains the reversed initial data and times in that neighborhood.

The needed physical-section initial points are continuous because the supplied stable
coordinate is smooth and the section is smooth on its interval. P.outgoing is smooth
on B, so its zero-input endpoint is continuous too. Continuity of b with b(0)=0 keeps
the incoming input inside the chosen neighborhood. Openness of W,A,B retains all
three membership conditions. Intersect the finitely many neighborhoods. This proves
only avoidance of the closed patches, never avoidance of the entire original section;
no asymptotic branch, chart-axis orientation, or root equation is needed. -/
theorem sourceCornerRegularGermNoReturn {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (D₀ : HostSectionGaps.Data d T)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (k : Edge s) (C : HostNominalSaddleChartData D₀ k) (u v : ℝ)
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
    (b : Parameters s → ℝ) (hb0 : b 0 = 0) (hb : ContinuousAt b 0) :
    ∃ ri ro : ℝ, 0 < ri ∧ ri < (D₀.localData (previous k)).crossSection.radius ∧
      0 < ro ∧ ro < (D₀.localData k).crossSection.radius ∧
      ∀ᶠ p in 𝓝 (0 : Parameters s),
        p ∈ P.W ∧ (p, b p) ∈ P.A ∧ (p, 0) ∈ P.B ∧
        (∃ α : ℝ → Hilbert16Target.Plane,
          IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 (P.a p (b p))) ∧
          α 0 = centeredParametrization D₀ p (previous k) (b p) ∧
          α (P.a p (b p)) = C.H p (u, P.incoming p (b p)) ∧
          ∀ t ∈ Ioc 0 (P.a p (b p)), α t ∉
            (D₀.localData (previous k)).crossSection.parametrization '' Icc (-ri) ri) ∧
        (∃ γ : ℝ → Hilbert16Target.Plane,
          IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Icc 0 (P.c p 0)) ∧
          γ 0 = C.H p (0, v) ∧
          γ (P.c p 0) = centeredParametrization D₀ p k (P.outgoing p 0) ∧
          ∀ t ∈ Ico 0 (P.c p 0), γ t ∉
            (D₀.localData k).crossSection.parametrization '' Icc (-ro) ro) := by
  -- A long embedded tube covers any fixed flight-time bound. The supplied global
  -- reference paths let us choose that bound directly, without identifying nominal times.
  obtain ⟨Li, α₀, hLi, hαstart, _, hαinj, hαode, hαreg⟩ := hinpath
  obtain ⟨Lo, γ₀, hLo, _, hγend, hγinj, hγode, hγreg⟩ := houtpath
  have hcenter (e : Edge s) : movingCenter D₀ 0 e = 0 :=
    (D₀.localData e).stable_zero
  have hbase (e : Edge s) : centeredParametrization D₀ 0 e 0 =
      (D₀.localData e).crossSection.parametrization 0 := by
    simp only [centeredParametrization, hcenter, zero_add]
  have hz (e : Edge s) : (0 : ℝ) ∈ Ioo (-(D₀.localData e).crossSection.radius)
      (D₀.localData e).crossSection.radius :=
    ⟨neg_lt_zero.mpr (D₀.localData e).crossSection.radius_pos,
      (D₀.localData e).crossSection.radius_pos⟩
  have htrans (e : Edge s) := (D₀.localData e).transverse 0
    (D₀.localData e).zero_mem 0 (hz e)
  have hai : 0 < P.a 0 0 := (P.incoming_path 0 P.zero_W 0 P.zero_A).2.1
  have hco : 0 < P.c 0 0 := (P.outgoing_path 0 P.zero_W 0 P.zero_B).2.1
  obtain ⟨ri, hri, hriR, hi⟩ := regularSectionFiniteNoReturn
    (parameterField d T) (parameterField_contDiff d T)
    (D₀.localData (previous k)).crossSection α₀ (hαstart.trans (hbase _))
    hαode hαreg hαinj (htrans _) (P.a 0 0 + 1) (by linarith)
  let η : ℝ → Hilbert16Target.Plane := fun t ↦ γ₀ (Lo - t)
  have hηode (t : ℝ) : HasDerivAt η (-parameterField d T 0 (η t)) t :=
    (hγode (Lo - t)).comp_const_sub Lo t
  have hηreg (t : ℝ) : -parameterField d T 0 (η t) ≠ 0 :=
    neg_ne_zero.mpr (hγreg (Lo - t))
  have hηinj : Function.Injective η := by
    intro t t' h
    have heq := hγinj h
    linarith
  have hηstart : η 0 = (D₀.localData k).crossSection.parametrization 0 := by
    simpa only [η, sub_zero] using hγend.trans (hbase k)
  have hnegtrans : (deriv (D₀.localData k).crossSection.parametrization 0) 0 *
        (-parameterField d T 0 ((D₀.localData k).crossSection.parametrization 0)) 1 -
      (deriv (D₀.localData k).crossSection.parametrization 0) 1 *
        (-parameterField d T 0 ((D₀.localData k).crossSection.parametrization 0)) 0 ≠ 0 := by
    simp only [Pi.neg_apply, mul_neg, sub_neg_eq_add]
    intro heq
    apply htrans k
    linarith
  obtain ⟨ro, hro, hroR, ho⟩ := regularSectionFiniteNoReturn
    (fun p z ↦ -parameterField d T p z) (parameterField_contDiff d T).neg
    (D₀.localData k).crossSection η hηstart hηode hηreg hηinj hnegtrans
    (P.c 0 0 + 1) (by linarith)
  have hpairi : ContinuousAt (fun p ↦ (p, b p)) (0 : Parameters s) :=
    continuousAt_id.prodMk hb
  have hpairi' : Tendsto (fun p ↦ (p, b p)) (𝓝 (0 : Parameters s)) (𝓝 (0, 0)) := by
    simpa only [ContinuousAt, hb0] using hpairi
  have hpairo : ContinuousAt (fun p : Parameters s ↦ (p, (0 : ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have ha : ContinuousAt (fun p ↦ P.a p (b p)) 0 := by
    have h := (P.a_smooth.continuousOn.continuousAt (P.open_A.mem_nhds P.zero_A))
    simpa only [ContinuousAt, hb0, Function.comp_def] using h.tendsto.comp hpairi'
  have hc : ContinuousAt (fun p ↦ P.c p 0) 0 :=
    (P.c_smooth.continuousOn.continuousAt (P.open_B.mem_nhds P.zero_B)).comp
      (f := fun p : Parameters s ↦ (p, (0 : ℝ))) hpairo
  have hout : ContinuousAt (fun p ↦ P.outgoing p 0) 0 :=
    (P.outgoing_smooth.continuousOn.continuousAt (P.open_B.mem_nhds P.zero_B)).comp
      (f := fun p : Parameters s ↦ (p, (0 : ℝ))) hpairo
  have hm (e : Edge s) : ContinuousAt (fun p ↦ movingCenter D₀ p e) 0 :=
    (hsmooth e).2.continuousOn.continuousAt
      ((D₀.localData e).parameters_open.mem_nhds (D₀.localData e).zero_mem)
  have hin : ∀ᶠ p in 𝓝 (0 : Parameters s), movingCenter D₀ p (previous k) + b p ∈
      Ioo (-ri) ri := (hm (previous k) |>.add hb).eventually
        (isOpen_Ioo.mem_nhds (by simpa only [Pi.add_apply, hcenter, hb0, zero_add] using
          (show (0 : ℝ) ∈ Ioo (-ri) ri from ⟨by linarith, hri⟩)))
  have houtput : ∀ᶠ p in 𝓝 (0 : Parameters s), movingCenter D₀ p k + P.outgoing p 0 ∈
      Ioo (-ro) ro := (hm k |>.add hout).eventually
        (isOpen_Ioo.mem_nhds (by simpa only [Pi.add_apply, hcenter, P.outgoing_zero, zero_add] using
          (show (0 : ℝ) ∈ Ioo (-ro) ro from ⟨by linarith, hro⟩)))
  have habound : ∀ᶠ p in 𝓝 (0 : Parameters s), P.a p (b p) < P.a 0 0 + 1 :=
    ha.eventually (isOpen_Iio.mem_nhds (by
      change P.a 0 (b 0) < P.a 0 0 + 1
      rw [hb0]
      linarith))
  have hcbound : ∀ᶠ p in 𝓝 (0 : Parameters s), P.c p 0 < P.c 0 0 + 1 :=
    hc.eventually (isOpen_Iio.mem_nhds (by
      change P.c 0 0 < P.c 0 0 + 1
      linarith))
  refine ⟨ri, ro, hri, hriR, hro, hroR, ?_⟩
  filter_upwards [hi, ho, hin, houtput, habound, hcbound,
    P.open_W.mem_nhds P.zero_W, hpairi'.eventually (P.open_A.mem_nhds P.zero_A),
    hpairo.eventually (P.open_B.mem_nhds P.zero_B)] with p hi ho hin hout ha hc hp hpa hpb
  obtain ⟨_, hapos, α, hα, hα0, hαend⟩ := P.incoming_path p hp (b p) hpa
  obtain ⟨_, hcpos, γ, hγ, hγ0, hγend⟩ := P.outgoing_path p hp 0 hpb
  refine ⟨hp, hpa, hpb, ⟨α, hα, hα0, hαend, ?_⟩, ⟨γ, hγ, hγ0, hγend, ?_⟩⟩
  · exact hi _ hin _ ⟨hapos, ha.le⟩ α hα hα0
  · let β : ℝ → Hilbert16Target.Plane := fun t ↦ γ (P.c p 0 - t)
    have hβ : IsIntegralCurveOn β (fun _ z ↦ -parameterField d T p z) (Icc 0 (P.c p 0)) := by
      intro t ht
      have hm : MapsTo (fun t ↦ P.c p 0 - t) (Icc 0 (P.c p 0)) (Icc 0 (P.c p 0)) := by
        intro t ht
        constructor <;> linarith [ht.1, ht.2]
      simpa only [β, Function.comp_def, neg_one_smul] using
        (hγ _ (hm ht)).scomp t (((hasDerivAt_id t).const_sub (P.c p 0)).hasDerivWithinAt) hm
    have hβ0 : β 0 = (D₀.localData k).crossSection.parametrization
        (movingCenter D₀ p k + P.outgoing p 0) := by
      simpa only [β, sub_zero, centeredParametrization] using hγend
    intro t ht
    have havoid := ho _ hout _ ⟨hcpos, hc.le⟩ β hβ hβ0 (P.c p 0 - t)
      (show P.c p 0 - t ∈ Ioc 0 (P.c p 0) by constructor <;> linarith [ht.1, ht.2])
    simpa only [β, sub_sub_cancel] using havoid

end Hilbert16
