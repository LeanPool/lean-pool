/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.IncomingRegularPassage
public import LeanPool.Hilbert16.Proof.Geometry.IncomingFaceTransverse
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage

/-! # Finite supported incoming transport before centering

Source: §2.4, lines 269–280, regular part of the corrected forward passage.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct the regular incoming passage in the physical section coordinate.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
PROOF_ROUTE Section 2 items 4–5. This expands the finite regular transport omitted
by the source; stable-hit identification and orientation are separate obligations.

Proof: Apply hostSaddleConnections at q=tau=0 on the preceding edge. Equivalently
use its positive scalar edge speed and regularArcOrbit: the integral of reciprocal
speed between sectionPosition and incomingCut is finite and strictly positive.
Translate the resulting complete orbit to start at the section origin. Monotonicity
of its spatial edge coordinate puts its entire closed flight in the reference arc,
hence in the interior of K.incoming. Extend the time interval a little at both ends
inside this open regular set; compactness makes the extension uniform.

Use input section x ↦ D.crossSection.parametrization x and output section
y ↦ H(k,p,(u,y)). Restrict the parameters and the common input/output radius so
both sections lie in the support interior. The first section is smooth, injective
and transverse by LocalData and its left inverse. The second is smooth and injective
by the chart and its inverse. At (u,0) the coordinate vector field is (-u*A,0),
with u*A>0, whereas the section tangent is (0,1). The invertible chart derivative
preserves their linear independence. This verifies both transversality hypotheses.
The field is jointly smooth by its polynomial formula. Transfer Plane to real pairs
by finTwoArrowEquiv and apply localPassage on the open support-interior domain.

Extract the scalar coordinate of its parameter-preserving local diffeomorphism.
The nominal value is zero. Its spatial derivative is nonzero by differentiating
the inverse passage. The positive selected flight times and actual ODE paths stay
in the compact regular corridor supplied by localPassage, which lies in the support
interior. Restrict the input radius below the retained section radius. These
restrictions preserve smoothness, positivity of time and the base point. Transfer
the trajectories back to Plane by the continuous linear equivalence and its chain
rule. Every field of IncomingRegularPassage now holds, for signed inputs including
zero. No centering identity, inward orientation or saddle crossing was used. -/
theorem supportedIncomingUncentered {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) : Nonempty (IncomingRegularPassage G k) := by
  classical
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let e := previous k
  let S := (G.D.localData e).crossSection
  let X : Parameters s → (ℝ × ℝ) → ℝ × ℝ :=
    fun p z ↦ E (parameterField d T p (E.symm z))
  let Ω : Set (Parameters s × (ℝ × ℝ)) :=
    {z | E.symm z.2 ∈ interior (G.K.incoming k)}
  have hΩ : IsOpen Ω := isOpen_interior.preimage (E.symm.continuous.comp continuous_snd)
  have hX : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z : Parameters s × (ℝ × ℝ) ↦ X z.1 z.2) Ω :=
    (E.contDiff.comp ((parameterField_contDiff d T).comp
      (contDiff_fst.prodMk (E.symm.contDiff.comp contDiff_snd)))).contDiffOn
  -- A positive scalar clock gives the oriented finite reference flight.
  obtain ⟨v, Uc, Ua, hUc, hUa, hcU, haU, hc, ha, hv0, hv1, hvpos, hfield⟩ :=
    hostEdgeSpeed d T hT.le 0 (by simpa [ratioRadius] using
      (half_pos (d.ratio_pos (last s)))) e
  obtain ⟨_, _, _, θ, _, hθmono, hθrange, _, _, _, _, hode, _⟩ :=
    regularArcOrbit (d.labeling.geometry.edge e) v
      (InvariantSaddles.pairValue (polynomialField d T 0 0)) Uc Ua hUc hUa hcU haU
      hc ha (d.labeling.geometry.edge_injective e) (d.labeling.geometry.edge_regular e)
      hv0 hv1 hvpos hfield
  have hcut := G.D.incomingCut_mem e
  have hsection := G.D.sectionPosition_mem e
  obtain ⟨ta, hta⟩ := (hθrange ▸ hsection : G.D.sectionPosition e ∈ range θ)
  obtain ⟨tb, htb⟩ := (hθrange ▸ (show G.D.incomingCut e ∈ Ioo (0 : ℝ) 1 from
    ⟨hsection.1.trans hcut.1, hcut.2⟩) : G.D.incomingCut e ∈ range θ)
  have hab : ta < tb := (hθmono.lt_iff_lt).mp (by simpa [hta, htb] using hcut.1)
  let time := tb - ta
  let γ : ℝ → ℝ × ℝ := fun t ↦ d.labeling.geometry.edge e (θ (ta + t))
  have htime : 0 < time := sub_pos.mpr hab
  have hpair (z : ℝ × ℝ) : X 0 z =
      InvariantSaddles.pairValue (polynomialField d T 0 0) z := rfl
  have hγode (t : ℝ) (_ : t ∈ Icc 0 time) : HasDerivAt γ (X 0 (γ t)) t := by
    simpa only [γ, hpair, Function.comp_def, one_smul] using
      (hode (ta + t)).scomp t ((hasDerivAt_id t).const_add ta)
  have hγΩ (t : ℝ) (ht : t ∈ Icc 0 time) : (0, γ t) ∈ Ω := by
    apply G.incoming_interior k (θ (ta + t))
    exact ⟨by simpa [hta] using hθmono.monotone (show ta ≤ ta + t by linarith [ht.1]),
      by simpa [htb] using hθmono.monotone (show ta + t ≤ tb by
        dsimp [time] at ht; linarith [ht.2])⟩
  have hγreg (t : ℝ) (_ : t ∈ Icc 0 time) : X 0 (γ t) ≠ 0 := by
    have hr : θ (ta + t) ∈ Ioo (0 : ℝ) 1 := hθrange ▸ mem_range_self (ta + t)
    rw [hpair, hfield _ (Ioo_subset_Icc_self hr)]
    exact smul_ne_zero (hvpos _ hr).ne'
      (d.labeling.geometry.edge_regular e _ (Ioo_subset_Icc_self hr))
  let i : Parameters s → ℝ → ℝ × ℝ := fun _ x ↦ E (S.parametrization x)
  let o : Parameters s → ℝ → ℝ × ℝ := fun p y ↦ E (G.H k p (G.u k, y))
  have hi0 : i 0 0 = γ 0 := by
    simp [i, S, G.D.section_origin, γ, hta, HostSectionGaps.edgePoint, E]
  obtain ⟨hu, hv, _, hbox, hH, _, _, _, _, hface, _⟩ := G.charts k
  have ho0 : o 0 0 = γ time := by
    simp [o, hface, γ, time, htb, HostSectionGaps.edgePoint, E, e]
  have hiC : ContinuousAt (fun z : Parameters s × ℝ ↦ i z.1 z.2) (0, 0) := by
    have hs : ContinuousAt S.parametrization 0 := (S.parametrization_smooth.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩)).continuousAt
    have hj : ContinuousAt (Prod.snd : Parameters s × ℝ → ℝ) (0, 0) := continuousAt_snd
    exact E.continuousAt.comp (hs.comp_of_eq hj rfl)
  have hoC : ContinuousAt (fun z : Parameters s × ℝ ↦ o z.1 z.2) (0, 0) := by
    have hbase : ((0 : Parameters s), (G.u k, (0 : ℝ))) ∈
        G.D.parameters ×ˢ
          (Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)) :=
      ⟨G.zero_mem, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hs := (hH.contDiffAt
      ((G.parameters_open.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hbase)).continuousAt
    have hj : ContinuousAt (fun z : Parameters s × ℝ ↦ (z.1, (G.u k, z.2))) (0, 0) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    exact E.continuousAt.comp (hs.comp_of_eq hj rfl)
  have hgood : {z : Parameters s × ℝ |
      z.1 ∈ G.D.parameters ∧ (z.1, i z.1 z.2) ∈ Ω ∧ (z.1, o z.1 z.2) ∈ Ω} ∈
      nhds (0, 0) := by
    have h1 : {z : Parameters s × ℝ | z.1 ∈ G.D.parameters} ∈ nhds (0, 0) :=
      continuousAt_fst (G.parameters_open.mem_nhds G.zero_mem)
    have h2 := (continuousAt_fst.prodMk hiC) (hΩ.mem_nhds (by
      change (0, i 0 0) ∈ Ω
      rw [hi0]; exact hγΩ 0 ⟨le_rfl, htime.le⟩))
    have h3 := (continuousAt_fst.prodMk hoC) (hΩ.mem_nhds (by
      change (0, o 0 0) ∈ Ω
      rw [ho0]; exact hγΩ time ⟨htime.le, le_rfl⟩))
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  obtain ⟨U, J, hU, h0U, hJ, h0J, hUJ⟩ := mem_nhds_prod_iff'.mp hgood
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds h0J)
  let r₀ : ℝ := min δ (min S.radius (3 * G.v k)) / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hδ (lt_min S.radius_pos (by positivity)))
  have hrδ : r₀ < δ := (half_lt_self (lt_min hδ
    (lt_min S.radius_pos (by positivity)))).trans_le (min_le_left _ _)
  have hrS : r₀ < S.radius := (half_lt_self (lt_min hδ
    (lt_min S.radius_pos (by positivity)))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hrv : r₀ < 3 * G.v k := (half_lt_self (lt_min hδ
    (lt_min S.radius_pos (by positivity)))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall (x : ℝ) (hx : x ∈ Ioo (-r₀) r₀) : x ∈ Ioo (-S.radius) S.radius :=
    ⟨by linarith [hx.1], hx.2.trans hrS⟩
  have hfacebox (x : ℝ) (hx : x ∈ Ioo (-r₀) r₀) :
      (G.u k, x) ∈ Ioo (-3 * G.u k) (3 * G.u k) ×ˢ
        Ioo (-3 * G.v k) (3 * G.v k) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hx.1], hx.2.trans hrv⟩⟩
  have hpatch (p : Parameters s) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo (-r₀) r₀) :
      p ∈ G.D.parameters ∧ (p, i p x) ∈ Ω ∧ (p, o p x) ∈ Ω := by
    apply hUJ (a := (p, x))
    exact ⟨hp, hδJ (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using
        (show -δ < x ∧ x < δ from ⟨by linarith [hx.1], hx.2.trans hrδ⟩))⟩
  have hUD : U ⊆ G.D.parameters := fun p hp ↦
    (hpatch p hp 0 ⟨neg_neg_of_pos hr₀, hr₀⟩).1
  have hi : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z : Parameters s × ℝ ↦ i z.1 z.2)
      (U ×ˢ Ioo (-r₀) r₀) := E.contDiff.comp_contDiffOn
    (S.parametrization_smooth.comp contDiffOn_snd (fun z hz ↦ hsmall z.2 hz.2))
  have ho : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z : Parameters s × ℝ ↦ o z.1 z.2)
      (U ×ˢ Ioo (-r₀) r₀) := E.contDiff.comp_contDiffOn
    (hH.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
      (fun z hz ↦ ⟨hUD hz.1, hfacebox z.2 hz.2⟩))
  have hi_inj (p : Parameters s) (_ : p ∈ U) : InjOn (i p) (Ioo (-r₀) r₀) := by
    intro x hx y hy heq
    have he := congrArg S.coordinate (E.injective heq)
    simpa only [S.left_inverse x (hsmall x hx), S.left_inverse y (hsmall y hy)] using he
  have ho_inj (p : Parameters s) (hp : p ∈ U) : InjOn (o p) (Ioo (-r₀) r₀) := by
    intro x hx y hy heq
    exact congrArg Prod.snd ((G.H k p).injOn
      ((hbox p (hUD hp)).1 (hfacebox x hx))
      ((hbox p (hUD hp)).1 (hfacebox y hy)) (E.injective heq))
  have hi_trans : (deriv (i 0) 0).1 * (X 0 (γ 0)).2 -
      (deriv (i 0) 0).2 * (X 0 (γ 0)).1 ≠ 0 := by
    have hd : deriv (i 0) 0 = E (deriv S.parametrization 0) :=
      (E.hasFDerivAt.comp_hasDerivAt 0 ((S.parametrization_smooth.contDiffAt
        (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩)).differentiableAt
          (by simp)).hasDerivAt).deriv
    rw [hd, ← hi0]
    simpa only [i, X, E.symm_apply_apply] using
      (show (E (deriv S.parametrization 0)).1 *
          (E (parameterField d T 0 (S.parametrization 0))).2 -
          (E (deriv S.parametrization 0)).2 *
          (E (parameterField d T 0 (S.parametrization 0))).1 ≠ 0 from
        (G.D.localData e).transverse 0 G.zero_mem 0
          ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩)
  have ho_trans : (deriv (o 0) 0).1 * (X 0 (γ time)).2 -
      (deriv (o 0) 0).2 * (X 0 (γ time)).1 ≠ 0 := by
    rw [← ho0]
    simpa only [o, X, E.symm_apply_apply] using incomingFaceTransverse G k
  obtain ⟨V, r, R, w, ε, C, P, τ, path, sign,
      hV, h0V, hVU, hr, hrr₀, _, _, hw, hwt, hε, _, _, hregC,
      hsource, _, _, _, hP, _, hP0, _, _, hτmem,
      _, hpath0, hpathend, hpathderiv, hpathC, _, _, hderiv, _⟩ :=
    localPassage U 0 Ω X hU h0U hΩ hX time γ htime hγode hγΩ hγreg
      r₀ hr₀ i o hi ho hi_inj ho_inj
      (fun p hp x hx ↦ (hpatch p hp x hx).2.1)
      (fun p hp y hy ↦ (hpatch p hp y hy).2.2) hi0 ho0 hi_trans ho_trans
  have hmem (p : Parameters s) (hp : p ∈ V) (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      (p, x) ∈ P.source := by rw [hsource]; exact ⟨hp, hx⟩
  refine ⟨{
    parameters := V
    radius := r
    map := fun p x ↦ (P (p, x)).2
    parameters_open := hV
    zero_mem := h0V
    parameters_sub := hVU.trans hUD
    radius_pos := hr
    radius_lt := hrr₀.trans hrS
    smooth := by simpa only [hsource] using hP.snd
    map_zero := congrArg Prod.snd hP0
    deriv_ne_zero := hderiv (0, 0) (hmem 0 h0V 0 ⟨neg_neg_of_pos hr, hr⟩)
    trajectory := ?_ }⟩
  intro p hp x hx
  have hz := hmem p hp x hx
  have hτ := hτmem (p, x) hz
  have ht (t : ℝ) (ht : t ∈ Icc 0 (τ p x)) : t ∈ Ioo (-ε) (time + w + ε) :=
    ⟨by linarith [ht.1], by linarith [ht.2, hτ.2]⟩
  refine ⟨τ p x, (fun t ↦ E.symm (path p x t)), by linarith [hτ.1], ?_, ?_, ?_, ?_⟩
  · intro t ht'
    have hd := E.symm.hasFDerivAt.comp_hasDerivAt t
      (hpathderiv (p, x) hz t (ht t ht'))
    simpa [X, Function.comp_def] using hd.hasDerivWithinAt
  · simp only [hpath0 (p, x) hz, i, E.symm_apply_apply]
    rfl
  · simp only [hpathend (p, x) hz, o, E.symm_apply_apply]
  · intro t ht'
    exact interior_subset (hregC p hp _ (hpathC (p, x) hz t (ht t ht'))).1

end Hilbert16.HostCyclicPassage
