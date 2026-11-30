/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Analysis.RegularArcNormalizedOrbit
public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitGluing
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionBoundaryIsolation
public import LeanPool.Hilbert16.Proof.Geometry.WholeSectionSaddleHit
public import Mathlib.Analysis.ODE.Transform

/-!
# Smooth hits of the entire original source section

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 166–250, and the regular transitions in lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_SourceWholeSectionBranchHits`.

This constructs comparison half-orbits for the actual source field with the ratio parameter
fixed at zero. The hit coordinates are smooth on one open neighborhood of zero, and the
half-orbits avoid the entire original section before their respective hits. The statement
uses the existing section, field, endpoint and ray definitions without introducing new data.

The proof is a stage 2 obligation. Its construction uses the still unstated dependencies
`G08_SourceSectionBoundaryIsolation`, `G08_PrescribedBallSaddleSeeds` and
`G08_OpenSectionFinitePassage`; their mathematical roles are detailed below.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set Filter HostSourceFamily
open Hilbert16Target (Plane)
open scoped Topology ContDiff

/-- Construct smooth hit coordinates and physical half-orbits on the original source section.

Source: §§2.1–2.3, lines 166–250, and lines 269–274 of the source TeX;
DAG `G08_SourceWholeSectionBranchHits`. This expands the source's branch-continuation
argument for arbitrary supplied `HostSectionGaps.Data`, including `T = 0`.

Proof relative to the named DAG dependencies:
1. Set U = {q | (q,0) belongs to H.parameters}, V(q,z) = parameterField d T (q,0) z,
   and c = edgePoint d e. The local datum makes U open and contains zero. Joint
   smoothness of V follows from `parameterField_contDiff` by composition. Write
   a = c(0) and b = c(1), identified by the source geometry with the stated vertices.
   The outgoing ray is a positive multiple of c'(0) and has unit norm, so it equals
   norm(c'(0)) inverse times c'(0) throughout U. Similarly the incoming ray is the
   normalized negative tangent at 1. These tangents are nonzero. Reindex H's
   equilibrium, continuous rate and eigenvector identities along q ↦ (q,0).
   At a the selected eigenvalue of V is positive and the opposite one is negative.
   At b use -V: the incoming negative rate becomes positive and the opposite one
   becomes negative. The opposite signs follow from H's strict product inequality.
2. Positivity of the prescribed ratios gives ratioRadius d > 0. Apply `hostEdgeSpeed`
   with tau = 0 and the given hT. Transport its exact tangent identity and C1 speed
   through the pair/Plane continuous linear equivalence. The original geometry gives
   injectivity, regularity and pointwise smoothness of c on [0,1]. Apply
   `regularArcNormalizedOrbit` at H.sectionPosition e. It gives a complete regular
   injective trajectory gamma of V(0), centered at S.parametrization(0), with range
   c '' (0,1), endpoint limits a,b and the two normalized tangent limits from step 1.
3. `G08_SourceSectionBoundaryIsolation` says that S meets the source boundary only
   at S.parametrization(0). Hence gamma meets S.image exactly at time zero. For
   each 0 < eta < S.radius, the closure of the image of section coordinates outside
   (-eta,eta) is disjoint from the regular source boundary, thus from each compact
   finite subarc of gamma. This closed-set separation controls distant section
   coordinates even when the original open section has no endpoint extension.
4. Apply `G08_PrescribedBallSaddleSeeds` to V, a, the outgoing unit ray and gamma,
   prescribing the ORIGINAL outgoing radius. It supplies an open parameter
   neighborhood, L_out > 0, a smooth seed b_out with b_out(0) = gamma(-L_out), and
   backward physical tails zeta_out in that prescribed ball. Apply the same result
   to -V, b, the incoming ray and t ↦ gamma(-t), prescribing the ORIGINAL incoming
   radius. Obtain L_in > 0, b_in(0) = gamma(L_in) and backward -V tails zeta_in.
   The original ball_avoids_section clauses and fixed-endpoint identities ensure
   that both families of tails avoid all of S.image.
5. Apply `G08_OpenSectionFinitePassage` to V, b_out and the reference finite path
   t ↦ gamma(t-L_out) for 0 ≤ t ≤ L_out. This path is regular, has no earlier
   section hit, and its compact image avoids each far-image closure from step 3.
   Transversality at its terminal point is H's determinant condition at zero.
   The result gives smooth positive times tau_out and coordinates u with
   tau_out(0) = L_out and u(0) = 0, and finite paths C_out from b_out to S(u).
   They solve V on an open time interval containing the closed travel interval
   and avoid the entire original S.image for 0 ≤ t < tau_out(q). Their terminal
   coordinates lie in S's original interval.
6. Apply the same passage result to -V, b_in and t ↦ gamma(L_in-t) on [0,L_in].
   Its determinant is the negative of the original nonzero determinant. The same
   boundary separation applies, giving tau_in, v and C_in, with v(0) = 0, solving
   -V and avoiding all of S.image strictly before tau_in(q). Intersect the two
   resulting open neighborhoods with U to obtain one open W containing zero.
7. For each q in W, `halfOrbitGluing` joins zeta_out and C_out at time zero to a
   curve G_out on Iic(tau_out(q)). The common value is b_out(q); restrict the
   ordinary derivatives from the seed and passage results to their closed time
   domains. Set alpha(q,t) = G_out(t+tau_out(q)). Translation gives the physical
   ODE on Iic 0 and the endpoint S(u(q)). For t < 0, the translated time is either
   in the prescribed section-free ball tail or strictly before the finite hit.
   The original section is avoided in both cases. For sufficiently negative t,
   alpha agrees with the translated tail, preserving its endpoint and ray limits.
8. Glue zeta_in and C_in to G_in on Iic(tau_in(q)), and set
   beta(q,t) = G_in(tau_in(q)-t). Reversal changes the field -V back to V, giving
   the ODE on Ici 0 and endpoint S(v(q)). For t > 0 the argument is strictly before
   the signed hit, so the same two cases exclude all of S.image. As t tends to
   plus infinity the argument tends to minus infinity, giving the incoming endpoint
   and ray limits. The endpoint and ray identities in step 1 identify these with H.
9. Restrict u,v to W; their smoothness, zero values and original-interval bounds
   persist. Select the glued total curves for q in W by classical choice and extend
   them arbitrarily outside W. Only u,v require parameter smoothness. No matching
   with H's supplied hit selectors, corridors or flight windows is needed here;
   comparison with those selectors belongs to `G08_SourceSectionHitContinuity`.
-/
theorem source_whole_section_branch_hits {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (H : Data d T) (e : Edge s) :
    let S := (H.localData e).crossSection
    let a := vertexPoint d e
    let b := vertexPoint d (ChebyshevGeometry.next e)
    ∃ W : Set (Edge s → ℝ), IsOpen W ∧ (0 : Edge s → ℝ) ∈ W ∧
      (∀ q ∈ W, (q, 0) ∈ H.parameters) ∧
      ∃ (u v : (Edge s → ℝ) → ℝ) (α β : (Edge s → ℝ) → ℝ → Plane),
        ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ v W ∧ u 0 = 0 ∧ v 0 = 0 ∧
        ∀ q ∈ W,
          u q ∈ Ioo (-S.radius) S.radius ∧
          v q ∈ Ioo (-S.radius) S.radius ∧
          IsIntegralCurveOn (α q) (fun _ ↦ parameterField d T (q, 0)) (Iic 0) ∧
          α q 0 = S.parametrization (u q) ∧
          Tendsto (α q) atBot (𝓝 a) ∧
          Tendsto (fun t ↦ ‖α q t - a‖⁻¹ • (α q t - a))
            atBot (𝓝 ((H.localData e).outgoing.ray (q, 0))) ∧
          (∀ t < 0, α q t ∉ S.image) ∧
          IsIntegralCurveOn (β q) (fun _ ↦ parameterField d T (q, 0)) (Ici 0) ∧
          β q 0 = S.parametrization (v q) ∧
          Tendsto (β q) atTop (𝓝 b) ∧
          Tendsto (fun t ↦ ‖β q t - b‖⁻¹ • (β q t - b))
            atTop (𝓝 ((H.localData e).incoming.ray (q, 0))) ∧
          (∀ t > 0, β q t ∉ S.image) := by
  classical
  let Q := Edge s → ℝ
  let S := (H.localData e).crossSection
  let U : Set Q := {q | (q, 0) ∈ H.parameters}
  let X : Q → Plane → Plane := fun q ↦ parameterField d T (q, 0)
  let C : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let c := edgePoint d e
  have hU : IsOpen U := (H.localData e).parameters_open.preimage
    (continuous_id.prodMk continuous_const)
  have h0U : (0 : Q) ∈ U := (H.localData e).zero_mem
  have hX : ContDiff ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) :=
    (parameterField_contDiff d T).comp
      (f := fun p : Q × Plane ↦ ((p.1, (0 : ℝ)), p.2))
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ c r :=
    C.contDiff.contDiffAt.comp r (d.labeling.geometry.edge_smooth e r hr)
  have hcd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv c r = C (deriv (d.labeling.geometry.edge e) r) :=
    (C.hasFDerivAt.comp_hasDerivAt r
      ((d.labeling.geometry.edge_smooth e r hr).differentiableAt (by simp)).hasDerivAt).deriv
  have hreg (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : deriv c r ≠ 0 := by
    rw [hcd r hr]
    exact fun h ↦ d.labeling.geometry.edge_regular e r hr
      (C.injective (h.trans (map_zero C).symm))
  have hinj : InjOn c (Icc 0 1) := fun _ hr _ ht h ↦
    d.labeling.geometry.edge_injective e hr ht (C.injective h)
  have hc0 : c 0 = vertexPoint d e := by
    change C (d.labeling.geometry.edge e 0) = C (d.labeling.geometry.vertex e)
    rw [d.labeling.geometry.edge_start]
  have hc1 : c 1 = vertexPoint d (ChebyshevGeometry.next e) := by
    change C (d.labeling.geometry.edge e 1) =
      C (d.labeling.geometry.vertex (ChebyshevGeometry.next e))
    rw [d.labeling.geometry.edge_finish]
  obtain ⟨speed, _, O, _, hO, _, hOc, _, ha, ha0, ha1, hpos, htan⟩ :=
    hostEdgeSpeed d T hT 0
      (by simpa [ratioRadius] using half_pos (d.ratio_pos (last s))) e
  have htan' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : X 0 (c r) = speed r • deriv c r := by
    calc
      X 0 (c r) = C (InvariantSaddles.pairValue (polynomialField d T 0 0)
          (d.labeling.geometry.edge e r)) := by
        ext i
        fin_cases i <;> rfl
      _ = speed r • deriv c r := by rw [htan r hr, map_smul, ← hcd r hr]
  obtain ⟨γ, hγ0, hγinj, hγrange, hγ, hγreg, hγa, hγb, hγout, hγin, _⟩ :=
    regularArcNormalizedOrbit c speed (X 0) O hO hOc hc hinj hreg ha ha0 ha1 hpos htan'
      (H.sectionPosition e) (H.sectionPosition_mem e)
  have hcenter : S.parametrization 0 = γ 0 := (H.section_origin e).trans hγ0.symm
  have ray_eq (w v : Plane) (a : ℝ) (ha : 0 < a) (hw : ‖w‖ = 1)
      (heq : w = a • v) : w = ‖v‖⁻¹ • v := by
    have hn : a * ‖v‖ = 1 := by
      simpa only [heq, norm_smul, Real.norm_eq_abs, abs_of_pos ha] using hw
    have hv : ‖v‖ ≠ 0 := by intro hz; simp [hz] at hn
    have hscalar : a = ‖v‖⁻¹ := (mul_eq_one_iff_eq_inv₀ hv).mp hn
    simpa only [hscalar] using heq
  have hout (q : Q) (hq : q ∈ U) :
      (H.localData e).outgoing.ray (q, 0) = ‖deriv c 0‖⁻¹ • deriv c 0 := by
    obtain ⟨a, ha, heq⟩ := H.outgoing_direction e (q, 0) hq
    exact ray_eq _ _ a ha ((H.localData e).outgoing.ray_unit (q, 0) hq) heq
  have hin (q : Q) (hq : q ∈ U) :
      (H.localData e).incoming.ray (q, 0) = ‖deriv c 1‖⁻¹ • (-deriv c 1) := by
    obtain ⟨a, ha, heq⟩ := H.incoming_direction e (q, 0) hq
    simpa only [norm_neg] using
      ray_eq _ _ a ha ((H.localData e).incoming.ray_unit (q, 0) hq) heq
  obtain ⟨hisolate, hseparate⟩ := source_section_boundary_isolation d T hT H e
  have hγboundary (t : ℝ) :
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (γ t) ∈ ChebyshevData.boundary s := by
    obtain ⟨r, hr, heq⟩ := hγrange ▸ mem_range_self t
    rw [← heq]
    exact d.labeling.geometry.edge_on_boundary e (Ioo_subset_Icc_self hr)
  have hnoCross (t : ℝ) (ht : γ t ∈ S.image) : t = 0 := by
    obtain ⟨r, hr, heq⟩ := ht
    have hr0 := (hisolate r hr).mp (heq.symm ▸ hγboundary t)
    exact hγinj (heq.symm.trans (hr0 ▸ hcenter))
  have hfar (η : ℝ) (hη : 0 < η) (hηS : η < S.radius) :
      Disjoint (range γ)
        (closure (S.parametrization '' (Ioo (-S.radius) S.radius \ Ioo (-η) η))) := by
    apply (hseparate η hη hηS).symm.mono_left
    rw [hγrange]
    exact subset_iUnion (fun j : Edge s ↦ edgePoint d j '' Ioo (0 : ℝ) 1) e
  have htrans : (deriv S.parametrization 0) 0 * X 0 (γ 0) 1 -
      (deriv S.parametrization 0) 1 * X 0 (γ 0) 0 ≠ 0 := by
    rw [← hcenter]
    exact (H.localData e).transverse (0, 0) h0U 0
      ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have heqout (q : Q) (hq : q ∈ U) : X q (c 0) = 0 := by
    rw [hc0, ← H.outgoing_endpoint e (q, 0) hq]
    exact (H.localData e).outgoing.equilibrium_zero (q, 0) hq
  have heqin (q : Q) (hq : q ∈ U) : X q (c 1) = 0 := by
    rw [hc1, ← H.incoming_endpoint e (q, 0) hq]
    exact (H.localData e).incoming.equilibrium_zero (q, 0) hq
  have heigenout (q : Q) (hq : q ∈ U) :
      fderiv ℝ (X q) (c 0) (‖deriv c 0‖⁻¹ • deriv c 0) =
        (H.localData e).outgoing.rate (q, 0) • (‖deriv c 0‖⁻¹ • deriv c 0) := by
    rw [← hout q hq, hc0, ← H.outgoing_endpoint e (q, 0) hq]
    exact (H.localData e).outgoing.eigenvector (q, 0) hq
  have hoppout (q : Q) (hq : q ∈ U) : ∃ (r : ℝ) (w : Plane), r < 0 ∧ w ≠ 0 ∧
      fderiv ℝ (X q) (c 0) w = r • w := by
    obtain ⟨r, w, hr, hw, he⟩ := (H.localData e).outgoing.opposite_eigenvalue (q, 0) hq
    refine ⟨r, w, ?_, hw, ?_⟩
    · nlinarith [(H.localData e).outgoing_rate_pos (q, 0) hq]
    · simpa only [H.outgoing_endpoint e (q, 0) hq, hc0] using he
  obtain ⟨Wo, u, α, hWo, h0Wo, hWoU, hu, hu0, hα⟩ :=
    SeparatrixGap.wholeSectionSaddleHit U hU h0U X hX.contDiffOn (c 0) heqout
      (‖deriv c 0‖⁻¹ • deriv c 0)
      (by simpa using norm_smul_inv_norm (𝕜 := ℝ) (hreg 0 (by norm_num)))
      (fun q ↦ (H.localData e).outgoing.rate (q, 0))
      ((H.localData e).outgoing.rate_continuous.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hq ↦ hq))
      (fun q hq ↦ (H.localData e).outgoing_rate_pos (q, 0) hq)
      heigenout hoppout γ hγ hγreg hγa hγout
      (H.localData e).outgoing.radius (H.localData e).outgoing.radius_pos S
      (by simpa only [H.outgoing_endpoint e (0, 0) h0U, hc0] using
        (H.localData e).outgoing.ball_avoids_section (0, 0) h0U)
      hcenter htrans (fun t ht hhit ↦ (ne_of_lt ht) (hnoCross t hhit)) hfar
  let Y : Q → Plane → Plane := fun q z ↦ -X q z
  let δ : ℝ → Plane := fun t ↦ γ (-t)
  have hY : ContDiff ℝ ∞ (fun p : Q × Plane ↦ Y p.1 p.2) := hX.neg
  have hYd (q : Q) (z : Plane) : fderiv ℝ (Y q) z = -fderiv ℝ (X q) z :=
    fderiv_neg
  have hδ : IsIntegralCurve δ (fun _ ↦ Y 0) := by
    intro t
    simpa only [δ, Y, Function.comp_def, id_eq, neg_smul, one_smul] using
      (hγ (-t)).scomp t (hasDerivAt_id t).neg
  have heigenin (q : Q) (hq : q ∈ U) :
      fderiv ℝ (Y q) (c 1) (‖deriv c 1‖⁻¹ • (-deriv c 1)) =
        (-(H.localData e).incoming.rate (q, 0)) • (‖deriv c 1‖⁻¹ • (-deriv c 1)) := by
    rw [hYd, neg_apply, ← hin q hq, hc1,
      ← H.incoming_endpoint e (q, 0) hq, (H.localData e).incoming.eigenvector (q, 0) hq,
      neg_smul]
  have hoppin (q : Q) (hq : q ∈ U) : ∃ (r : ℝ) (w : Plane), r < 0 ∧ w ≠ 0 ∧
      fderiv ℝ (Y q) (c 1) w = r • w := by
    obtain ⟨r, w, hr, hw, he⟩ := (H.localData e).incoming.opposite_eigenvalue (q, 0) hq
    have hrpos : 0 < r := by
      nlinarith [(H.localData e).incoming_rate_neg (q, 0) hq]
    refine ⟨-r, w, neg_neg_of_pos hrpos, hw, ?_⟩
    rw [hYd, neg_apply, hc1, ← H.incoming_endpoint e (q, 0) hq,
      he, neg_smul]
  have htransY : (deriv S.parametrization 0) 0 * Y 0 (δ 0) 1 -
      (deriv S.parametrization 0) 1 * Y 0 (δ 0) 0 ≠ 0 := by
    simp only [Y, δ, neg_zero, Pi.neg_apply]
    intro he
    apply htrans
    linarith
  obtain ⟨Wi, v, β, hWi, h0Wi, hWiU, hv, hv0, hβ⟩ :=
    SeparatrixGap.wholeSectionSaddleHit U hU h0U Y hY.contDiffOn (c 1)
      (fun q hq ↦ by simp only [Y, heqin q hq, neg_zero])
      (‖deriv c 1‖⁻¹ • (-deriv c 1)) (by
        simpa using
          (norm_smul_inv_norm (𝕜 := ℝ) (neg_ne_zero.mpr (hreg 1 (by norm_num)))))
      (fun q ↦ -(H.localData e).incoming.rate (q, 0))
      (((H.localData e).incoming.rate_continuous.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hq ↦ hq)).neg)
      (fun q hq ↦ neg_pos.mpr ((H.localData e).incoming_rate_neg (q, 0) hq))
      heigenin hoppin δ hδ (fun t ↦ neg_ne_zero.mpr (hγreg (-t)))
      (hγb.comp tendsto_neg_atBot_atTop) (hγin.comp tendsto_neg_atBot_atTop)
      (H.localData e).incoming.radius (H.localData e).incoming.radius_pos S
      (by simpa only [H.incoming_endpoint e (0, 0) h0U, hc1] using
        (H.localData e).incoming.ball_avoids_section (0, 0) h0U)
      (by simpa [δ] using hcenter) htransY
      (fun t ht hhit ↦ (ne_of_gt (neg_pos.mpr ht)) (hnoCross (-t) hhit))
      (fun η hη hηS ↦ (hfar η hη hηS).mono_left (by
        rintro z ⟨t, rfl⟩
        exact mem_range_self (-t)))
  refine ⟨Wo ∩ Wi, hWo.inter hWi, ⟨h0Wo, h0Wi⟩,
    (fun q hq ↦ hWoU hq.1), u, v, α, (fun q t ↦ β q (-t)),
    hu.mono inter_subset_left, hv.mono inter_subset_right, hu0, hv0, ?_⟩
  intro q hq
  obtain ⟨huq, hαode, hα0, hαlim, hαray, hαavoid⟩ := hα q hq.1
  obtain ⟨hvq, hβode, hβ0, hβlim, hβray, hβavoid⟩ := hβ q hq.2
  refine ⟨huq, hvq, hαode, hα0, ?_, ?_, hαavoid, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hc0] using hαlim
  · simpa only [hc0, hout q (hWoU hq.1)] using hαray
  · simpa [Y, X, Function.comp_def, IsIntegralCurveOn, Set.Ici, Set.Iic] using
      hβode.comp_mul (-1)
  · simpa only [neg_zero] using hβ0
  · simpa only [hc1, Function.comp_def] using hβlim.comp tendsto_neg_atTop_atBot
  · simpa only [hc1, hin q (hWoU hq.1), Function.comp_def] using
      hβray.comp tendsto_neg_atTop_atBot
  · intro t ht
    exact hβavoid (-t) (neg_neg_of_pos ht)

end Hilbert16.HostSectionGaps
