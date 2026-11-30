/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingFaceAxisRay
public import LeanPool.Hilbert16.Proof.Geometry.NormalizedPositiveCurve

/-! # The backward axis tail of a supplied outgoing face
Source: manuscript §§2.3–2.4, lines 232–280; corrected forward draft Lemma 2.3 (published as
Lemma 7.1).
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The positive outgoing axis of the supplied chart has the prescribed unstable
ray and avoids the entire retained section on one parameter neighborhood.

Source: manuscript §§2.3–2.4, lines 232–280; PROOF_ROUTE Section 2 items 3–5.
DAG: G11_OutgoingFaceAxisTail. This expands the axis part of the source's omitted
branch-identification argument, without choosing a new chart or support geometry.

Proof to be formalized: apply scalarStableAxisOrbit to x ↦ B(p,(0,x)) on [0,v].
Reverse its time to obtain a positive solution b'=b B(p,(0,b)) for t≤0, starting
at v, bounded above by v exp(speed*t), and tending to zero at minus infinity.
Compose (0,b(t)) with H(p); the chart identity gives the physical ODE.

At nominal parameters, hostEdgeSpeed and regularArcOrbit provide the complete
oriented reference edge. Shift its time to the outgoing cut. Its initial point
equals H(0,(0,v)). Global polynomial smoothness and continuousEndpointUniqueness
identify the two physical backward solutions on every finite interval. The
reference edge parameter is increasing; at nonpositive times it lies between
zero and outgoingCut. The scalar solution covers (0,v] by continuity, its limit
zero and the initial value v. Thus the whole closed nominal chart axis belongs
to the closed reference arc. The positive part is in the prescribed outgoing
ball by outgoing_local_arc, and the vertex is in it by radius_pos.

The derivative L=DH(p,0) is invertible, since the chart and its inverse are smooth
on their stated open domains. Differentiate the conjugacy at zero to obtain
DX(vertex)L(x,y)=L(-A(p,0)*x,B(p,0)*y). Pull the supplied positive eigenray back by
L inverse. Its first coordinate vanishes because its eigenvalue is positive
and -A(p,0) is negative; its second coordinate is nonzero. Hence L(0,1) is a
nonzero scalar multiple of outgoing.ray(p). At p=0 this scalar is positive:
the nominal-axis identification above, the compact embedded closed edge and
its nonzero derivative at zero identify the positive-axis limiting direction
with its positive edge tangent. outgoing_direction and ray_unit identify that
normalized tangent with outgoing.ray(0). A linear functional positive on the
nominal ray and continuity of the ray and chart derivative retain the positive
sign near p=0. normalizedPositiveCurve now gives the normalized limit of the
physical backward orbit along this same ray; continuity gives its vertex limit.

Finally joint continuity of H and compactness of [0,v] keep the entire perturbed
axis in the same open outgoing ball near zero parameters. outgoing_endpoint
keeps its center at the fixed vertex, and ball_avoids_section excludes every
point of the original section, including at t=0. Intersect this neighborhood,
the ray-sign neighborhood and D.parameters, and take an open neighborhood of
zero contained in the intersection. No tube, hit coordinate regularity, finite
leg, or additional nominal support datum is assumed. -/
theorem outgoingFaceAxisTail {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D : HostSectionGaps.Data d T) (k : Edge s)
    (H : Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : ℝ) (A B : Parameters s → (ℝ × ℝ) → ℝ)
    (hu : 0 < u) (hv : 0 < v) (hspeed : 0 < speed)
    (hsource : ∀ p ∈ D.parameters,
      (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)) ⊆ (H p).source ∧
      H p 0 = vertexPoint d k)
    (hH : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hHi : ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H z.1).symm z.2)
      {z | z.1 ∈ D.parameters ∧
        z.2 ∈ H z.1 '' (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))})
    (hA : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hB : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hfield : ∀ p ∈ D.parameters,
      ∀ z ∈ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)),
        speed ≤ A p z ∧ speed ≤ B p z ∧
        fderiv ℝ (H p) z (-z.1 * A p z, z.2 * B p z) =
          parameterField d T p (H p z))
    (hcut : H 0 (0, v) = edgePoint d k (D.outgoingCut k)) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ D.parameters ∧ ∀ p ∈ W, ∃ β : ℝ → Plane,
      IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Iic 0) ∧
      β 0 = H p (0, v) ∧
      Tendsto β atBot (𝓝 ((D.localData k).outgoing.equilibrium p)) ∧
      Tendsto (fun t ↦
        ‖β t - (D.localData k).outgoing.equilibrium p‖⁻¹ •
          (β t - (D.localData k).outgoing.equilibrium p))
        atBot (𝓝 ((D.localData k).outgoing.ray p)) ∧
      ∀ t ≤ 0, β t ∉ (D.localData k).crossSection.image := by
  have hopenP := (D.localData k).parameters_open
  have hzeroP := (D.localData k).zero_mem
  let box := Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)
  have hsourceOpen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have haxis (x : ℝ) (hx : x ∈ Icc (0 : ℝ) v) : (0, x) ∈ box :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hcenter (p : Parameters s) (hp : p ∈ D.parameters) :
      (D.localData k).outgoing.equilibrium p =
        HostSectionGaps.vertexPoint d k := by
    exact D.outgoing_endpoint k p hp
  have hnominal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) v) :
      H 0 (0, x) ∈ Metric.ball (HostSectionGaps.vertexPoint d k)
        (D.localData k).outgoing.radius := by
    obtain ⟨r, hr, heq⟩ := nominalOutgoingFaceAxisArc hT D k H u v speed A B hu hv hspeed
      hsource hH hB hfield hcut x hx
    rw [heq]
    by_cases hr0 : r = 0
    · subst r
      have he : HostSectionGaps.edgePoint d k 0 =
          HostSectionGaps.vertexPoint d k := by
        simp only [HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
          d.labeling.geometry.edge_start]
      rw [he]
      exact Metric.mem_ball_self (D.localData k).outgoing.radius_pos
    · exact D.outgoing_local_arc k r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩
  let S : Set (Parameters s × ℝ) := {z | z.1 ∈ D.parameters ∧
    H z.1 (0, z.2) ∈ Metric.ball (HostSectionGaps.vertexPoint d k)
      (D.localData k).outgoing.radius}
  have hlocal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) v) : S ∈ 𝓝 (0, x) := by
    have hh : ContinuousAt (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2)
        (0, (0, x)) := (hH.contDiffAt ((hopenP.prod hsourceOpen).mem_nhds
      ⟨hzeroP, haxis x hx⟩)).continuousAt
    have harg : ContinuousAt (fun z : Parameters s × ℝ ↦ (z.1, ((0 : ℝ), z.2)))
        (0, x) := continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    have hcomp : ContinuousAt (fun z : Parameters s × ℝ ↦ H z.1 (0, z.2)) (0, x) := by
      convert hh.comp (f := fun z : Parameters s × ℝ ↦ (z.1, ((0 : ℝ), z.2))) harg using 1
      funext z; rfl
    have hp : ∀ᶠ z : Parameters s × ℝ in 𝓝 (0, x), z.1 ∈ D.parameters :=
      continuousAt_fst.preimage_mem_nhds (hopenP.mem_nhds hzeroP)
    exact hp.and (hcomp.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hnominal x hx)))
  have hprod : S ∈ (𝓝 (0 : Parameters s)) ×ˢ (𝓝ˢ (Icc (0 : ℝ) v)) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall (fun x hx ↦ by
      rw [← nhds_prod_eq]; exact hlocal x hx)
  obtain ⟨P, hP, C, hC, hPC⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨W₀, hW₀P, hW₀, h0W₀⟩ := mem_nhds_iff.mp hP
  obtain ⟨J, hJ, hKJ, hJC⟩ := mem_nhdsSet_iff_exists.mp hC
  obtain ⟨W₁, hW₁, h0W₁, hW₁sub, hray⟩ := outgoingFaceAxisRay hT D k H u v speed A B hu hv hspeed
    hsource hH hHi hA hB hfield hcut
  refine ⟨W₀ ∩ W₁, hW₀.inter hW₁, ⟨h0W₀, h0W₁⟩,
    fun p hp ↦ hW₁sub hp.2, ?_⟩
  intro p hp
  have hpD := hW₁sub hp.2
  have hAp : ContDiffOn ℝ 1 (fun x : ℝ ↦ B p (0, x))
      (Ioo (-3 * v) (3 * v)) := by
    apply (hB.of_le (by simp)).comp
      (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    intro x hx
    exact ⟨hpD, ⟨by linarith, by linarith⟩, hx⟩
  obtain ⟨a, ha0, ha, habound, halim⟩ := scalarStableAxisOrbit
    (fun x : ℝ ↦ B p (0, x)) v speed hv hspeed hAp
    (fun x hx ↦ (hfield p hpD (0, x) (haxis x hx)).2.1)
  let b : ℝ → ℝ := fun t ↦ a (-t)
  have hb0 : b 0 = v := by simpa [b] using ha0
  have hbmem (t : ℝ) (ht : t ≤ 0) : b t ∈ Icc (0 : ℝ) v :=
    ⟨(habound (-t) (neg_nonneg.mpr ht)).1.1.le,
      (habound (-t) (neg_nonneg.mpr ht)).1.2⟩
  have hbder (t : ℝ) (ht : t ≤ 0) :
      HasDerivWithinAt b (b t * B p (0, b t)) (Iic 0) t := by
    have hd := (ha (-t) (neg_nonneg.mpr ht)).comp t
      (hasDerivWithinAt_id t (Iic 0)).neg
      (show MapsTo (fun t : ℝ ↦ -t) (Iic 0) (Ici 0) by
        intro x hx
        change 0 ≤ -x
        exact neg_nonneg.mpr hx)
    simpa [b, Function.comp_def] using hd
  have hblim : Tendsto b atBot (𝓝 0) := halim.comp tendsto_neg_atBot_atTop
  have hHpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) v) :
      HasFDerivAt (H p) (fderiv ℝ (H p) (0, x)) (0, x) := by
    have hh := (hH.contDiffAt ((hopenP.prod hsourceOpen).mem_nhds
      ⟨hpD, haxis x hx⟩)).comp (0, x) (contDiffAt_const.prodMk contDiffAt_id)
    exact (hh.differentiableAt (by simp)).hasFDerivAt
  have hH0 : H p (0, 0) = (D.localData k).outgoing.equilibrium p :=
    (hsource p hpD).2.trans (hcenter p hpD).symm
  refine ⟨fun t ↦ H p (0, b t), ?_, by simp only [hb0], ?_, ?_, ?_⟩
  · intro t ht
    have hmem := hbmem t ht
    have hd := (hHpoint (b t) hmem).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t (Iic 0) (0 : ℝ)).prodMk (hbder t ht))
    have hf := (hfield p hpD (0, b t) (haxis (b t) hmem)).2.2
    simp only [neg_zero, zero_mul] at hf
    convert hd using 1
    · funext t; rfl
    · exact hf.symm
  · have hh := (hHpoint 0 ⟨le_rfl, hv.le⟩).continuousAt
    simpa only [Function.comp_def, hH0] using
      hh.tendsto.comp (tendsto_const_nhds.prodMk_nhds hblim)
  · obtain ⟨c, hc, hder⟩ := hray p hp.2
    exact SeparatrixGap.normalizedPositiveCurve hder hH0 hc
      ((D.localData k).outgoing.ray_unit p hpD) hblim
      ((eventually_le_atBot 0).mono (fun t ht ↦
        (habound (-t) (neg_nonneg.mpr ht)).1.1))
  · intro t ht
    have hball := (hPC (show (p, b t) ∈ P ×ˢ C from
      ⟨hW₀P hp.1, hJC (hKJ (hbmem t ht))⟩)).2
    rw [← hcenter p hpD] at hball
    exact Set.disjoint_left.mp
      ((D.localData k).outgoing.ball_avoids_section p hpD) hball

end Hilbert16.HostCyclicPassage
