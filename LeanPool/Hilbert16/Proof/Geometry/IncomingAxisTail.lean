/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.IncomingAxisRay
public import LeanPool.Hilbert16.Proof.Geometry.NormalizedPositiveCurve

/-! # The stable tail from the positive incoming chart axis

Source: §2.3, lines 232–250, and corrected §2.4, lines 253–280.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Near parameter zero the positive incoming cut has a forward stable tail with
the prescribed incoming ray, avoiding the entire retained section, including at time zero.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3 lines 232–250
and corrected §2.4 lines 253–280; PROOF_ROUTE Section 2 items 3–5. This is the
chart-axis part of the branch-identification argument, an expansion of a source omission.

Proof: Fix k. In the chart solve a'=-a*A(k,p,(a,0)), a(0)=u(k). Smoothness gives
local existence and uniqueness. The bounds A>=speed>0 on a neighborhood of [0,u]
make this interval forward invariant, and uniqueness at zero gives a(t)>0 at all
finite times. Continuation in this compact interval gives existence for every t>=0.
Gronwall gives a(t)<=u*exp(-speed*t), hence a(t) tends to zero. Compose (a(t),0)
with H(k,p) and apply the chart field identity to obtain the physical ODE.

The derivative of H at zero is invertible because H and its inverse are smooth.
Consequently the normalized limiting ray of this curve is the normalization of
DH(k,p,0)(1,0). Differentiating the chart field identity at zero makes this vector
a stable eigenvector with eigenvalue -A(k,p,0). BranchRoute supplies a unit stable
eigenvector and an opposite-sign second eigenvalue, so the two stable eigenspaces
are the same one-dimensional space. At p=0, the nominal cut identity and ODE
uniqueness identify this positive axis orbit with the terminal reference edge;
its ray is the negative endpoint edge tangent, hence the supplied incoming ray.
Continuity of both unit vectors fixes the sign on a neighborhood of zero.

At p=0, the closed axis segment H(k,0)([0,u]×{0}) equals the terminal closed edge
arc from incomingCut to the vertex: the scalar solution covers (0,u], and the
complete oriented reference edge covers the terminal arc, with uniqueness fixing
their common cut. The arc without its endpoint belongs to the specified incoming
ball by incoming_local_arc; the vertex belongs because the radius is positive.
The segment is compact. Joint continuity of H and compact-product neighborhoods
therefore keep its perturbed images in that open ball. Its center is the same
fixed vertex by incoming_endpoint and next(previous k)=k. The ball is disjoint
from the whole retained section by BranchRoute.ball_avoids_section. Thus the tail
avoids this section even at its initial cut. Intersect this neighborhood, the ray
sign neighborhood and G.D.parameters to obtain the required open W.
-/
theorem incomingAxisTail {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ G.D.parameters ∧ ∀ p ∈ W, ∃ β : ℝ → Plane,
      IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Ici 0) ∧
      β 0 = G.H k p (G.u k, 0) ∧
      Tendsto β atTop (𝓝 ((G.D.localData (previous k)).incoming.equilibrium p)) ∧
      Tendsto (fun t ↦
        ‖β t - (G.D.localData (previous k)).incoming.equilibrium p‖⁻¹ •
          (β t - (G.D.localData (previous k)).incoming.equilibrium p))
        atTop (𝓝 ((G.D.localData (previous k)).incoming.ray p)) ∧
      ∀ t ≥ 0, β t ∉ (G.D.localData (previous k)).crossSection.image := by
  obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hin, hout, hquad⟩ := G.charts k
  let box := Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)
  have hboxOpen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have haxis (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (G.u k)) : (x, 0) ∈ box :=
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hcenter (p : Parameters s) (hp : p ∈ G.D.parameters) :
      (G.D.localData (previous k)).incoming.equilibrium p =
        HostSectionGaps.vertexPoint d k := by
    simpa only [next_previous] using G.D.incoming_endpoint (previous k) p hp
  have hnominal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (G.u k)) :
      G.H k 0 (x, 0) ∈ Metric.ball (HostSectionGaps.vertexPoint d k)
        (G.D.localData (previous k)).incoming.radius := by
    obtain ⟨r, hr, heq⟩ := nominalIncomingAxisArc hT G k x hx
    rw [heq]
    by_cases hr1 : r = 1
    · subst r
      have he : HostSectionGaps.edgePoint d (previous k) 1 =
          HostSectionGaps.vertexPoint d k := by
        simp only [HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
          d.labeling.geometry.edge_finish, next_previous]
      rw [he]
      exact Metric.mem_ball_self (G.D.localData (previous k)).incoming.radius_pos
    · simpa only [next_previous] using G.D.incoming_local_arc (previous k) r
        ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩
  let S : Set (Parameters s × ℝ) := {z | z.1 ∈ G.D.parameters ∧
    G.H k z.1 (z.2, 0) ∈ Metric.ball (HostSectionGaps.vertexPoint d k)
      (G.D.localData (previous k)).incoming.radius}
  have hlocal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (G.u k)) : S ∈ 𝓝 (0, x) := by
    have hh : ContinuousAt (fun z : Parameters s × (ℝ × ℝ) ↦ G.H k z.1 z.2)
        (0, (x, 0)) := (hH.contDiffAt ((G.parameters_open.prod hboxOpen).mem_nhds
      ⟨G.zero_mem, haxis x hx⟩)).continuousAt
    have harg : ContinuousAt (fun z : Parameters s × ℝ ↦ (z.1, (z.2, (0 : ℝ))))
        (0, x) := continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
    have hcomp : ContinuousAt (fun z : Parameters s × ℝ ↦ G.H k z.1 (z.2, 0)) (0, x) := by
      convert hh.comp (f := fun z : Parameters s × ℝ ↦ (z.1, (z.2, (0 : ℝ)))) harg using 1
      funext z; rfl
    have hp : ∀ᶠ z : Parameters s × ℝ in 𝓝 (0, x), z.1 ∈ G.D.parameters :=
      continuousAt_fst.preimage_mem_nhds (G.parameters_open.mem_nhds G.zero_mem)
    exact hp.and (hcomp.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hnominal x hx)))
  have hprod : S ∈ (𝓝 (0 : Parameters s)) ×ˢ (𝓝ˢ (Icc (0 : ℝ) (G.u k))) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall (fun x hx ↦ by
      rw [← nhds_prod_eq]; exact hlocal x hx)
  obtain ⟨P, hP, C, hC, hPC⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨W₀, hW₀P, hW₀, h0W₀⟩ := mem_nhds_iff.mp hP
  obtain ⟨J, hJ, hKJ, hJC⟩ := mem_nhdsSet_iff_exists.mp hC
  obtain ⟨W₁, hW₁, h0W₁, hW₁sub, hray⟩ := incomingAxisRay hT G k
  refine ⟨W₀ ∩ W₁, hW₀.inter hW₁, ⟨h0W₀, h0W₁⟩,
    fun p hp ↦ hW₁sub hp.2, ?_⟩
  intro p hp
  have hpD := hW₁sub hp.2
  have hAp : ContDiffOn ℝ 1 (fun x : ℝ ↦ G.A k p (x, 0))
      (Ioo (-3 * G.u k) (3 * G.u k)) := by
    apply (hA.of_le (by simp)).comp
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    intro x hx
    exact ⟨hpD, hx, ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha0, ha, habound, halim⟩ := scalarStableAxisOrbit
    (fun x : ℝ ↦ G.A k p (x, 0)) (G.u k) (G.speed k) hu hs hAp
    (fun x hx ↦ ((hfield p hpD).2 (x, 0) (haxis x hx)).1)
  have hHpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (G.u k)) :
      HasFDerivAt (G.H k p) (fderiv ℝ (G.H k p) (x, 0)) (x, 0) := by
    have hh := (hH.contDiffAt ((G.parameters_open.prod hboxOpen).mem_nhds
      ⟨hpD, haxis x hx⟩)).comp (x, 0) (contDiffAt_const.prodMk contDiffAt_id)
    exact (hh.differentiableAt (by simp)).hasFDerivAt
  have hH0 : G.H k p (0, 0) = (G.D.localData (previous k)).incoming.equilibrium p :=
    (hbox p hpD).2.1.trans (hcenter p hpD).symm
  refine ⟨fun t ↦ G.H k p (a t, 0), ?_, by simp only [ha0], ?_, ?_, ?_⟩
  · intro t ht
    have hmem : a t ∈ Icc (0 : ℝ) (G.u k) :=
      ⟨(habound t ht).1.1.le, (habound t ht).1.2⟩
    have hd := (hHpoint (a t) hmem).comp_hasDerivWithinAt t
      ((ha t ht).prodMk (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)))
    have hf := ((hfield p hpD).2 (a t, 0) (haxis (a t) hmem)).2.2
    simp only [zero_mul] at hf
    convert hd using 1
    · funext t; rfl
    · exact hf.symm
  · have hh := (hHpoint 0 ⟨le_rfl, hu.le⟩).continuousAt
    simpa only [Function.comp_def, hH0] using
      hh.tendsto.comp (halim.prodMk_nhds tendsto_const_nhds)
  · obtain ⟨b, hb, hder⟩ := hray p hp.2
    exact SeparatrixGap.normalizedPositiveCurve hder hH0 hb
      ((G.D.localData (previous k)).incoming.ray_unit p hpD) halim
      ((eventually_ge_atTop 0).mono (fun t ht ↦ (habound t ht).1.1))
  · intro t ht
    have hmem : a t ∈ Icc (0 : ℝ) (G.u k) :=
      ⟨(habound t ht).1.1.le, (habound t ht).1.2⟩
    have hball := (hPC (show (p, a t) ∈ P ×ˢ C from
      ⟨hW₀P hp.1, hJC (hKJ hmem)⟩)).2
    rw [← hcenter p hpD] at hball
    exact Set.disjoint_left.mp
      ((G.D.localData (previous k)).incoming.ball_avoids_section p hpD) hball

end Hilbert16.HostCyclicPassage
