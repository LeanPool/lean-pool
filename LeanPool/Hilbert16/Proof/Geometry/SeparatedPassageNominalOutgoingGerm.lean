/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeIncidence
public import LeanPool.Hilbert16.Proof.Geometry.NominalOutgoingTransverseZero
public import LeanPool.Hilbert16.Proof.Geometry.NominalSectionSide
public import LeanPool.Hilbert16.Proof.Geometry.NominalTubeDomain

/-! # The supplied outgoing nominal tube germ preserves the positive side
Source: manuscript §2.4, lines 253–280, corrected forward passage.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The outgoing face-to-tube germ has value zero and preserves the positive side.
Source: §2.4, lines 265–280; PROOF_ROUTE §2 items 4–5.
DAG: G11_SeparatedPassageNominalOutgoingGerm.

Proof to be formalized:
On the closed outgoing reference arc every point lies in the supplied tube target.
Its field is nonzero, because the derivative of the tube inverse sends the field
vector to the unit time vector. The active source factor vanishes on the arc;
the nominal cofactor identity and the regularity of that factor imply that the
field is a nonzero multiple of the edge tangent. Consequently the derivative of
its tube transverse coordinate along the spatial edge is zero. The mean value
identity makes this coordinate constant on the reference arc. At the physical
section it is zero by the prescribed tube slice, hence it is zero at the outgoing
cut as well. This argument uses no sign of T or speed of an independently chosen
edge orbit.

The outgoing face is transverse: its chart normal velocity is v*B>0, and both
chart differentials are invertible. Thus its transverse tube coordinate j is
smooth near zero with nonzero derivative. The positive quadrant lies in the
strict source domain, so H(y,v) is interior for small y>0. Follow its tube time
slice to time zero, in either time direction. The scalar cofactor equation
preserves all three strict factor signs in either direction, so the section
point at coordinate j(y) is also interior.

It remains to orient that section. For the next corner the already established
bounded-arrival incoming limit puts every supplied positive input crossing near
its incoming cut. The physical positive section inputs are interior: the face
point is interior and backward cofactor sign preservation transports this fact
to the section. At the original section origin the active factor has nonzero
normal derivative, since its gradient is nonzero and the section is transverse
to the nonzero tangent field. Its restriction to the section therefore changes
sign at zero. Its negative side is the positive coordinate side just identified;
the other two factors are strictly negative near the origin. Every sufficiently
nearby interior section point consequently has positive coordinate. Apply this
to j(y). Continuity and j(0)=0 now give the right-filter limit. The incoming
argument applies also to the cyclic successor of the last edge.
-/
theorem separatedPassageNominalOutgoingGerm {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (ε buffer : ℝ) (R : TransitionMaps D N)
    (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : Edge s → ℝ) (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
    (tube : Edge s → OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : Edge s → ℝ)
    (hgeom :
      let box := fun k ↦ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
      let closedBox := fun k ↦ Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)
      let quadrant := fun k ↦ Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)
      let initialPatch := (D.localData (last s)).crossSection.parametrization ''
        Icc (-buffer) buffer
      0 < ε ∧ 0 < buffer ∧
      (D.localData (last s)).crossSection.radius < buffer ∧
      buffer < width (last s) ∧
      (∀ k, (D.localData k).crossSection.radius < width k ∧
        width k < (D₀.localData k).crossSection.radius) ∧
      (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.corner k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.incoming l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.outgoing l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (closure (N.incoming k)) (closure (N.outgoing l))) ∧
      (∀ k, Disjoint (closure (N.corner k)) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (closure (N.incoming k)) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (closure (N.outgoing k)) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ N.corner k ∧
          N.sector p k = H k p '' quadrant k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧ z.2 ∈ H k z.1 '' box k} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ box k, speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) '' (H k 0 '' quadrant k) ⊆ ChebyshevData.domain s) ∧
      (∀ k, ∀ p ∈ D.parameters, ∀ x ∈ Ioo (0 : ℝ) ε,
        ∃ entry exit a b : ℝ,
          0 < entry ∧ entry < exit ∧ exit < R.flight k p x ∧
          a ∈ Ioo (0 : ℝ) (v k) ∧ b ∈ Ioo (0 : ℝ) (u k) ∧
          R.path k p x entry = H k p (u k, a) ∧
          R.path k p x exit = H k p (b, v k) ∧
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ N.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ N.outgoing k)) ∧
      (∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) ⊆
          (tube e).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) ∧
      (∀ e, ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) →
        ∀ t ∈ Icc 0 L,
          ((tube e).symm (p, path t)).2.1 = ((tube e).symm (p, path 0)).2.1 + t ∧
          ((tube e).symm (p, path t)).2.2 = ((tube e).symm (p, path 0)).2.2))
    (_hsections :
      (∀ p ∈ D.parameters, ∀ k,
        ContDiffOn ℝ ∞ (HostSectionGaps.centeredParametrization D p k)
          (HostSectionGaps.centeredInterval D p k) ∧
        Topology.IsEmbedding (fun x : HostSectionGaps.centeredInterval D p k ↦
          HostSectionGaps.centeredParametrization D p k x) ∧
        ∀ x ∈ HostSectionGaps.centeredInterval D p k,
          deriv (HostSectionGaps.centeredParametrization D p k) x 0 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 1 -
            deriv (HostSectionGaps.centeredParametrization D p k) x 1 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 0 ≠ 0))
    (_hunique : (∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x)) :
    ∀ k,
      Tendsto (fun y : ℝ ↦ ((tube k).symm (0, H k 0 (y, v k))).2.2)
        (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  obtain ⟨hε, _, _, _, _, hdom, _, _, _, _, _, _, _, _, _,
    hcharts, hcross, htubes, _⟩ := hgeom
  have hzero : (0 : Parameters s) ∈ D.parameters := (D.localData (last s)).zero_mem
  intro k
  obtain ⟨hu, hv, _, hchart, _, _, _, _, _, _, hcut, hquad⟩ := hcharts k
  obtain ⟨hl, hh, hw, hsource, _, hinverse, hparam, hback, hbase, hslice, hode⟩ := htubes k
  -- Positive inputs to the next corner reach the interior; propagate this fact backward.
  have hright : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (finTwoArrowEquiv ℝ) ((D.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s := by
    filter_upwards [Ioo_mem_nhdsGT hε] with x hx
    let n := ChebyshevGeometry.next k
    obtain ⟨entry, exit, a, b, hen, hee, hef, ha, _, hentry, _⟩ :=
      hcross n 0 hzero x hx
    obtain ⟨hun, hvn, _, _, _, _, _, _, _, _, _, hquadn⟩ := hcharts n
    have hinterior : (finTwoArrowEquiv ℝ) (R.path n 0 x entry) ∈
        ChebyshevData.domain s := by
      rw [hentry]
      apply hquadn
      exact ⟨H n 0 (u n, a),
        ⟨(u n, a), ⟨⟨hun, by linarith⟩, ⟨ha.1, by linarith [ha.2]⟩⟩, rfl⟩, rfl⟩
    have hR := R.realizes n (0, x) (by rw [hdom n]; exact ⟨hzero, hx⟩)
    obtain ⟨_, _, _, _, hflight, hpath, hstart, _, _⟩ := hR
    have hinitial := nominalDomainInvarianceOn d T hpath
      ⟨hen.le, (hee.trans hef).le⟩ hinterior 0 ⟨le_rfl, hflight.le⟩
    simpa only [hstart, HostSectionGaps.centeredParametrization,
      HostSectionGaps.movingCenter, n, previous_next, (D.localData k).stable_zero,
      zero_add] using hinitial
  have hsection0 : (0 : ℝ) ∈ Ioo (-(D.localData k).crossSection.radius)
      (D.localData k).crossSection.radius :=
    ⟨neg_neg_of_pos (D.localData k).crossSection.radius_pos,
      (D.localData k).crossSection.radius_pos⟩
  have hsectionDiff := ((D.localData k).crossSection.parametrization_smooth.contDiffAt
    (isOpen_Ioo.mem_nhds hsection0)).differentiableAt (by simp)
  have hside := nominalSectionSide d T k
    ⟨(D.sectionPosition_mem k).1.le, (D.sectionPosition_mem k).2.le⟩
    (D.localData k).crossSection.parametrization hsectionDiff (D.section_origin k)
    ((D.localData k).transverse 0 hzero 0 hsection0) hright
  have harc : ∀ r ∈ Icc (D.outgoingCut k) (D.sectionPosition k),
      ((0 : Parameters s), HostSectionGaps.edgePoint d k r) ∈ (tube k).target :=
    fun r hr ↦ hbase ⟨hzero, Or.inl (N.outgoing_reference k r hr)⟩
  have hcoord0 : ((tube k).symm (0, H k 0 (0, v k))).2.2 = 0 := by
    rw [hcut]
    exact nominalOutgoingTransverseZero D k (tube k) (lo k) (hi k) (width k)
      hl hh hw hsource hparam (hinverse.differentiableOn (by simp)) harc
      (hslice 0 hzero) hode
  have hfaceSource : ((0 : ℝ), v k) ∈ (H k 0).source := by
    apply (hchart 0 hzero).1
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
      ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  have hface : ContinuousAt (fun y : ℝ ↦ H k 0 (y, v k)) 0 :=
    ((H k 0).continuousOn.continuousAt ((H k 0).open_source.mem_nhds hfaceSource)).comp
      (f := fun y : ℝ ↦ (y, v k))
      (continuousAt_id.prodMk continuousAt_const)
  have htarget0 : ((0 : Parameters s), H k 0 (0, v k)) ∈ (tube k).target := by
    rw [hcut]
    exact harc _ ⟨le_rfl, (D.outgoingCut_mem k).2.le⟩
  have hpair : ContinuousAt (fun y : ℝ ↦ ((0 : Parameters s), H k 0 (y, v k))) 0 :=
    continuousAt_const.prodMk hface
  have hcoord : ContinuousAt
      (fun y : ℝ ↦ ((tube k).symm (0, H k 0 (y, v k))).2.2) 0 :=
    (((tube k).symm.continuousOn.continuousAt
      ((tube k).open_target.mem_nhds htarget0)).comp
      (f := fun y : ℝ ↦ ((0 : Parameters s), H k 0 (y, v k))) hpair).snd.snd
  have hlimit : Tendsto (fun y : ℝ ↦ ((tube k).symm (0, H k 0 (y, v k))).2.2)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [hcoord0] using hcoord.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlimit
  have htarget := hpair.eventually ((tube k).open_target.mem_nhds htarget0)
  have hnear := hlimit.eventually hside
  filter_upwards [htarget.filter_mono nhdsWithin_le_nhds, hnear,
    Ioo_mem_nhdsGT (show 0 < 2 * u k by linarith)] with y hyt hys hy
  apply hys
  apply nominalTubeDomain D k (tube k) (lo k) (hi k) (width k) hl hh
    hsource hback (hslice 0 hzero) hode hyt
  apply hquad
  exact ⟨H k 0 (y, v k),
    ⟨(y, v k), ⟨hy, ⟨hv, by linarith⟩⟩, rfl⟩, rfl⟩

end Hilbert16.HostCyclicPassage
