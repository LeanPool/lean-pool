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
public import LeanPool.Hilbert16.Proof.Geometry.NominalIncomingFaceLimit
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedPassageNominalOutgoingGerm
public import LeanPool.Hilbert16.Proof.Geometry.HostCornerOrientation

/-! # Identifying the supplied nominal passage in its fixed saddle and tube charts
Source: corrected manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The two geometric germs needed to identify the supplied nominal passages.
Source: manuscript §2.4, lines 253–280, corrected forward passage; PROOF_ROUTE §2 items 4–5.
DAG: G11_SeparatedPassageNominalFaceGerms.

Proof to be formalized:
At parameter zero the stable and unstable section coordinates vanish. At each
incoming cut the given axis is the stable source half-branch: its chart vector
is a negative multiple of the first coordinate direction and the cut is the
specified point of that branch. Uniqueness for the smooth physical field
identifies the axis orbit with that branch. The corresponding assertion holds
for the outgoing axis. The regular reference arc lies in the supplied tube.
Its transverse coordinate is constant by the tube evolution identity, hence
zero since the section has tube coordinates (0,0).

At the incoming face, transversality follows from u>0 and A>=speed>0.
The inverse function theorem for regular section transport gives a local
section-to-face germ taking zero to zero with nonzero derivative. Compactness
of the regular reference arc keeps nearby segments in the incoming open set.
Their tube clock increases with unit speed. Compare each supplied incoming
segment with this germ by ODE uniqueness. No different face hit in the supplied
positive face can occur: the chart first coordinate strictly decreases, and the
regular tube is injective with a strictly increasing clock. Thus every choice
of the entry witnesses in the conclusion has face coordinate equal to this
local germ for sufficiently small positive x, proving convergence to zero.
This also identifies the positive section side with the interior face side,
because the supplied crossings exist for every x in (0,epsilon).

At the outgoing face the tube transverse coordinate j(y) is a smooth local
germ; it vanishes at zero by the outgoing reference arc identification. Its
derivative there is nonzero, since the field is transverse to the outgoing
face (v>0 and B>=speed>0) and the tube chart is a local diffeomorphism.
The chart positive quadrant is in the source domain. Nominal cofactor sign
invariance preserves that domain along nearby outgoing regular segments.
At the same physical section the incoming germ for the NEXT corner identifies
this interior side with positive section coordinates. Hence j(y)>0 for all
sufficiently small y>0. Continuity and j(0)=0 give the right-filter limit.
This argument applies cyclically, including the last edge. It does not require
T>0, a compact support package, continuity of the selected entry times, a limit
of the outgoing saddle coordinate, or positivity of the final circuit output.
All germs must be identified with the supplied H, tube, and R.
-/
theorem separatedPassageNominalFaceGerms {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    (hsections :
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
    (hunique : (∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x)) :
    ∀ k,
      Tendsto (fun y : ℝ ↦ ((tube k).symm (0, H k 0 (y, v k))).2.2)
        (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
      ∀ entry exit a b : ℝ → ℝ,
        (∀ x ∈ Ioo (0 : ℝ) ε,
          0 < entry x ∧ entry x < exit x ∧ exit x < R.flight k 0 x ∧
          a x ∈ Ioo (0 : ℝ) (v k) ∧ b x ∈ Ioo (0 : ℝ) (u k) ∧
          R.path k 0 x (entry x) = H k 0 (u k, a x) ∧
          R.path k 0 x (exit x) = H k 0 (b x, v k) ∧
          (∀ t ∈ Icc 0 (entry x), R.path k 0 x t ∈ N.incoming k) ∧
          (∀ t ∈ Icc (entry x) (exit x),
            R.path k 0 x t ∈ H k 0 '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc (exit x) (R.flight k 0 x), R.path k 0 x t ∈ N.outgoing k)) →
        Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hout := separatedPassageNominalOutgoingGerm
    D₀ D N ε buffer R H u v speed A B tube lo hi width hgeom hsections hunique
  obtain ⟨hε, _, _, _, hwidth, hdom, _, _, _, _, _, _, _, _, _,
    hcharts, _, htubes, hevolution⟩ := hgeom
  have hzero : (0 : Parameters s) ∈ D.parameters := (D.localData (last s)).zero_mem
  intro k
  refine ⟨hout k, ?_⟩
  intro entry exit a b hw
  let e := previous k
  obtain ⟨hu, hv, _, hchart, _, _, _, _, _, _, _, hquad⟩ := hcharts k
  obtain ⟨hl, hh, _, hsource, _, _, hparam, _, hbase, hslice, _⟩ := htubes e
  have hface : ContinuousOn (fun y ↦ H k 0 (u k, y)) (Icc 0 (v k)) := by
    apply (H k 0).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    intro y hy
    apply (hchart 0 hzero).1
    exact ⟨⟨by dsimp; linarith only [hu], by dsimp; linarith only [hu]⟩,
      ⟨by dsimp; linarith only [hv, hy.1], by dsimp; linarith only [hv, hy.2]⟩⟩
  apply nominalIncomingFaceLimit D k (hi e) (v k) hh
    (fun y ↦ H k 0 (u k, y)) hface
    (fun y hy ↦ hquad ⟨H k 0 (u k, y),
      ⟨(u k, y), ⟨⟨hu, by linarith⟩, ⟨hy.1, by linarith [hy.2]⟩⟩, rfl⟩, rfl⟩)
    (R.path k 0) entry a
  filter_upwards [Ioo_mem_nhdsGT hε] with x hx
  obtain ⟨hen, hee, hef, ha, _, hentry, _, hin, _, _⟩ := hw x hx
  have hR := R.realizes k (0, x) (by rw [hdom k]; exact ⟨hzero, hx⟩)
  obtain ⟨_, _, hxsection, _, _, hpath, hstart, _, _⟩ := hR
  have hcenter : HostSectionGaps.movingCenter D 0 e = 0 := (D.localData e).stable_zero
  have hxwidth : x ∈ Ioo (-width e) (width e) := by
    change x ∈ HostSectionGaps.centeredInterval D 0 e at hxsection
    simp only [HostSectionGaps.centeredInterval, hcenter, sub_zero] at hxsection
    exact ⟨by linarith [hxsection.1, (hwidth e).1], hxsection.2.trans (hwidth e).1⟩
  have hz : ((0 : Parameters s), (0, x)) ∈ (tube e).source := by
    rw [hsource]
    exact ⟨hzero, ⟨hl, hh⟩, hxwidth⟩
  have htube : tube e (0, (0, x)) = (0, R.path k 0 x 0) := by
    apply Prod.ext
    · exact hparam _ hz
    · rw [hslice 0 hzero x hxwidth, hstart]
      simp only [HostSectionGaps.centeredParametrization, ← show e = previous k from rfl,
        hcenter, zero_add]
  have hinv := (tube e).left_inv hz
  rw [htube] at hinv
  have hsmall : Icc (0 : ℝ) (entry x) ⊆ Icc 0 (R.flight k 0 x) :=
    Icc_subset_Icc le_rfl (hee.trans hef).le
  have hpath' := hpath.mono hsmall
  have hcontained (t : ℝ) (ht : t ∈ Icc 0 (entry x)) :
      R.path k 0 x t ∈ N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e) := by
    right
    simpa only [e, next_previous] using hin t ht
  have hc := hevolution e 0 hzero (entry x) hen (R.path k 0 x) hpath'
    hcontained (entry x) ⟨hen.le, le_rfl⟩
  rw [hinv] at hc
  have htarget : ((0 : Parameters s), R.path k 0 x (entry x)) ∈ (tube e).target :=
    hbase ⟨hzero, hcontained (entry x) ⟨hen.le, le_rfl⟩⟩
  have hsource' := (tube e).map_target htarget
  rw [hsource] at hsource'
  have hentrybound : entry x < hi e := by
    have hc' : ((tube e).symm (0, R.path k 0 x (entry x))).2.1 = entry x := by
      simpa only [zero_add] using hc.1
    have hbound := hsource'.2.1.2
    rwa [hc'] at hbound
  exact ⟨⟨hen.le, hentrybound.le⟩, ⟨ha.1, ha.2.le⟩, hpath', hstart, hentry⟩

end Hilbert16.HostCyclicPassage
