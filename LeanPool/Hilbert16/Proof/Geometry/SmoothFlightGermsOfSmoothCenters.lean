/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.FlightExtensionOfSmoothCenters
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFiberImageOpen
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-! # Smooth Flight Germs Of Smooth Centers -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

private theorem sector_graph_open {s : ℕ} {P : Set (Parameters s)} (hP : IsOpen P) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (H : Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (S : Parameters s → Set Plane)
    (hsource : ∀ p ∈ P, Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v) ⊆ (H p).source)
    (hS : ∀ p ∈ P, S p = H p '' (Ioo (0 : ℝ) (2 * u) ×ˢ Ioo (0 : ℝ) (2 * v)))
    (hH : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hI : ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H z.1).symm z.2)
      {z | z.1 ∈ P ∧ z.2 ∈ H z.1 '' (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))}) :
    IsOpen {q : Parameters s × Plane | q.1 ∈ P ∧ q.2 ∈ S q.1} := by
  let box : Set (ℝ × ℝ) := Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)
  let quadrant : Set (ℝ × ℝ) := Ioo (0 : ℝ) (2 * u) ×ˢ Ioo (0 : ℝ) (2 * v)
  have hqbox : quadrant ⊆ box := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have himage : IsOpen {q : Parameters s × Plane | q.1 ∈ P ∧ q.2 ∈ H q.1 '' quadrant} := by
    apply smoothFiberImageOpen P quadrant hP (isOpen_Ioo.prod isOpen_Ioo)
      H (fun p hp ↦ hqbox.trans (hsource p hp)) (hH.mono (prod_mono Subset.rfl hqbox))
    intro p hp
    exact hI.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun q hq ↦ ⟨hp, image_mono hqbox hq⟩)
  convert himage using 1
  ext q
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨hp, hS q.1 hp ▸ hq⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hp, (hS q.1 hp).symm ▸ hq⟩

/-- Smooth supplied centers give smooth flight germs with the same moving middle sector.
Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SmoothFlightGermsOfSmoothCenters.
Apply flightExtensionOfSmoothCenters using the supplied center regularity. The smooth
fiber chart and its smooth inverse make the moving quadrant image open. Compactness
of the reference middle leg retains it in that image on a parameter/input neighborhood.
Restrict to keep the exit before the selected duration. Composing the jointly smooth
solution with normalized incoming/outgoing time gives the two continuity clauses.
Every endpoint uses the original centered section and every reference leg is retained. -/
theorem smoothFlightGermsOfSmoothCenters {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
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
    (hcenters : ∀ k, ContDiffOn ℝ ∞ (fun p ↦ HostSectionGaps.movingCenter D p k)
      D.parameters)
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
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 0 ≠ 0)) :
    ∀ k, ∀ z ∈ R.domain k,
      ∃ (U : Set (Parameters s × ℝ)) (f g : Parameters s × ℝ → ℝ)
        (c : (Parameters s × ℝ) → ℝ → Plane) (entry exit : ℝ),
        IsOpen U ∧ z ∈ U ∧ U ⊆ R.domain k ∧
        ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          ContinuousAt (fun q : (Parameters s × ℝ) × ℝ ↦ c q.1 (q.2 * entry)) (z, t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          ContinuousAt (fun q : (Parameters s × ℝ) × ℝ ↦
            c q.1 (exit + q.2 * (g q.1 - exit))) (z, t)) ∧
        (∀ t ∈ Icc 0 entry, c z t ∈ N.incoming k) ∧
        (∀ t ∈ Icc exit (g z), c z t ∈ N.outgoing k) ∧
        ∀ w ∈ U,
          w.1 ∈ D.parameters ∧
          0 < w.2 ∧ w.2 ∈ HostSectionGaps.centeredInterval D w.1 (previous k) ∧
          f w ∈ HostSectionGaps.centeredInterval D w.1 k ∧
          0 < g w ∧
          IsIntegralCurveOn (c w) (fun _ ↦ parameterField d T w.1) (Icc 0 (g w)) ∧
          c w 0 = HostSectionGaps.centeredParametrization D w.1 (previous k) w.2 ∧
          c w (g w) = HostSectionGaps.centeredParametrization D w.1 k (f w) ∧
          0 < entry ∧ entry < exit ∧ exit < g w ∧
          ∀ t ∈ Icc entry exit, c w t ∈ N.sector w.1 k := by
  intro k z hz
  obtain ⟨U, f, g, c, J, hU, hzU, hUR, hf, hg, hJ, hc, hgbase, href, hflight⟩ :=
    flightExtensionOfSmoothCenters D N R hcenters hsections k z hz
  have hdomain := hgeom.2.2.2.2.2.1 k
  have hzD : z ∈ D.parameters ×ˢ Ioo (0 : ℝ) ε := hdomain ▸ hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcharts, hpaths, _⟩ := hgeom
  obtain ⟨entry, exit, a, b, hentry, horder, hexit, _, _, _, _, hin, hmid, hout⟩ :=
    hpaths k z.1 hzD.1 z.2 hzD.2
  obtain ⟨hu, hv, _, hchart, hH, hI, _⟩ := hcharts k
  have hsector : IsOpen {q : Parameters s × Plane |
      q.1 ∈ D.parameters ∧ q.2 ∈ N.sector q.1 k} :=
    sector_graph_open (D.localData k).parameters_open hu hv (H k) (fun p ↦ N.sector p k)
      (fun p hp ↦ (hchart p hp).1) (fun p hp ↦ (hchart p hp).2.2.2) hH hI
  have hstrip : Icc 0 (g z) ⊆ J := (hflight z hzU).1
  have hexitg : exit < g z := hgbase ▸ hexit
  have hbase (t : ℝ) (ht : t ∈ Icc entry exit) :
      (z.1, c z t) ∈ {q : Parameters s × Plane |
        q.1 ∈ D.parameters ∧ q.2 ∈ N.sector q.1 k} := by
    refine ⟨hzD.1, ?_⟩
    rw [href t ⟨hentry.le.trans ht.1, ht.2.trans hexit.le⟩,
      (hchart z.1 hzD.1).2.2.2]
    apply image_mono _ (hmid t ht)
    intro q hq
    exact ⟨⟨hq.1.1, hq.1.2.trans_lt (by linarith)⟩,
      ⟨hq.2.1, hq.2.2.trans_lt (by linarith)⟩⟩
  have hcompact : {q : (Parameters s × ℝ) × ℝ |
      q.1.1 ∈ D.parameters ∧ c q.1 q.2 ∈ N.sector q.1.1 k} ∈
      nhds z ×ˢ nhdsSet (Icc entry exit) := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t ht
    rw [← nhds_prod_eq]
    have htJ := hstrip ⟨hentry.le.trans ht.1, ht.2.trans hexitg.le⟩
    have hct : ContinuousAt (fun q : (Parameters s × ℝ) × ℝ ↦ c q.1 q.2) (z, t) :=
      hc.continuousOn.continuousAt ((hU.prod hJ).mem_nhds ⟨hzU, htJ⟩)
    exact (continuousAt_fst.fst.prodMk hct).preimage_mem_nhds
      (hsector.mem_nhds (hbase t ht))
  obtain ⟨W, hW, K, hK, hWK⟩ := Filter.mem_prod_iff.mp hcompact
  obtain ⟨V, hVW, hV, hzV⟩ := mem_nhds_iff.mp hW
  have hlate : {w | exit < g w} ∈ nhds z :=
    (hg.continuousOn.continuousAt (hU.mem_nhds hzU)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hexitg)
  obtain ⟨L, hLlate, hL, hzL⟩ := mem_nhds_iff.mp hlate
  let O := U ∩ V ∩ L
  have hO : IsOpen O := (hU.inter hV).inter hL
  have hzO : z ∈ O := ⟨⟨hzU, hzV⟩, hzL⟩
  have hOU : O ⊆ U := fun _ hw ↦ hw.1.1
  have hgc : ContinuousAt g z := hg.continuousOn.continuousAt (hU.mem_nhds hzU)
  refine ⟨O, f, g, c, entry, exit, hO, hzO, hOU.trans hUR,
    hf.mono hOU, hg.mono hOU, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have htime : t * entry ∈ Icc 0 (g z) := by
      constructor <;> nlinarith [ht.1, ht.2]
    exact (hc.continuousOn.continuousAt ((hU.prod hJ).mem_nhds
      ⟨hzU, hstrip htime⟩)).comp
        (continuousAt_fst.prodMk (continuousAt_snd.mul_const entry))
  · intro t ht
    have htime : exit + t * (g z - exit) ∈ Icc 0 (g z) := by
      constructor <;> nlinarith [ht.1, ht.2]
    exact (hc.continuousOn.continuousAt ((hU.prod hJ).mem_nhds
      ⟨hzU, hstrip htime⟩)).comp
        (continuousAt_fst.prodMk (continuousAt_const.add
          (continuousAt_snd.mul ((hgc.comp continuousAt_fst).sub continuousAt_const))))
  · intro t ht
    rw [href t ⟨ht.1, ht.2.trans (horder.trans hexit).le⟩]
    exact hin t ht
  · intro t ht
    have ht' : t ∈ Icc exit (R.flight k z.1 z.2) := hgbase ▸ ht
    rw [href t ⟨(hentry.trans horder).le.trans ht.1, ht'.2⟩]
    exact hout t ht'
  · intro w hw
    obtain ⟨_, hp, hx, hxI, hfI, hgpos, hode, hstart, hend⟩ := hflight w (hOU hw)
    refine ⟨hp, hx, hxI, hfI, hgpos, hode, hstart, hend, hentry, horder,
      hLlate hw.2, ?_⟩
    intro t ht
    exact (hWK (a := (w, t)) ⟨hVW hw.1.2, subset_of_mem_nhdsSet hK ht⟩).2

end Hilbert16.HostCyclicPassage
