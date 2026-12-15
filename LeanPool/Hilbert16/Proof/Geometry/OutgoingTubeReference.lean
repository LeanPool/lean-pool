/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import LeanPool.Hilbert16.Analysis.ODE.TubeCoordinates

/-! # The original outgoing reference arc in its supplied tube
Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The outgoing cut has negative tube time and zero transverse coordinate, and
its closed tube segment to the section stays in the original open outgoing support.

Source: manuscript §2.4, lines 269–280. DAG: G11_OutgoingTubeReference.
Proof: parameterize the source edge using its positive scalar speed. The monotone
clock places the outgoing cut before the section. The tube inverse has unit time
speed and constant transverse coordinate along this compact reference arc. Its
section endpoint has coordinates (0,0); subtracting the endpoint time gives the
claimed coordinates. Every intermediate point is on the prescribed reference arc,
so Neighborhoods.outgoing_reference gives the asserted support containment. -/
theorem outgoingTubeReference {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (k : Edge s)
    (tube : OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : ℝ)
    (htube : lo < 0 ∧ 0 < hi ∧ 0 < width ∧
        (tube).source =
          D.parameters ×ˢ (Ioo (lo) (hi) ×ˢ Ioo (-width) (width)) ∧
        ContDiffOn ℝ ∞ (tube) (tube).source ∧
        ContDiffOn ℝ ∞ (tube).symm (tube).target ∧
        (∀ z ∈ (tube).source, (tube z).1 = z.1) ∧
        (∀ z ∈ (tube).target, ((tube).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing k ∪ N.incoming (ChebyshevGeometry.next k)) ⊆
          (tube).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width) (width),
          (tube (p, (0, r))).2 = (D.localData k).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo) (hi),
          ∀ r ∈ Ioo (-width) (width),
            HasDerivAt (fun a ↦ (tube (p, (a, r))).2)
              (parameterField d T p (tube (p, (t, r))).2) t))
    : ∃ a : ℝ, a < 0 ∧
      tube.symm (0, HostSectionGaps.edgePoint d k (D.outgoingCut k)) = (0, (a, 0)) ∧
      ∀ t ∈ Icc a 0,
        (0, (t, (0 : ℝ))) ∈ tube.source ∧
        (tube (0, (t, 0))).2 ∈ N.outgoing k := by
  obtain ⟨v, Uc, Ua, hUc, hUa, hcU, haU, hc, ha, hv0, hv1, hvpos, hfield⟩ :=
    hostEdgeSpeed d T hT.le 0 (by simpa [ratioRadius] using
      (half_pos (d.ratio_pos (last s)))) k
  obtain ⟨_, _, _, θ, _, hθmono, hθrange, _, _, _, _, hode, _⟩ :=
    regularArcOrbit (d.labeling.geometry.edge k) v
      (InvariantSaddles.pairValue (polynomialField d T 0 0)) Uc Ua hUc hUa hcU haU
      hc ha (d.labeling.geometry.edge_injective k) (d.labeling.geometry.edge_regular k)
      hv0 hv1 hvpos hfield
  have hcut := D.outgoingCut_mem k
  have hsection := D.sectionPosition_mem k
  obtain ⟨ta, hta⟩ := (hθrange ▸ (show D.outgoingCut k ∈ Ioo (0 : ℝ) 1 from
    ⟨hcut.1, hcut.2.trans hsection.2⟩) : D.outgoingCut k ∈ range θ)
  obtain ⟨tb, htb⟩ := (hθrange ▸ hsection : D.sectionPosition k ∈ range θ)
  have hab : ta < tb := (hθmono.lt_iff_lt).mp (by simpa [hta, htb] using hcut.2)
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let path : ℝ → Plane := fun t ↦ E.symm (d.labeling.geometry.edge k (θ t))
  have hpath : IsIntegralCurveOn path (fun _ ↦ parameterField d T 0) (Icc ta tb) := by
    intro t _
    have hh := E.symm.hasFDerivAt.comp_hasDerivAt t (hode t)
    have hv : parameterField d T 0 (path t) = E.symm
        (InvariantSaddles.pairValue (polynomialField d T 0 0)
          (d.labeling.geometry.edge k (θ t))) := by
      funext i
      fin_cases i <;> rfl
    change HasDerivWithinAt path (parameterField d T 0 (path t)) (Icc ta tb) t
    rw [hv]
    exact hh.hasDerivWithinAt
  have hinterior (t : ℝ) (ht : t ∈ Icc ta tb) :
      path t ∈ N.outgoing k := by
    apply N.outgoing_reference k (θ t)
    exact ⟨by simpa [hta] using hθmono.monotone ht.1,
      by simpa [htb] using hθmono.monotone ht.2⟩
  obtain ⟨hl, hh, hw, hsource, _, hinv, hparam, hback, hbase, hstart, htube⟩ := htube
  have hcontained (t : ℝ) (ht : t ∈ Icc ta tb) :
      ((0 : Parameters s), path t) ∈ tube.target :=
    hbase ⟨(D.localData k).zero_mem, Or.inl (hinterior t ht)⟩
  have hclock := tube.tubeCoordinates_integralCurve D.parameters
    (Ioo (lo) (hi)) (Ioo (-width) (width)) isOpen_Ioo
    hsource hparam (hinv.differentiableOn (by simp)) (parameterField d T)
    htube 0 (Icc ta tb) (convex_Icc _ _) path hpath hcontained
  have hzero : ((0 : Parameters s), (0, (0 : ℝ))) ∈ tube.source := by
    rw [hsource]
    exact ⟨(D.localData k).zero_mem, ⟨hl, hh⟩, ⟨neg_neg_of_pos hw, hw⟩⟩
  have hend : tube (0, (0, 0)) = (0, path tb) := by
    apply Prod.ext
    · exact hparam _ hzero
    · rw [hstart 0 (D.localData k).zero_mem 0 ⟨neg_neg_of_pos hw, hw⟩, D.section_origin]
      simp [path, HostSectionGaps.edgePoint, E, htb]
  have hinvend : tube.symm (0, path tb) = (0, (0, 0)) := by
    rw [← hend]
    exact tube.left_inv hzero
  have hinvtime (t : ℝ) (ht : t ∈ Icc ta tb) :
      tube.symm (0, path t) = (0, (t - tb, 0)) := by
    have hc := hclock t ht tb ⟨hab.le, le_rfl⟩
    rw [hinvend] at hc
    apply Prod.ext
    · exact hback _ (hcontained t ht)
    · apply Prod.ext
      · have he := congrArg Prod.fst hc
        dsimp at he ⊢
        linarith
      · exact (congrArg Prod.snd hc).symm
  refine ⟨ta - tb, sub_neg.mpr hab, ?_, ?_⟩
  · have hpa : path ta = HostSectionGaps.edgePoint d k (D.outgoingCut k) := by
      simp [path, HostSectionGaps.edgePoint, E, hta]
    rw [← hpa]
    exact hinvtime ta ⟨le_rfl, hab.le⟩
  · intro t ht
    have hm : t + tb ∈ Icc ta tb := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have he : tube.symm (0, path (t + tb)) = (0, (t, 0)) := by
      simpa only [add_sub_cancel_right] using hinvtime (t + tb) hm
    constructor
    · rw [← he]
      exact tube.map_target (hcontained (t + tb) hm)
    · rw [← he, tube.right_inv (hcontained (t + tb) hm)]
      exact hinterior (t + tb) hm

end Hilbert16.HostCyclicPassage
