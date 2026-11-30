/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import LeanPool.Hilbert16.Analysis.ODE.TubeCoordinates

/-! # The nominal outgoing arc in the supplied regular tube

Source: §2.4, lines 269–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The outgoing face center has negative tube time and transverse coordinate zero.
The entire tube segment from that center to the section lies in the support interior.

Source: §2.4, lines 269–280, regular transport along the original oriented edge.
Proof: Apply the positive scalar edge speed and regular-arc clock to the exact source
field. The strictly increasing clock puts the outgoing cut before the section. Along
this compact orbit segment the supplied tube inverse has time derivative one and
transverse derivative zero. Its endpoint coordinates are (0,0) by the section slice
identity, so its initial coordinates are (a,0), with a strictly negative. Every time
between a and zero corresponds to an intermediate point of the same oriented edge,
which belongs to the outgoing support interior by the geometry's margin hypothesis.
-/
theorem nominalOutgoingTube {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) :
    ∃ a : ℝ, a < 0 ∧
      (G.tube k).symm (0, G.H k 0 (0, G.v k)) = (0, (a, 0)) ∧
      ∀ t ∈ Icc a 0,
        (0, (t, (0 : ℝ))) ∈ (G.tube k).source ∧
        (G.tube k (0, (t, 0))).2 ∈ interior (G.K.outgoing k) := by
  obtain ⟨v, Uc, Ua, hUc, hUa, hcU, haU, hc, ha, hv0, hv1, hvpos, hfield⟩ :=
    hostEdgeSpeed d T hT.le 0 (by simpa [ratioRadius] using
      (half_pos (d.ratio_pos (last s)))) k
  obtain ⟨_, _, _, θ, _, hθmono, hθrange, _, _, _, _, hode, _⟩ :=
    regularArcOrbit (d.labeling.geometry.edge k) v
      (InvariantSaddles.pairValue (polynomialField d T 0 0)) Uc Ua hUc hUa hcU haU
      hc ha (d.labeling.geometry.edge_injective k) (d.labeling.geometry.edge_regular k)
      hv0 hv1 hvpos hfield
  have hcut := G.D.outgoingCut_mem k
  have hsection := G.D.sectionPosition_mem k
  obtain ⟨ta, hta⟩ := (hθrange ▸ (show G.D.outgoingCut k ∈ Ioo (0 : ℝ) 1 from
    ⟨hcut.1, hcut.2.trans hsection.2⟩) : G.D.outgoingCut k ∈ range θ)
  obtain ⟨tb, htb⟩ := (hθrange ▸ hsection : G.D.sectionPosition k ∈ range θ)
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
      path t ∈ interior (G.K.outgoing k) := by
    apply G.outgoing_interior k (θ t)
    exact ⟨by simpa [hta] using hθmono.monotone ht.1,
      by simpa [htb] using hθmono.monotone ht.2⟩
  obtain ⟨hl, hh, hw, hsource, _, hinv, hparam, hback, hbase, hstart, htube⟩ := G.tubes k
  have hcontained (t : ℝ) (ht : t ∈ Icc ta tb) :
      ((0 : Parameters s), path t) ∈ (G.tube k).target :=
    hbase _ (Or.inl (interior_subset (hinterior t ht)))
  have hclock := (G.tube k).tubeCoordinates_integralCurve G.D.parameters
    (Ioo (G.lo k) (G.hi k)) (Ioo (-G.width k) (G.width k)) isOpen_Ioo
    hsource hparam (hinv.differentiableOn (by simp)) (parameterField d T)
    htube 0 (Icc ta tb) (convex_Icc _ _) path hpath hcontained
  have hzero : ((0 : Parameters s), (0, (0 : ℝ))) ∈ (G.tube k).source := by
    rw [hsource]
    exact ⟨G.zero_mem, ⟨hl, hh⟩, ⟨neg_neg_of_pos hw, hw⟩⟩
  have hend : G.tube k (0, (0, 0)) = (0, path tb) := by
    apply Prod.ext
    · exact hparam _ hzero
    · rw [hstart 0 G.zero_mem 0 ⟨neg_neg_of_pos hw, hw⟩, G.D.section_origin]
      simp [path, HostSectionGaps.edgePoint, E, htb]
  have hinvend : (G.tube k).symm (0, path tb) = (0, (0, 0)) := by
    rw [← hend]
    exact (G.tube k).left_inv hzero
  have hinvtime (t : ℝ) (ht : t ∈ Icc ta tb) :
      (G.tube k).symm (0, path t) = (0, (t - tb, 0)) := by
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
  · have hface := (G.charts k).2.2.2.2.2.2.2.2.2.2.1
    have hpa : path ta = G.H k 0 (0, G.v k) := by
      rw [hface]
      simp [path, HostSectionGaps.edgePoint, E, hta]
    rw [← hpa]
    exact hinvtime ta ⟨le_rfl, hab.le⟩
  · intro t ht
    have hm : t + tb ∈ Icc ta tb := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have he : (G.tube k).symm (0, path (t + tb)) = (0, (t, 0)) := by
      simpa only [add_sub_cancel_right] using hinvtime (t + tb) hm
    constructor
    · rw [← he]
      exact (G.tube k).map_target (hcontained (t + tb) hm)
    · rw [← he, (G.tube k).right_inv (hcontained (t + tb) hm)]
      exact hinterior (t + tb) hm

end Hilbert16.HostCyclicPassage
