/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api

/-! Confined layered pieces and their concatenation between cuts. -/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A layered piece between specified cuts with a common transverse bound and a cost budget. -/
def LayeredBoxPiece (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (i j : ℤ)
    (width budget : ℝ) (ω : Config 1) (x y : Vertex 1) : Prop :=
  ∃ π : (latticeGraph 1).Walk x y, IsLayeredWalk L i j π ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ budget ∧
    ∀ z ∈ π.support, |lineOffset t h z| ≤ width

/-- All indicated endpoint pairs have a layered piece obeying the bounds. -/
def layeredBoxPieceEvent (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (i j : ℤ)
    (width budget : ℝ) (pairs : Vertex 1 → Vertex 1 → Prop) : Set (Config 1) :=
  {ω | ∀ x y, pairs x y → LayeredBoxPiece μ t h L i j width budget ω x y}

theorem layeredBoxPieceEvent_measurable (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (i j : ℤ)
    (width budget : ℝ) (pairs : Vertex 1 → Vertex 1 → Prop) :
    MeasurableSet (layeredBoxPieceEvent μ t h L i j width budget pairs) := by
  simp only [layeredBoxPieceEvent, LayeredBoxPiece, Set.ofPred_forall, Set.ofPred_exists,
    Set.ofPred_and]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun π => ?_
  exact (MeasurableSet.const _).inter
    ((measurableSet_le ((Infra.FPP.measurable_walkCost_real π).sub_const _) measurable_const).inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.const _))

theorem layeredBoxPieceEvent_isLowerSet (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (i j : ℤ)
    (width budget : ℝ) (pairs : Vertex 1 → Vertex 1 → Prop) :
    IsLowerSet (layeredBoxPieceEvent μ t h L i j width budget pairs) := by
  intro ω' ω hle hω' x y hxy
  obtain ⟨π, hπ, hc, hw⟩ := hω' x y hxy
  exact ⟨π, hπ, (sub_le_sub_right (NNReal.coe_le_coe.mpr (walkCost_mono hle π)) _).trans hc, hw⟩

theorem layeredBoxPiece_append {μ : PtNorm 1} {t h : ℝ} {L : ℕ} {i j k : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) {width cp cq : ℝ} {ω : Config 1} {x y z : Vertex 1}
    (hp : LayeredBoxPiece μ t h L i j width cp ω x y)
    (hq : LayeredBoxPiece μ t h L j k width cq ω y z) :
    LayeredBoxPiece μ t h L i k width (cp + cq) ω x z := by
  obtain ⟨p, hp, hpc, hpw⟩ := hp
  obtain ⟨q, hq, hqc, hqw⟩ := hq
  refine ⟨p.append q, hp.append hij hjk hq, ?_, ?_⟩
  · rw [reducedCost_append]
    exact add_le_add hpc hqc
  · intro z hz
    exact ((Walk.mem_support_append_iff _ _).mp hz).elim (hpw z) (hqw z)

theorem layeredBoxPiece_weaken {μ : PtNorm 1} {t h : ℝ} {L : ℕ} {i j : ℤ}
    {width width' cp cp' : ℝ} {ω : Config 1} {x y : Vertex 1}
    (hp : LayeredBoxPiece μ t h L i j width cp ω x y) (hw : width ≤ width') (hc : cp ≤ cp') :
    LayeredBoxPiece μ t h L i j width' cp' ω x y := by
  obtain ⟨π, hl, hπ, hwidth⟩ := hp
  exact ⟨π, hl, hπ.trans hc, fun z hz => (hwidth z hz).trans hw⟩

theorem layeredBox_strip_of_layered {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    {π : (latticeGraph 1).Walk u v} (hπ : IsLayeredWalk L i j π) :
    IsStripWalk (i * L) (j * L) π := by
  intro d hd
  let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
  obtain ⟨hvertical, hleft, hright⟩ := hπ.1 d hd
  change layerOf L e < j at hright
  have hedge : e ∈ stripEdgeSet (layerOf L e * L) ((layerOf L e + 1) * L) :=
    (inLayer_iff_mem_stripEdgeSet hL _ e).mp ⟨hvertical, rfl⟩
  have hLZ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨ha, hb⟩ := hedge.1 z hz
    exact ⟨(mul_le_mul_of_nonneg_right hleft hLZ).trans ha,
      hb.trans (mul_le_mul_of_nonneg_right (by omega) hLZ)⟩
  · rintro ⟨c, hc, he⟩
    have hu := he d.fst (Sym2.mem_mk_left _ _)
    have hv := he d.snd (Sym2.mem_mk_right _ _)
    change d.fst.1 = c at hu
    change d.snd.1 = c at hv
    apply hvertical
    change d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1
    rw [hu, hv, min_self]
    rcases (show c = i * (L : ℤ) ∨ c = j * (L : ℤ) by simpa using hc) with rfl | rfl
    · exact ⟨rfl, dvd_mul_left _ _⟩
    · exact ⟨rfl, dvd_mul_left _ _⟩

end FPPCurvature
