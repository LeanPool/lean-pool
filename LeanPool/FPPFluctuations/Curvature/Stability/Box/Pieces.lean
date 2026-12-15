/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Confined piece crossings, their positive association, and composition of their walks. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal

/-- The rounded site of the reference line at a cut column. -/
noncomputable def boxAnchor (t h : ℝ) (a : ℤ) : Vertex 1 := vtx a (round (t * a + h))

theorem boxAnchor_offset (t h : ℝ) (a : ℤ) : |lineOffset t h (boxAnchor t h a)| ≤ 1 / 2 := by
  change |((round (t * a + h) : ℤ) : ℝ) - h - t * a| ≤ 1 / 2
  rw [show ((round (t * a + h) : ℤ) : ℝ) - h - t * a =
    ((round (t * a + h) : ℤ) : ℝ) - (t * a + h) by ring, abs_sub_comm]
  exact abs_sub_round _

/-- All indicated endpoint pairs have a strip walk obeying a transverse and a cost bound. -/
def boxPieceEvent (μ : PtNorm 1) (t h : ℝ) (a b : ℤ) (width budget : ℝ)
    (pairs : Vertex 1 → Vertex 1 → Prop) : Set (Config 1) :=
  {ω | ∀ x y, pairs x y →
    ∃ π : (latticeGraph 1).Walk x y, IsStripWalk a b π ∧
      (∀ z ∈ π.support, |lineOffset t h z| ≤ width) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ budget}

theorem boxPieceEvent_measurable (μ : PtNorm 1) (t h : ℝ) (a b : ℤ) (width budget : ℝ)
    (pairs : Vertex 1 → Vertex 1 → Prop) :
    MeasurableSet (boxPieceEvent μ t h a b width budget pairs) := by
  simp only [boxPieceEvent, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun π => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.const _).inter
    (measurableSet_le ((Infra.FPP.measurable_walkCost_real π).sub_const _) measurable_const))

theorem boxPieceEvent_isLowerSet (μ : PtNorm 1) (t h : ℝ) (a b : ℤ) (width budget : ℝ)
    (pairs : Vertex 1 → Vertex 1 → Prop) :
    IsLowerSet (boxPieceEvent μ t h a b width budget pairs) := by
  intro ω' ω hle hω' x y hxy
  obtain ⟨π, hπ, hwidth, hbudget⟩ := hω' x y hxy
  refine ⟨π, hπ, hwidth, le_trans ?_ hbudget⟩
  exact sub_le_sub_right (NNReal.coe_le_coe.mpr (walkCost_mono hle π)) _

theorem box_strip_support {a b : ℤ} {x y : Vertex 1} {π : (latticeGraph 1).Walk x y}
    (hπ : IsStripWalk a b π) (hx : InStrip a b x) : ∀ z ∈ π.support, InStrip a b z := by
  induction π with
  | nil => simpa
  | @cons u v _ huv p ih =>
    have hd := hπ ⟨(u, v), huv⟩ (by rw [Walk.darts_cons]; exact List.mem_cons_self)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · apply ih (fun d hd' => hπ d (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ hd'))
        (hd.1 v (Sym2.mem_mk_right _ _)) z hz

theorem box_exists_walk_of_stripTime_lt (μ : PtNorm 1) (t : ℝ) {a b : ℤ} {x y : Vertex 1}
    (ω : Config 1) {budget : ℝ} (hfin : stripTime a b ω x y ≠ ⊤)
    (hcost : (stripTime a b ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) <
      budget) :
    ∃ π : (latticeGraph 1).Walk x y, IsStripWalk a b π ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π < budget := by
  let L := tangentLine μ t (deriv (slopeCost μ) t) (y - x)
  have hc : (stripTime a b ω x y).toReal < budget + L := (sub_lt_iff_lt_add).mp hcost
  have hp := ENNReal.toReal_nonneg.trans_lt hc
  have hh : stripTime a b ω x y < ENNReal.ofReal (budget + L) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr hc
  unfold stripTime at hh
  simp only [iInf_lt_iff] at hh
  obtain ⟨π, hπ, hπcost⟩ := hh
  rw [← ENNReal.ofReal_coe_nnreal] at hπcost
  exact ⟨π, hπ, sub_lt_iff_lt_add.mpr ((ENNReal.ofReal_lt_ofReal_iff hp).mp hπcost)⟩

theorem box_measure_subtract (P : Measure (Config 1)) (A B G : Set (Config 1))
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hA : ENNReal.ofReal (c + δ) ≤ P A)
    (hB : P B ≤ ENNReal.ofReal δ) (hsub : A \ B ⊆ G) :
    ENNReal.ofReal c ≤ P G := by
  have hcover : P A ≤ P (A \ B) + P B :=
    tsub_le_iff_right.mp (le_measure_sdiff (μ := P))
  have hmass := (hA.trans hcover).trans (add_le_add (measure_mono hsub) hB)
  rw [ENNReal.ofReal_add hc hδ] at hmass
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hmass

/-- Concatenation preserves the transverse bound and adds the reduced costs. -/
theorem box_append_walk (μ : PtNorm 1) (t h : ℝ) (ω : Config 1)
    {a b : ℤ} {width q r : ℝ} {x y z : Vertex 1}
    {π : (latticeGraph 1).Walk x y} {σ : (latticeGraph 1).Walk y z}
    (hπ : IsStripWalk a b π) (hσ : IsStripWalk a b σ)
    (hwπ : ∀ u ∈ π.support, |lineOffset t h u| ≤ width)
    (hwσ : ∀ u ∈ σ.support, |lineOffset t h u| ≤ width)
    (hcπ : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ q)
    (hcσ : reducedCost μ t (deriv (slopeCost μ) t) ω σ ≤ r) :
    IsStripWalk a b (π.append σ) ∧
      (∀ u ∈ (π.append σ).support, |lineOffset t h u| ≤ width) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω (π.append σ) ≤ q + r := by
  refine ⟨hπ.append hσ, ?_, ?_⟩
  · intro u hu
    rcases (Walk.mem_support_append_iff π σ).mp hu with hu | hu
    · exact hwπ u hu
    · exact hwσ u hu
  · rw [reducedCost_append]
    exact add_le_add hcπ hcσ

/-- Positive association of a finite sequence of lower events. -/
theorem box_measure_prefix {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (E : ℕ → Set (Config 1)) (p : ℝ≥0∞) (k : ℕ)
    (hm : ∀ i < k, MeasurableSet (E i)) (hl : ∀ i < k, IsLowerSet (E i))
    (hp : ∀ i < k, p ≤ P (E i)) :
    MeasurableSet (⋂ i < k, E i) ∧ IsLowerSet (⋂ i < k, E i) ∧
      p ^ k ≤ P (⋂ i < k, E i) := by
  induction k with
  | zero => simp [isLowerSet_univ]
  | succ k ih =>
    have hsplit : (⋂ i < k + 1, E i) = (⋂ i < k, E i) ∩ E k := by
      ext ω
      simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩,
        fun ⟨h, hk⟩ i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h i)
          (fun he => he ▸ hk)⟩
    rw [hsplit, pow_succ]
    obtain ⟨hAm, hAl, hAp⟩ := ih (fun i hi => hm i (by omega))
      (fun i hi => hl i (by omega)) (fun i hi => hp i (by omega))
    have hkm := hm k (Nat.lt_succ_self _)
    have hkl := hl k (Nat.lt_succ_self _)
    exact ⟨hAm.inter hkm, hAl.inter hkl,
      (mul_le_mul' hAp (hp k (Nat.lt_succ_self _))).trans
        (measure_mul_measure_le_measure_inter_of_isLowerSet hP hAl hkl hAm hkm)⟩

end FPPCurvature
