/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! # The law and walk costs under a threshold increase -/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPLattice

private theorem measurable_bumpWeight (v : ℝ≥0) : Measurable (bumpWeight v) := by
  refine measurable_id.add (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_Ici

theorem measurable_bumpConfig (v : ℝ≥0) : Measurable (bumpConfig v) :=
  measurable_pi_iff.mpr fun e => (measurable_bumpWeight v).comp (measurable_pi_apply e)

/-- The increased weights are i.i.d. with the pushed law. -/
theorem isIIDWeights_map_bumpConfig {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (v : ℝ≥0) :
    IsIIDWeights (P.map (bumpConfig v)) (F.map (bumpWeight v)) := by
  rw [IsIIDWeights.eq_infinitePi hP]
  have hmap : (Measure.infinitePi (fun _ : Edge 1 => F)).map (bumpConfig v) =
      Measure.infinitePi (fun _ : Edge 1 => F.map (bumpWeight v)) :=
    Measure.infinitePi_map_pi (fun _ : Edge 1 => F) (fun _ => measurable_bumpWeight v)
  rw [hmap]
  exact isIIDWeights_infinitePi _

private theorem le_bumpWeight (v x : ℝ≥0) : x ≤ bumpWeight v x :=
  le_add_of_nonneg_right zero_le

private theorem bumpWeight_le_add_one (v x : ℝ≥0) : bumpWeight v x ≤ x + 1 := by
  unfold bumpWeight
  gcongr
  split <;> simp

theorem exists_integrable_exp_map_bumpWeight {F : Measure ℝ≥0}
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (v : ℝ≥0) :
    ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) (F.map (bumpWeight v)) := by
  obtain ⟨b, hb, h⟩ := hexp
  have hm : Measurable (fun x : ℝ≥0 => Real.exp (b * x)) :=
    (measurable_coe_nnreal_real.const_mul b).exp
  refine ⟨b, hb, (integrable_map_measure hm.aestronglyMeasurable
    (measurable_bumpWeight v).aemeasurable).mpr ?_⟩
  refine (h.const_mul (Real.exp b)).mono'
    (hm.comp (measurable_bumpWeight v)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle : (bumpWeight v x : ℝ) ≤ (x : ℝ) + 1 := by
    exact_mod_cast bumpWeight_le_add_one v x
  linarith only [mul_le_mul_of_nonneg_left hle hb.le]

/-- (W) passes to the increased law ("Both laws obey (ordinary)", corridors.tex l.146). -/
theorem assumptionW_map_bumpWeight {F : Measure ℝ≥0}
    (hW : AssumptionW 1 F) (v : ℝ≥0) : AssumptionW 1 (F.map (bumpWeight v)) := by
  refine ⟨exists_integrable_exp_map_bumpWeight hW.1 v, ?_⟩
  rw [Measure.map_apply (measurable_bumpWeight v) (measurableSet_singleton _)]
  refine (measure_mono ?_).trans_lt hW.2
  intro x hx
  have h : bumpWeight v x = 0 := hx
  exact (le_bumpWeight v x).trans_eq h |>.antisymm zero_le

theorem walkCost_bumpConfig (v : ℝ≥0) (ω : Config 1) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) :
    (walkCost (bumpConfig v ω) γ : ℝ) = walkCost ω γ + heavyCount v ω γ := by
  induction γ with
  | nil => simp [walkCost, heavyCount]
  | @cons u w y h γ ih =>
    let e : Edge 1 := ⟨s(u, w), h⟩
    let d : (latticeGraph 1).Dart := ⟨(u, w), h⟩
    let keep (t : (latticeGraph 1).Dart) := decide (v ≤ ω ⟨t.edge, t.edge_mem⟩)
    have hcount : heavyCount v ω (γ.cons h) =
        heavyCount v ω γ + (if v ≤ ω e then 1 else 0) := by
      change ((d :: γ.darts).filter keep).length = (γ.darts.filter keep).length + _
      rw [List.filter_cons]
      change (if decide (v ≤ ω e) = true then d :: γ.darts.filter keep
        else γ.darts.filter keep).length = _
      by_cases hv : v ≤ ω e
      · simp only [hv, decide_true, ite_true, List.length_cons]
      · simp only [hv, decide_false, Bool.false_eq_true, ite_false, add_zero]
    rw [walkCost_cons, walkCost_cons, NNReal.coe_add, ih, NNReal.coe_add, hcount]
    change (bumpWeight v (ω e) : ℝ) + _ = (ω e : ℝ) + _ + _
    by_cases hv : v ≤ ω e
    · simp only [bumpWeight, hv, ite_true, NNReal.coe_add, NNReal.coe_one, Nat.cast_add,
      Nat.cast_one]
      ring
    · simp only [bumpWeight, hv, ite_false, add_zero, add_assoc]

theorem passageTime_le_passageTime_bumpConfig (v : ℝ≥0) (ω : Config 1) (x y : Vertex 1) :
    passageTime ω x y ≤ passageTime (bumpConfig v ω) x y := by
  have : Nonempty ((latticeGraph 1).Walk x y) := by
    obtain ⟨p, -, -⟩ := exists_isPath_length_eq_l1Dist x y
    exact ⟨p⟩
  unfold passageTime at ⊢
  refine le_ciInf fun γ => ?_
  refine (passageTime_le_walkCost ω γ).trans ?_
  apply NNReal.coe_le_coe.mp
  rw [walkCost_bumpConfig]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- "Testing an old geodesic in the increased weights shows that it has at least `T⁺ − T` edges
above or at the threshold" (corridors.tex l.146, lattice.tex l.141). -/
theorem passageTime_bumpConfig_le_add_heavyCount (v : ℝ≥0) (ω : Config 1) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) (hγ : walkCost ω γ = passageTime ω x y) :
    (passageTime (bumpConfig v ω) x y : ℝ) ≤ passageTime ω x y + heavyCount v ω γ := by
  rw [← hγ, ← walkCost_bumpConfig]
  exact NNReal.coe_le_coe.mpr (passageTime_le_walkCost (bumpConfig v ω) γ)

end FPPLattice
