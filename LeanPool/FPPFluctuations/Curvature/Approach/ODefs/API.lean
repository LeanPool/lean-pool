/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounding estimates, cylinder containment, and measurability of the resampling tests. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem approach_abs_sub_mul_round_le (x w : ℝ) (hw : 0 < w) :
    |x - w * round (x / w)| ≤ w / 2 := by
  have heq : x - w * round (x / w) = w * (x / w - round (x / w)) := by
    rw [mul_sub, mul_comm w (x / w), div_mul_cancel₀ _ hw.ne']
  rw [heq, abs_mul, abs_of_pos hw, div_eq_mul_one_div w]
  exact mul_le_mul_of_nonneg_left (abs_sub_round _) hw.le

/-- (o:grid) (pl:4141): `|u − o₁| ≤ r/2`. -/
theorem abs_gridCut_sub_le (ρ : ℕ) (hρ : 1 ≤ ρ) (i : ℤ) :
    |((gridCut ρ i - i : ℤ) : ℝ)| ≤ (ρ : ℝ) / 2 := by
  simp only [gridCut, Int.cast_sub, Int.cast_mul, Int.cast_natCast, abs_sub_comm]
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast (Nat.succ_le_iff.mp hρ)
  exact approach_abs_sub_mul_round_le _ _ hρpos


/-- (o:grid) (pl:4141): `|P_z(o)| ≤ W_r` once `W_r ≥ 1`. -/
theorem abs_lineOffset_sub_gridHeight_le (μ : PtNorm 1) (t : ℝ) (L ρ : ℕ) (_hρ : 1 ≤ ρ) (i h : ℤ)
    (hW : 1 ≤ scaleW μ (ρ * L) t) :
    |lineOffset t 0 (cutSite L i h - cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h))| ≤
      scaleW μ (ρ * L) t := by
  let w : ℕ := max 1 ⌊scaleW μ (ρ * L) t⌋₊
  let x : ℝ := h + t * (((gridCut ρ i - i) * L : ℤ) : ℝ)
  have hwNat : 0 < w := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hw : (0 : ℝ) < w := by exact_mod_cast hwNat
  have hwW : (w : ℝ) ≤ scaleW μ (ρ * L) t := by
    dsimp only [w]
    rw [Nat.cast_max, Nat.cast_one, max_le_iff]
    exact ⟨hW, Nat.floor_le (zero_le_one.trans hW)⟩
  have hoffset :
      lineOffset t 0 (cutSite L i h - cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h)) =
        x - (gridHeight μ t L ρ i h : ℝ) := by
    change ((h - gridHeight μ t L ρ i h : ℤ) : ℝ) - 0 -
      t * ((i * L - gridCut ρ i * L : ℤ) : ℝ) = _
    simp only [x, Int.cast_sub, Int.cast_mul, sub_zero]
    ring
  have hheight : (gridHeight μ t L ρ i h : ℝ) = w * round (x / w) := by
    change (((w : ℤ) * round (x / w) : ℤ) : ℝ) = _
    rw [Int.cast_mul, Int.cast_natCast]
  rw [hoffset, hheight]
  exact (approach_abs_sub_mul_round_le x w hw).trans ((half_le_self hw.le).trans hwW)

private theorem approach_ms_all {ι : Sort*} [Countable ι] {P : ι → Config 1 → Prop}
    (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∀ i, P i ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem approach_ms_ex {ι : Sort*} [Countable ι] {P : ι → Config 1 → Prop}
    (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∃ i, P i ω} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem approach_ms_conj {P Q : Config 1 → Prop} (hp : MeasurableSet {ω | P ω})
    (hq : MeasurableSet {ω | Q ω}) : MeasurableSet {ω | P ω ∧ Q ω} :=
  hp.inter hq

private theorem approach_ms_implies {P Q : Config 1 → Prop} (hp : MeasurableSet {ω | P ω})
    (hq : MeasurableSet {ω | Q ω}) : MeasurableSet {ω | P ω → Q ω} := by
  classical
  rw [show {ω : Config 1 | P ω → Q ω} = {ω | P ω}ᶜ ∪ {ω | Q ω} by
    ext ω
    exact imp_iff_not_or]
  exact hp.compl.union hq

private theorem approach_measurable_crossingCost (μ : PtNorm 1) (t : ℝ) {u v : Vertex 1}
    (π : (latticeGraph 1).Walk u v) :
    Measurable fun ω => reducedCost μ t (deriv (slopeCost μ) t) ω π :=
  (measurable_walkCost π).coe_nnreal_real.sub_const _

private theorem approach_measurable_arrivalValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ : ℤ)
    (f : ℤ → EReal) (κ y₀ : ℤ) : Measurable fun ω => arrivalValue μ t L i₀ f κ ω y₀ := by
  unfold arrivalValue
  exact Measurable.iInf fun a => Measurable.iInf fun π => Measurable.iInf fun _ =>
    measurable_const.add (approach_measurable_crossingCost μ t π).coe_real_ereal

private theorem approach_measurable_continuationValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₁ : ℤ)
    (g : ℤ → EReal) (κ y₁ : ℤ) : Measurable fun ω => continuationValue μ t L i₁ g κ ω y₁ := by
  unfold continuationValue
  exact Measurable.iInf fun b => Measurable.iInf fun π => Measurable.iInf fun _ =>
    (approach_measurable_crossingCost μ t π).coe_real_ereal.add_const _

private theorem approach_measurable_pricedCrossing (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (i₀ i₁ : ℤ) (f g : ℤ → EReal) {κ₀ κ₁ y₀ y₁ : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L κ₀ y₀) (cutSite L κ₁ y₁)) :
    Measurable fun ω =>
      arrivalValue μ t L i₀ f κ₀ ω y₀ +
        ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) +
        continuationValue μ t L i₁ g κ₁ ω y₁ :=
  ((approach_measurable_arrivalValue ..).add
    (approach_measurable_crossingCost μ t π).coe_real_ereal).add
      (approach_measurable_continuationValue ..)

private theorem approach_measurable_crossingValue (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (i₀ i₁ : ℤ) (f g : ℤ → EReal) (ρ T : ℕ) (D : ℝ) (κ y : ℤ) :
    Measurable (crossingValue μ t L i₀ i₁ f g ρ T D κ y) := by
  unfold crossingValue
  exact Measurable.iInf fun y₀ => Measurable.iInf fun y₁ => Measurable.iInf fun π =>
    Measurable.iInf fun _ => approach_measurable_pricedCrossing μ t L i₀ i₁ f g π

private theorem approach_ms_middleTest (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : ℤ → EReal) (ρ T : ℕ) (D σ M₀ : ℝ) (κ y : ℤ) {y₀ y₁ : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L (κ - T * ρ) y₀) (cutSite L (κ + T * ρ) y₁)) :
    MeasurableSet {ω | IsMiddleTestWalk μ t L i₀ i₁ f g ρ T D σ M₀ κ y ω π} := by
  unfold IsMiddleTestWalk
  exact approach_ms_conj (MeasurableSet.const _) <|
    approach_ms_conj (MeasurableSet.const _) <|
      approach_ms_conj (measurableSet_le (approach_measurable_pricedCrossing μ t L i₀ i₁ f g π)
        ((approach_measurable_crossingValue μ t L i₀ i₁ f g ρ T D κ y).add_const _))
        (measurableSet_le (approach_measurable_crossingCost μ t π) measurable_const)


theorem measurableSet_crossingFailSet (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (ρ T T₀ : ℕ) (D σ M₀ τ : ℝ) (κ y : ℤ) :
    MeasurableSet (crossingFailSet μ t L i₀ i₁ f g ρ T T₀ D σ M₀ τ κ y) := by
  unfold crossingFailSet
  refine approach_ms_ex fun J => approach_ms_ex fun y₀ => approach_ms_ex fun y₁ =>
    approach_ms_ex fun y₀' => approach_ms_ex fun y₁' =>
    approach_ms_ex fun π => approach_ms_ex fun π' => ?_
  exact approach_ms_conj (approach_ms_middleTest μ t L i₀ i₁ (f J) (g J) ρ T D σ M₀ κ y π)
    (approach_ms_conj (approach_ms_middleTest μ t L i₀ i₁ (f J) (g J) ρ T D σ M₀ κ y π')
      (MeasurableSet.const _))

private theorem approach_measurable_encounterCost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : ℤ → EReal) {a b : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)) :
    Measurable fun ω => pricedCost μ t L i₀ i₁ f g ω π :=
  (measurable_const.add (approach_measurable_crossingCost μ t π).coe_real_ereal).add_const _

private theorem approach_ms_abs_crossingCost_le (μ : PtNorm 1) (t q : ℝ) {u v : Vertex 1}
    (π : (latticeGraph 1).Walk u v) :
    MeasurableSet {ω | |reducedCost μ t (deriv (slopeCost μ) t) ω π| ≤ q} :=
  measurableSet_le (continuous_abs.measurable.comp (approach_measurable_crossingCost μ t π))
    measurable_const

private theorem approach_ms_cylinderConnections (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ)
    (D Creg CD : ℝ) (κ y : ℤ) :
    MeasurableSet {ω | CylinderConnections μ t L ρ T D Creg CD κ y ω} := by
  unfold CylinderConnections
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_all; intro _
    | apply approach_ms_conj
    | apply approach_ms_ex; intro _
    | exact measurableSet_le (approach_measurable_crossingCost ..) measurable_const

private theorem approach_ms_cylinderLowerBounds (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ)
    (D Creg CD : ℝ) (κ y : ℤ) :
    MeasurableSet {ω | CylinderLowerBounds μ t L ρ T D Creg CD κ y ω} := by
  unfold CylinderLowerBounds
  repeat' first
    | apply approach_ms_all; intro _
    | apply approach_ms_conj
    | exact measurableSet_le measurable_const (approach_measurable_crossingCost ..)


/-- Regularity of a radius is an event. -/
theorem measurableSet_isRegularRadius (F : Measure ℝ≥0) [IsProbabilityMeasure F] (μ : PtNorm 1)
    (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) (T₀ : ℕ)
    (D₀ α Creg D CD : ℝ) (ρ : ℕ) (i h : ℤ) :
    MeasurableSet {ω | IsRegularRadius F μ t L i₀ i₁ f g Pstar Rstar T₀ D₀ α Creg D CD ρ i h ω} :=
      by
  unfold IsRegularRadius IsPassTestWalk IsEncounterWalk WalkControlled
  repeat' first
    | exact MeasurableSet.const _
    | exact approach_ms_cylinderConnections ..
    | exact measurableSet_le measurable_const (measurable_condOutside _ _
        (approach_ms_conj (approach_ms_cylinderConnections ..) (approach_ms_cylinderLowerBounds
          ..)))
    | exact measurableSet_le (approach_measurable_encounterCost ..)
        ((measurable_layeredValue ..).add_const _)
    | exact measurableSet_eq_fun (approach_measurable_encounterCost ..) measurable_const
    | exact approach_ms_abs_crossingCost_le ..
    | apply approach_ms_implies
    | apply approach_ms_all; intro _
    | apply approach_ms_conj


/-- The test box at length `Tr` lies in `𝒞_z` (pl:4146: `W_{Tr} ≤ T W_r`). -/
theorem approachBoxEdges_subset_resampleCylinderEdges (μ : PtNorm 1) (t : ℝ) (L ρ T₀ : ℕ)
    (_hρ : 1 ≤ ρ) (D : ℝ) (hD : 10 * ((T₀ : ℝ) + 2) < D) (hW : 1 ≤ scaleW μ (ρ * L) t)
    (hgrowth : scaleW μ ((T₀ + 2) * ρ * L) t ≤ ((T₀ : ℝ) + 2) * scaleW μ (ρ * L) t) (κ y : ℤ) :
    approachBoxEdges μ t L ((T₀ + 2) * ρ) κ y ⊆ resampleCylinderEdges μ t L ρ (T₀ + 2) D κ y := by
  have hT : (0 : ℝ) ≤ (T₀ : ℝ) + 2 := by positivity
  have hwidth : 4 * scaleW μ ((T₀ + 2) * ρ * L) t ≤ D * scaleW μ (ρ * L) t := by
    calc
      _ ≤ 4 * (((T₀ : ℝ) + 2) * scaleW μ (ρ * L) t) :=
        mul_le_mul_of_nonneg_left hgrowth (by norm_num)
      _ = (4 * ((T₀ : ℝ) + 2)) * scaleW μ (ρ * L) t := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hT, hD]) (zero_le_one.trans hW)
  have hleft : κ - ((T₀ + 2 : ℕ) : ℤ) * ρ ≤ κ :=
    sub_le_self _ (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hbox : approachBox μ t L ((T₀ + 2) * ρ) κ y ⊆ resampleCylinder μ t L ρ (T₀ + 2) D κ y := by
    intro v hv
    change _ ∧ _ ∧ _ at hv ⊢
    obtain ⟨hv₀, hv₁, hv₂⟩ := hv
    refine ⟨(mul_le_mul_of_nonneg_right hleft (Int.natCast_nonneg L)).trans hv₀, ?_, ?_⟩
    · simpa only [Nat.cast_mul] using hv₁
    · exact hv₂.trans (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hwidth)
  intro e he
  change _ ∧ _ ∧ _ ∧ _ at he ⊢
  obtain ⟨hjoin, hlo, hhi, hv⟩ := he
  refine ⟨hjoin, hleft.trans hlo, ?_, fun v hv' => hbox (hv v hv')⟩
  simpa only [Nat.cast_mul] using hhi

end FPPCurvature
