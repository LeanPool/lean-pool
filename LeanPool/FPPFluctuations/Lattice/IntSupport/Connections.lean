/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPFluctuations.Lattice.IntCells.Geometry
import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
import LeanPool.FPPFluctuations.Lattice.IntSupport.Geometry
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Positive probability estimates for concatenation and the final chord. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

private theorem int_support_cost_measurable (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (u v : Vertex 1) : Measurable (fun ω => intFreeCost μ t b q hq ω u v) :=
  ((measurable_passageTime_real u v).sub measurable_const).div_const _

private theorem int_support_cost_lower_set (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (u v : Vertex 1) (c : ℝ) : IsLowerSet {ω | intFreeCost μ t b q hq ω u v ≤ c} := by
  intro ξ ω hωξ hc
  change intFreeCost μ t b q hq ξ u v ≤ c at hc
  change intFreeCost μ t b q hq ω u v ≤ c
  apply le_trans _ hc
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (NNReal.coe_le_coe.mpr (reg_passageTime_mono hωξ u v)) _) hq.le

theorem int_support_join_costs {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q) (u v w : Vertex 1) (c d : ℝ)
    (p p' : ℝ≥0∞)
    (hp : p ≤ P {ω | intFreeCost μ t b q hq ω u v ≤ c})
    (hp' : p' ≤ P {ω | intFreeCost μ t b q hq ω v w ≤ d}) :
    p * p' ≤ P {ω | intFreeCost μ t b q hq ω u w ≤ c + d} := by
  refine (mul_le_mul' hp hp').trans ((measure_mul_measure_le_measure_inter_of_isLowerSet hP
    (int_support_cost_lower_set μ t b q hq u v c)
    (int_support_cost_lower_set μ t b q hq v w d)
    (measurableSet_le (int_support_cost_measurable μ t b q hq u v) measurable_const)
    (measurableSet_le (int_support_cost_measurable μ t b q hq v w) measurable_const)).trans ?_)
  exact measure_mono fun ω hω => (intCell_freeCost_triangle μ t b q hq ω u v w).trans
    (add_le_add hω.1 hω.2)

private theorem int_support_cost_self (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (ω : Config 1) (u : Vertex 1) : intFreeCost μ t b q hq ω u u = 0 := by
  simp [intFreeCost, passageTime_self, scLinear]

theorem int_support_repeat_cost {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q) (m : ℕ) (k : ℤ) (c : ℝ) (p : ℝ≥0∞)
    (hp : ∀ a i : ℤ, p ≤ P {ω | intFreeCost μ t b q hq ω (vtx a i) (vtx (a + m) (i + k)) ≤ c})
    (A : ℕ) (a i : ℤ) :
    p ^ A ≤ P {ω | intFreeCost μ t b q hq ω (vtx a i)
      (vtx (a + (A : ℤ) * m) (i + (A : ℤ) * k)) ≤ (A : ℝ) * c} := by
  induction A with
  | zero =>
    simp [int_support_cost_self]
  | succ A ih =>
    have ha : a + ((A + 1 : ℕ) : ℤ) * m = a + (A : ℤ) * m + m := by push_cast; ring
    have hi : i + ((A + 1 : ℕ) : ℤ) * k = i + (A : ℤ) * k + k := by push_cast; ring
    have hc : ((A + 1 : ℕ) : ℝ) * c = (A : ℝ) * c + c := by push_cast; ring
    rw [pow_succ, ha, hi, hc]
    exact int_support_join_costs hP μ t b q hq _ _ _ _ _ _ _ ih
      (hp (a + (A : ℤ) * m) (i + (A : ℤ) * k))

/-- The good part of a two-sided tail with parameter one has mass at least one half. -/
theorem int_support_half_le_of_compl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S)
    (htail : P Sᶜ ≤ ENNReal.ofReal (Real.exp (-1))) :
    (1 / 2 : ℝ≥0∞) ≤ P S := by
  have hh : ENNReal.ofReal (Real.exp (-1)) ≤ (1 / 2 : ℝ≥0∞) := by
    exact (ENNReal.ofReal_le_ofReal Real.exp_neg_one_lt_half.le).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num)
  rw [← compl_compl S, measure_compl hS.compl (measure_ne_top P _), measure_univ]
  apply (ENNReal.le_sub_iff_add_le_right (measure_ne_top P _) prob_le_one).2
  exact (add_le_add_right (htail.trans hh) (1 / 2)).trans_eq (ENNReal.add_halves 1)

theorem int_support_correction_cost (μ : PtNorm 1) {P : Measure (Config 1)}
    [IsProbabilityMeasure P]
    {n m : ℕ} (hn : 0 < (n : ℝ)) (hm : 0 < (m : ℝ))
    {t q : ℝ} (hq : 0 < q) (heq : (n : ℝ) * secondDiff μ t (q ^ 2 / n) = q)
    (a i k : ℤ) {C R : ℝ} (hC : 0 < C)
    (hd : |((k : ℝ) - t * m) / q ^ 2| ≤ (m : ℝ) / n) (hr : (m : ℝ) / n ≤ R)
    (htail : P {ω | C * q * (intTimeFactor ((m : ℝ) / n) +
          Real.sqrt |((k : ℝ) - t * m) / q ^ 2|) <
        |(passageTime ω (vtx a i) (vtx (a + m) (i + k)) : ℝ) -
          m * slopeCost μ ((k : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-1))) :
    (1 / 2 : ℝ≥0∞) ≤ P {ω | intFreeCost μ t (symmSecant μ t (q ^ 2 / n)) q hq ω
      (vtx a i) (vtx (a + m) (i + k)) ≤ R + C * (1 + R + Real.sqrt R)} := by
  let u := vtx a i
  let v := vtx (a + m) (i + k)
  let T := C * q * (intTimeFactor ((m : ℝ) / n) + Real.sqrt |((k : ℝ) - t * m) / q ^ 2|)
  let S := {ω | |(passageTime ω u v : ℝ) - m * slopeCost μ ((k : ℝ) / m)| ≤ T}
  have hSm : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_passageTime_real u v).sub measurable_const)) measurable_const
  have hS : (1 / 2 : ℝ≥0∞) ≤ P S :=
    int_support_half_le_of_compl hSm (by simpa only [S, Set.compl_ofPred, not_le] using htail)
  refine hS.trans (measure_mono fun ω hω => ?_)
  change |(passageTime ω u v : ℝ) - m * slopeCost μ ((k : ℝ) / m)| ≤ T at hω
  have hpt := int_support_reduced_chord_le μ hn hq (sq_pos_of_pos hq) heq m hm k hd
  have huv : v - u = vtx m k := by
    apply Prod.ext
    · simp [v, u, vtx]
    · funext j
      simp [v, u, vtx]
  have htime := int_support_timeFactor_le (div_nonneg hm.le hn.le) hr
  have hroot := Real.sqrt_le_sqrt (hd.trans hr)
  have hT : T ≤ q * (C * (1 + R + Real.sqrt R)) := by
    dsimp only [T]
    rw [mul_comm C q, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add htime hroot) hC.le) hq.le
  have hR := mul_le_mul_of_nonneg_left hr hq.le
  have hcost := (le_abs_self _).trans hω
  change intFreeCost μ t _ q hq ω u v ≤ _
  rw [intFreeCost, huv, div_le_iff₀ hq, add_mul]
  linarith only [hpt, hT, hR, hcost, mul_comm q R, mul_comm q (C * (1 + R + Real.sqrt R))]

theorem int_support_cheap_of_free (μ : PtNorm 1) {n : ℕ} (hn : 0 < (n : ℝ))
    (t : ℝ) (h : ℚ) (hq : 0 < scaleR μ n t)
    (hlarge : μ.val (pt2 0 1) / 2 ≤ scaleR μ n t) :
    {ω | intFreeCost μ t (symmSecant μ t (scaleR μ n t ^ 2 / n)) (scaleR μ n t) hq ω 0
      (vtx (intDuration h n) (round ((intDuration h n : ℝ) * t))) ≤ -3} ⊆
        intCheapEvent μ n t h 1 := by
  intro ω hω
  let q := scaleR μ n t
  let b := symmSecant μ t (q ^ 2 / n)
  let m := intDuration h n
  let k := round ((m : ℝ) * t)
  have hb := intCut_abs_secant_le μ t (div_pos (sq_pos_of_pos hq) hn)
  have hround := intCut_round_error m t
  have hlin : b * ((k : ℝ) - t * m) ≤ q := calc
    _ ≤ |b * ((k : ℝ) - t * m)| := le_abs_self _
    _ ≤ μ.val (pt2 0 1) * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul hb hround (abs_nonneg _) (apply_nonneg _ _)
    _ ≤ q := by linarith only [hlarge]
  change ((passageTime ω 0 (vtx m k) : ℝ) -
    scLinear μ t b (vtx m k - 0)) / q ≤ -3 at hω
  rw [div_le_iff₀ hq, sub_zero] at hω
  change (passageTime ω 0 (vtx m k) : ℝ) -
    ((m : ℝ) * slopeCost μ t + b * ((k : ℝ) - t * m)) ≤ -3 * q at hω
  change 0 < q at hq
  change (passageTime ω 0 (vtx m k) : ℝ) < (m : ℝ) * slopeCost μ t - 1 * q
  linarith only [hω, hlin, hq]

end FPPLattice

end
