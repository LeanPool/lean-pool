/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.One.Bounds

/-! Probability bounds for simultaneous dyadic window tests (pl:3589). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The window test level allocates separate summable terms to all grid indices. -/
noncomputable def oneGridLevel (z : ℝ) (m q : ℕ) (i : ℤ) : ℝ :=
  z + m + 2 * Real.log (2 + q) + 2 * Real.log (2 + |(i : ℝ)|)

theorem one_gridLevel_ge_one {z : ℝ} (hz : 1 ≤ z) (m q : ℕ) (i : ℤ) :
    1 ≤ oneGridLevel z m q i := by
  have hq : 0 ≤ Real.log (2 + (q : ℝ)) := Real.log_nonneg (by
    linarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
  have hi : 0 ≤ Real.log (2 + |(i : ℝ)|) := Real.log_nonneg (by linarith only [abs_nonneg (i : ℝ)])
  unfold oneGridLevel
  linarith only [hz, hq, hi, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Summing the allocated tails gives a bound uniform in the number of windows and cells. -/
theorem one_measure_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℝ, ∀ E : (ℕ × ℕ × ℤ) → Set Ω,
      (∀ j, P (E j) ≤ ENNReal.ofReal (C * Real.exp (-oneGridLevel z j.1 j.2.1 j.2.2))) →
        P (⋃ j, E j) ≤ ENNReal.ofReal (M * Real.exp (-z)) := by
  let W (j : ℕ × ℕ × ℤ) := Real.exp (-(j.1 : ℝ)) *
    (oneIndexWeight j.2.1 * oneIndexWeight j.2.2)
  have hW (j : ℕ × ℕ × ℤ) : 0 ≤ W j :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (oneIndexWeight_nonneg _) (oneIndexWeight_nonneg _))
  have hs : Summable (fun m : ℕ => Real.exp (-(m : ℝ))) := by
    have hh := summable_geometric_of_lt_one (Real.exp_nonneg (-1)) (Real.exp_lt_one_iff.mpr (show
      (-1 : ℝ) < 0 by norm_num))
    convert hh using 1
    ext m
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  let f (q : ℕ × ℤ) := oneIndexWeight q.1 * oneIndexWeight q.2
  have hf (q : ℕ × ℤ) : 0 ≤ f q := mul_nonneg (oneIndexWeight_nonneg _) (oneIndexWeight_nonneg _)
  have hfs : Summable f := one_summable_prod
    (f := fun q : ℕ => oneIndexWeight q) (g := fun i : ℤ => oneIndexWeight i)
    (fun _ => oneIndexWeight_nonneg _) (fun _ => oneIndexWeight_nonneg _)
    oneIndexWeight_summable_nat oneIndexWeight_summable_int
  have hsW : Summable W := one_summable_prod (f := fun m : ℕ => Real.exp (-(m : ℝ))) (g := f)
    (fun _ => Real.exp_nonneg _) hf hs hfs
  have hsum : 0 ≤ ∑' j, W j := tsum_nonneg hW
  refine ⟨C * (∑' j, W j) + 1, by linarith only [mul_nonneg hC.le hsum],
    fun z E hE => ?_⟩
  refine (one_measure_iUnion_le P E W C z hW hsW hC.le fun j => (hE j).trans ?_).trans ?_
  · apply ENNReal.ofReal_le_ofReal
    have hq := oneIndexWeight_exp (j.2.1 : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg j.2.1 : (0 : ℝ) ≤ j.2.1)] at hq
    unfold oneGridLevel W
    simp only [neg_add, Real.exp_add, hq, oneIndexWeight_exp]
    exact le_of_eq (by ring)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

/-- The grid allowances are dominated by the logarithms in the common test error. -/
theorem one_gridLevel_le_error_base (μ : PtNorm 1) (t h H l z : ℝ) (x y : Vertex 1)
    (m q : ℕ) (i : ℤ) (hz : 1 ≤ z) (hl : 0 < l) (hHl : l ≤ H)
    (hm : (m : ℝ) ≤ 4 * Real.log (2 + H / l))
    (hq : Real.log (2 + q) ≤ 2 * Real.log (2 + H / l))
    (hi : 2 + |(i : ℝ)| ≤ 3 * profileH μ t h l x y) :
    oneGridLevel z m q i ≤ 8 * (z + Real.log (2 + H / l) + Real.log (profileH μ t h l x y)) := by
  let HH := profileH μ t h l x y
  have hHH : 2 ≤ HH := one_profileH_ge_two ..
  have hlogH : 0 ≤ Real.log HH := Real.log_nonneg (one_le_two.trans hHH)
  have hlogL : 0 ≤ Real.log (2 + H / l) := Real.log_nonneg (by
    have hratio : 0 ≤ H / l := div_nonneg (hl.trans_le hHl).le hl.le
    linarith only [hratio])
  have hlog := Real.log_le_log (show 0 < 2 + |(i : ℝ)| by linarith only [abs_nonneg (i : ℝ)]) hi
  rw [Real.log_mul (by norm_num) (show HH ≠ 0 by linarith only [hHH])] at hlog
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  unfold oneGridLevel
  linarith only [hm, hq, hlog, hlog3, hz, hlogH, hlogL]

/-- The base of the interval error is at least one at every positive test level. -/
theorem one_error_base_ge_one (μ : PtNorm 1) (t h H l z : ℝ) (x y : Vertex 1)
    (hz : 1 ≤ z) (hl : 0 < l) (hHl : l ≤ H) :
    1 ≤ z + Real.log (2 + H / l) + Real.log (profileH μ t h l x y) := by
  have hlogH := Real.log_nonneg (one_le_two.trans (one_profileH_ge_two μ t h l x y))
  have hp : 0 ≤ H / l := div_nonneg (hl.trans_le hHl).le hl.le
  have hlogL := Real.log_nonneg (show 1 ≤ 2 + H / l by linarith only [hp])
  linarith only [hz, hlogH, hlogL]

/-- A common power error dominates a fixed coefficient and exponent. -/
theorem one_error_envelope {b D p C : ℝ} (hb : 1 ≤ b) (hD : 0 ≤ D) (hDC : D ≤ C) (hpC : p ≤ C) :
    D * b ^ p ≤ C * b ^ C :=
  mul_le_mul hDC (Real.rpow_le_rpow_of_exponent_le hb hpC) (by positivity) (hD.trans hDC)

end FPPCurvature
