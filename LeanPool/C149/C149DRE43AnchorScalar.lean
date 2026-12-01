/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
Exact fixed-parameter scalar certificates for C149 / C003-B DRE43.

Parameters are p=4/5, c=1/2, alpha=1, beta=2 and anchor input 1.
This module records exact scalar certificates. Its values and algebraic slope
expression are separate from the physical-profile branch/derivative and
tangent-contact interfaces. No numerical result file is a premise.
-/

@[expose] public section

noncomputable section

namespace C149DRE43AnchorScalar

/-- The fixed-branch contact parameter as a function of the angle coordinate. -/
def fixedC (z : ℝ) : ℝ :=
  (3 * z + Real.sqrt (z * (z - (16 / 25 : ℝ)))) / 2

/-- The nonlinear angle contribution to the fixed-branch value. -/
def fixedL (z : ℝ) : ℝ := 3 * z / (3 + z) - 3 * z / 4

/-- The fixed-branch value at energy coordinate `y` and angle coordinate `z`. -/
def branchValue (y z : ℝ) : ℝ := 3 * y / 4 + fixedL z

/-- The lower endpoint of the fixed branch. -/
def branchStart : ℝ :=
  max (16 / 25 : ℝ) (Real.sqrt (3 / 4 : ℝ) / (1 + Real.sqrt (3 / 4 : ℝ)))

/-- The exact angle coordinate of the anchor at energy one. -/
def anchorZ : ℝ := (71 - Real.sqrt 41) / 100
/-- The exact angle coordinate of the midpoint at energy three halves. -/
def midpointZ : ℝ := (217 - Real.sqrt 2089) / 200
/-- The fixed-branch value at the anchor. -/
def anchorValue : ℝ := (27207 + 33 * Real.sqrt 41) / 34400
/-- The fixed-branch value at the midpoint. -/
def midpointValue : ℝ := (976941 + 927 * Real.sqrt 2089) / 887200

/-- The exact derivative of the profile at the anchor. -/
def anchorSlope : ℝ :=
  (631329 / 946688 : ℝ) + (396627 / 38814208 : ℝ) * Real.sqrt 41

/-- The exact completion correction in the multiplier margin. -/
def completionDelta : ℝ := (27 - 18 * Real.sqrt 2) / 182

/-- The square-root ratio in the completion correction at four. -/
def chiFour : ℝ := (Real.sqrt 4 - Real.sqrt 2) ^ 2 / (4 - 1)

/-- The derivative of the inverse branch parametrization at the anchor. -/
def anchorInverseSlope : ℝ := (3 / 4 : ℝ) - (13 / 164 : ℝ) * Real.sqrt 41

/-- The chain-rule expression from the source, kept algebraic here. -/
def anchorSlopeFormula : ℝ :=
  (3 / 4 : ℝ) + (9 / (3 + anchorZ) ^ 2 - (3 / 4 : ℝ)) *
    ((3 * Real.sqrt 41 - 13) / (4 * Real.sqrt 41))

private theorem bounds_of_square {x lo hi n : ℝ}
    (hx : 0 ≤ x) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hsq : x ^ 2 = n) (hlosq : lo ^ 2 < n) (hhisq : n < hi ^ 2) :
    lo < x ∧ x < hi := by
  constructor
  · by_contra h
    have hle : x ≤ lo := le_of_not_gt h
    have hp := mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hlo hx)
    nlinarith [hp]
  · by_contra h
    have hle : hi ≤ x := le_of_not_gt h
    have hp := mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hx hhi)
    nlinarith [hp]

private theorem sqrt_of_square {x a : ℝ} (ha : 0 ≤ a) (hsq : a ^ 2 = x) :
    Real.sqrt x = a := by
  calc
    Real.sqrt x = Real.sqrt (a ^ 2) := congrArg Real.sqrt hsq.symm
    _ = |a| := Real.sqrt_sq_eq_abs a
    _ = a := abs_of_nonneg ha

theorem sqrt41_square : (Real.sqrt (41 : ℝ)) ^ 2 = 41 :=
  Real.sq_sqrt (by norm_num)

theorem sqrt2089_square : (Real.sqrt (2089 : ℝ)) ^ 2 = 2089 :=
  Real.sq_sqrt (by norm_num)

theorem sqrt2_square : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- Bounds proved by exact rational squaring, not approximate evaluation. -/
theorem sqrt41_bounds :
    (6403124 / 1000000 : ℝ) < Real.sqrt 41 ∧
      Real.sqrt 41 < (6403125 / 1000000 : ℝ) := by
  apply bounds_of_square (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
    sqrt41_square <;> norm_num

theorem sqrt2089_bounds :
    (45705579 / 1000000 : ℝ) < Real.sqrt 2089 ∧
      Real.sqrt 2089 < (45705580 / 1000000 : ℝ) := by
  apply bounds_of_square (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
    sqrt2089_square <;> norm_num

theorem sqrt2_bounds :
    (1414213 / 1000000 : ℝ) < Real.sqrt 2 ∧
      Real.sqrt 2 < (1414214 / 1000000 : ℝ) := by
  apply bounds_of_square (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
    sqrt2_square <;> norm_num

theorem completionDelta_eq_source :
    completionDelta = chiFour * ((75 / 91 : ℝ) - (3 / 4 : ℝ)) := by
  have hs : Real.sqrt (4 : ℝ) = 2 := sqrt_of_square (by norm_num) (by norm_num)
  rw [completionDelta, chiFour, hs]
  nlinarith [sqrt2_square]

theorem branchStart_eq : branchStart = (16 / 25 : ℝ) := by
  have hsnonneg := Real.sqrt_nonneg (3 / 4 : ℝ)
  have hssq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hslt : Real.sqrt (3 / 4 : ℝ) < 1 := by
    have hbounds := bounds_of_square hsnonneg (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 1) hssq
      (by norm_num : (0 : ℝ) ^ 2 < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1 ^ 2)
    exact hbounds.2
  have hden : 0 < 1 + Real.sqrt (3 / 4 : ℝ) := by linarith
  unfold branchStart
  apply max_eq_left
  apply (div_le_iff₀ hden).2
  nlinarith

theorem capacity_at_branchStart : fixedC branchStart = (24 / 25 : ℝ) := by
  rw [branchStart_eq]
  norm_num [fixedC]

theorem capacity_at_one : fixedC 1 = (9 / 5 : ℝ) := by
  have hsqrt : Real.sqrt ((1 : ℝ) * (1 - (16 / 25 : ℝ))) = (3 / 5 : ℝ) := by
    apply sqrt_of_square (by norm_num)
    norm_num
  unfold fixedC
  rw [hsqrt]
  norm_num

theorem selected_angles_mem :
    (16 / 25 : ℝ) < anchorZ ∧ anchorZ < midpointZ ∧ midpointZ < 1 := by
  rcases sqrt41_bounds with ⟨hslo, hshi⟩
  rcases sqrt2089_bounds with ⟨htlo, hthi⟩
  dsimp [anchorZ, midpointZ]
  constructor
  · linarith
  constructor <;> linarith

theorem anchor_denominator_pos : 0 < 3 + anchorZ := by
  have hz := selected_angles_mem.1
  linarith

theorem midpoint_denominator_pos : 0 < 3 + midpointZ := by
  have hza := selected_angles_mem.1
  have hzm := selected_angles_mem.2.1
  linarith

theorem sqrt_anchor_angle :
    Real.sqrt (anchorZ * (anchorZ - (16 / 25 : ℝ))) =
      (3 * Real.sqrt 41 - 13) / 100 := by
  have hslo := sqrt41_bounds.1
  apply sqrt_of_square (by linarith)
  dsimp [anchorZ]
  nlinarith [sqrt41_square]

theorem sqrt_midpoint_angle :
    Real.sqrt (midpointZ * (midpointZ - (16 / 25 : ℝ))) =
      (3 * Real.sqrt 2089 - 51) / 200 := by
  have htlo := sqrt2089_bounds.1
  apply sqrt_of_square (by linarith)
  dsimp [midpointZ]
  nlinarith [sqrt2089_square]

theorem capacity_at_anchor : fixedC anchorZ = 1 := by
  unfold fixedC
  rw [sqrt_anchor_angle]
  dsimp [anchorZ]
  ring

theorem capacity_at_midpoint : fixedC midpointZ = (3 / 2 : ℝ) := by
  unfold fixedC
  rw [sqrt_midpoint_angle]
  dsimp [midpointZ]
  ring

theorem anchor_w_value :
    3 * anchorZ / (3 + anchorZ) = (789 - 9 * Real.sqrt 41) / 1376 := by
  apply (div_eq_iff (ne_of_gt anchor_denominator_pos)).2
  dsimp [anchorZ]
  nlinarith [sqrt41_square]

theorem midpoint_w_value :
    3 * midpointZ / (3 + midpointZ) = (876 - 3 * Real.sqrt 2089) / 1109 := by
  apply (div_eq_iff (ne_of_gt midpoint_denominator_pos)).2
  dsimp [midpointZ]
  nlinarith [sqrt2089_square]

theorem anchor_branch_value : branchValue 1 anchorZ = anchorValue := by
  unfold branchValue fixedL
  rw [anchor_w_value]
  dsimp [anchorZ, anchorValue]
  ring

theorem midpoint_branch_value :
    branchValue (3 / 2) midpointZ = midpointValue := by
  unfold branchValue fixedL
  rw [midpoint_w_value]
  dsimp [midpointZ, midpointValue]
  ring

theorem anchor_inverse_slope_formula :
    (3 * Real.sqrt 41 - 13) / (4 * Real.sqrt 41) = anchorInverseSlope := by
  have hspos : 0 < Real.sqrt (41 : ℝ) := by
    have h := sqrt41_bounds.1
    linarith
  apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num) hspos))).2
  dsimp [anchorInverseSlope]
  nlinarith [sqrt41_square]

theorem anchor_B_formula :
    3 / (3 + anchorZ) = (1113 + 3 * Real.sqrt 41) / 1376 := by
  apply (div_eq_iff (ne_of_gt anchor_denominator_pos)).2
  dsimp [anchorZ]
  nlinarith [sqrt41_square]

theorem anchor_B_square_formula :
    9 / (3 + anchorZ) ^ 2 =
      (619569 / 946688 : ℝ) + (3339 / 946688 : ℝ) * Real.sqrt 41 := by
  calc
    9 / (3 + anchorZ) ^ 2 = (3 / (3 + anchorZ)) ^ 2 := by
      rw [div_pow]
      norm_num
    _ = (619569 / 946688 : ℝ) + (3339 / 946688 : ℝ) * Real.sqrt 41 := by
      rw [anchor_B_formula]
      nlinarith [sqrt41_square]

/-- Algebraic normalization of the source derivative formula; no claim yet
that the physical scalar profile has this derivative. -/
theorem anchorSlopeFormula_eq : anchorSlopeFormula = anchorSlope := by
  unfold anchorSlopeFormula
  rw [anchor_B_square_formula, anchor_inverse_slope_formula]
  dsimp [anchorInverseSlope, anchorSlope]
  nlinarith [sqrt41_square]

theorem anchorValue_bounds :
    (6854575773 / 8600000000 : ℝ) < anchorValue ∧
      anchorValue < (8773857 / 11008000 : ℝ) := by
  rcases sqrt41_bounds with ⟨hlo, hhi⟩
  dsimp [anchorValue]
  constructor <;> linarith

theorem midpointValue_bounds :
    (1019310071733 / 887200000000 : ℝ) < midpointValue ∧
      midpointValue < (50965503633 / 44360000000 : ℝ) := by
  rcases sqrt2089_bounds with ⟨hlo, hhi⟩
  dsimp [midpointValue]
  constructor <;> linarith

theorem anchorSlope_bounds :
    (7106035215687 / 9703552000000 : ℝ) < anchorSlope ∧
      anchorSlope < (9095725203 / 12420546560 : ℝ) := by
  rcases sqrt41_bounds with ⟨hlo, hhi⟩
  dsimp [anchorSlope]
  constructor <;> linarith

theorem completionDelta_bounds :
    (386037 / 45500000 : ℝ) < completionDelta ∧
      completionDelta < (59391 / 7000000 : ℝ) := by
  rcases sqrt2_bounds with ⟨hlo, hhi⟩
  dsimp [completionDelta]
  constructor <;> linarith

theorem anchorSlope_pos : 0 < anchorSlope := by
  have h := anchorSlope_bounds.1
  linarith

theorem multiplier_margin_exact :
    (2500388557047 / 271699456000000 : ℝ) <
      (3 / 4 : ℝ) - completionDelta - anchorSlope := by
  have hdelta := completionDelta_bounds.2
  have hslope := anchorSlope_bounds.2
  linarith

theorem multiplier_margin :
    (23 / 2500 : ℝ) < (3 / 4 : ℝ) - completionDelta - anchorSlope := by
  have h := multiplier_margin_exact
  linarith

theorem tangent_residual_exact :
    (7121553796959 / 242588800000000 : ℝ) <
      anchorValue + anchorSlope - (3 / 2 : ℝ) := by
  have hvalue := anchorValue_bounds.1
  have hslope := anchorSlope_bounds.1
  linarith

theorem tangent_residual :
    (293 / 10000 : ℝ) < anchorValue + anchorSlope - (3 / 2 : ℝ) := by
  have h := tangent_residual_exact
  linarith

theorem rounding_gap_exact :
    (29368003413 / 38149600000000 : ℝ) <
      2 * midpointValue - anchorValue - (3 / 2 : ℝ) := by
  have hmidpoint := midpointValue_bounds.1
  have hanchor := anchorValue_bounds.2
  linarith

theorem rounding_gap :
    (7 / 10000 : ℝ) < 2 * midpointValue - anchorValue - (3 / 2 : ℝ) := by
  have h := rounding_gap_exact
  linarith

/-- Exact scalar content of (43.5), together with the two selected capacities
and the branch-start/midpoint comparisons. The H and contact joins are separate. -/
theorem fixed_anchor_scalar_certificate :
    fixedC branchStart < 1 ∧
    fixedC anchorZ = 1 ∧
    fixedC midpointZ = (3 / 2 : ℝ) ∧
    (3 / 2 : ℝ) < fixedC 1 ∧
    branchValue 1 anchorZ = anchorValue ∧
    branchValue (3 / 2) midpointZ = midpointValue ∧
    0 < anchorSlope ∧
    (23 / 2500 : ℝ) < (3 / 4 : ℝ) - completionDelta - anchorSlope ∧
    (293 / 10000 : ℝ) < anchorValue + anchorSlope - (3 / 2 : ℝ) ∧
    (7 / 10000 : ℝ) < 2 * midpointValue - anchorValue - (3 / 2 : ℝ) := by
  refine ⟨?_, capacity_at_anchor, capacity_at_midpoint, ?_,
    anchor_branch_value, midpoint_branch_value, anchorSlope_pos,
    multiplier_margin, tangent_residual, rounding_gap⟩
  · rw [capacity_at_branchStart]
    norm_num
  · rw [capacity_at_one]
    norm_num

/-- Conditional source-profile lift. The two values and HasDerivAt premise
must come from a source-faithful DRE39 branch proof. This theorem does not
establish the DRE40 tangent contact ordering. -/
theorem inequalities_of_source_values
    (H : ℝ → ℝ)
    (hanchor : H 1 = anchorValue)
    (hmidpoint : H (3 / 2) = midpointValue)
    (hderiv : HasDerivAt H anchorSlope 1) :
    0 < deriv H 1 ∧
    deriv H 1 < (3 / 4 : ℝ) - completionDelta ∧
    (293 / 10000 : ℝ) < H 1 + deriv H 1 - (3 / 2 : ℝ) ∧
    (7 / 10000 : ℝ) < 2 * H (3 / 2) - H 1 - (3 / 2 : ℝ) := by
  rw [hanchor, hmidpoint, hderiv.deriv]
  refine ⟨anchorSlope_pos, ?_, tangent_residual, rounding_gap⟩
  have h := multiplier_margin
  linarith


end C149DRE43AnchorScalar
