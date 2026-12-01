/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedAllocationScalar
public import LeanPool.C149.C149QubitPhysicalComplete

/-! The exact N=4 finite allocation maximum at the source control input 9/5.
This is a scalar finite-maximum consequence. Actual repeated-helper physical
profile optimality requires the separate physical allocation join.

The endpoint angle v=1 supplies the rational tangent (327*x+81)/496 to every
clipped angle branch. The product branch is below it on 0<=x<=9/5, so no
inverse radical, numerical enclosure, derivative or optimizer is assumed. -/

@[expose] public section


noncomputable section
namespace C149.RepeatedAllocationRankEightPoint
open C149.DRE46Scalar C149.QubitLateScalar
open C149.DRE44.FixedAnchorSupport
open C149.DRE44.QubitPhysicalProfileLower
open C149DRE43AnchorRounding C149.RepeatedAllocationScalar

/-- Rational endpoint-angle support, including the literal product branch.
The explicit interval prevents extension of this tangent past the product
crossing at 9/5. -/
theorem H_le_last_angle_tangent (x : ℝ) (hx : 0 ≤ x) (hx9 : x ≤ (9 / 5 : ℝ)) :
    H x≤(327*x+81)/496 := by
  have hs := interior_slope_signs 1 (by norm_num [d])
  unfold H
  apply max_le
  · have hp := mul_le_mul_of_nonneg_left (min_le_left x (2:ℝ))
      (show (0:ℝ)≤3/4 by norm_num)
    have hb : (3/4:ℝ)*x≤(327*x+81)/496 := by nlinarith
    exact hp.trans hb
  · obtain ⟨z,hz,he⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 x
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hz
    have hzI : z∈Set.Icc d 1 := by simpa only [d,Set.mem_Icc] using hz
    rw [←he]
    have hf := C149.QubitPaperScalar.fixedZ_angle_support
      (slope 1) z x hs.1.le hs.2.2.le hzI hx
    have ha := le_angleMax (slope 1) z hzI
    rw [angle_support_at_one,slope_at_one] at ha
    rw [slope_at_one] at hf
    nlinarith

/-- The second active scalar input is controlled by an exact rational tangent. -/
theorem H_eight_fifths_le : H (8/5)≤(3021/2480:ℝ) := by
  have h := H_le_last_angle_tangent (8/5) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The third active scalar input is controlled by the same exact tangent. -/
theorem H_twenty_six_fifteenths_le : H (26/15)≤(3239/2480:ℝ) := by
  have h := H_le_last_angle_tangent (26/15) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- All four positive integer candidates are feasible at the source input. -/
theorem control_active_inputs :
    activeInput 4 1 2 (9/5)=(6/5:ℝ) ∧
    activeInput 4 2 2 (9/5)=(8/5:ℝ) ∧
    activeInput 4 3 2 (9/5)=(26/15:ℝ) ∧
    activeInput 4 4 2 (9/5)=(9/5:ℝ) := by
  norm_num [activeInput]

/-- The m=1 candidate evaluates using the actual literal H(6/5). -/
theorem first_candidate_exact :
    rankValue H 4 1 (3/4) 2 (9/5)=(8433/6200:ℝ) := by
  have hi := control_active_inputs.1
  unfold rankValue
  rw [hi,C149.QubitPhysicalComplete.H_at_six_fifths]
  norm_num

/-- Exact rational slack separates the product from the winning candidate. -/
theorem product_strict : (3/4:ℝ)*(9/5)<(8433/6200:ℝ) := by norm_num

/-- The m=2 candidate is strictly smaller using the rational support bound. -/
theorem second_candidate_strict :
    rankValue H 4 2 (3/4) 2 (9/5)<(8433/6200:ℝ) := by
  have hh := H_eight_fifths_le
  unfold rankValue
  rw [control_active_inputs.2.1]
  norm_num
  linarith

/-- The m=3 candidate is strictly smaller using the rational support bound. -/
theorem third_candidate_strict :
    rankValue H 4 3 (3/4) 2 (9/5)<(8433/6200:ℝ) := by
  have hh := H_twenty_six_fifteenths_le
  unfold rankValue
  rw [control_active_inputs.2.2.1]
  norm_num
  linarith

/-- Replication m=4 is the endpoint literal H, and is strictly smaller. -/
theorem fourth_candidate_exact :
    rankValue H 4 4 (3/4) 2 (9/5)=(27/20:ℝ) := by
  unfold rankValue
  rw [control_active_inputs.2.2.2,C149.QubitPhysicalComplete.H_at_nine_fifths]
  norm_num

theorem fourth_candidate_strict :
    rankValue H 4 4 (3/4) 2 (9/5)<(8433/6200:ℝ) := by
  rw [fourth_candidate_exact]
  norm_num

/-- The literal finite maximum is exactly the source rational control value. -/
theorem finiteAllocation_four_nine_fifths :
    finiteAllocation 4 (9/5)=(8433/6200:ℝ) := by
  apply le_antisymm
  · apply finiteAllocation_le
    · exact product_strict.le
    · intro m hm hm4 _
      interval_cases m
      · exact first_candidate_exact.le
      · exact second_candidate_strict.le
      · exact third_candidate_strict.le
      · exact fourth_candidate_strict.le
  · rw [←first_candidate_exact]
    exact rankValue_le_finiteAllocation (9/5) (by norm_num) (by norm_num)
      (by norm_num [activeInput])

/-- Within the finite product/feasible-integer list, only m=1 attains it. -/
theorem candidateValue_eq_control_iff (m : ℕ) (hm : m ≤ 4) :
    candidateValue 4 (9/5) m=(8433/6200:ℝ) ↔ m=1 := by
  interval_cases m
  · norm_num [candidateValue]
  · simp only [candidateValue]
    norm_num [activeInput]
    exact first_candidate_exact
  · have hh := second_candidate_strict
    have hf : 0≤activeInput 4 2 2 (9/5) := by norm_num [activeInput]
    simp only [candidateValue,show 1≤(2:ℕ) by omega,show (2:ℕ)≤4 by omega,
      hf,and_self,ite_true]
    constructor
    · intro he
      exact False.elim (ne_of_lt hh he)
    · intro he
      omega
  · have hh := third_candidate_strict
    have hf : 0≤activeInput 4 3 2 (9/5) := by norm_num [activeInput]
    simp only [candidateValue,show 1≤(3:ℕ) by omega,show (3:ℕ)≤4 by omega,
      hf,and_self,ite_true]
    constructor
    · intro he
      exact False.elim (ne_of_lt hh he)
    · intro he
      omega
  · have hh := fourth_candidate_strict
    have hf : 0≤activeInput 4 4 2 (9/5) := by norm_num [activeInput]
    simp only [candidateValue,show 1≤(4:ℕ) by omega,show (4:ℕ)≤4 by omega,
      hf,and_self,ite_true]
    constructor
    · intro he
      exact False.elim (ne_of_lt hh he)
    · intro he
      omega

end C149.RepeatedAllocationRankEightPoint
