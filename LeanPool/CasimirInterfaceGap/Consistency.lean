/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.CasimirInterfaceGap.Basic
public import LeanPool.ScaleBridge.ThreeFront
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination

/-! # Affine consistency of physical root readouts -/

namespace LeanPool.CasimirInterfaceGap

public section

/-- Root readouts at three distinct-reference positive gaps fit a common physical width
exactly when the recovered width is nonnegative and the three affine observations are
consistent. The affine test is the ScaleBridge third-front criterion. -/
theorem three_gap_physical_affine_iff {d1 d2 d3 q12 q13 : Rat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd12 : d1 ≠ d2)
    (hq12 : q12 ≠ 1) (hq13 : q13 ≠ 1) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ rootReadout d1 d2 sigma = q12 ∧ rootReadout d1 d3 sigma = q13) ↔
      0 ≤ recoveredSigma d1 d2 q12 ∧
        ∃ a b : Rat, ScaleBridge.loadModel a b d1 = 1 ∧ ScaleBridge.loadModel a b d2 = q12 ∧
          ScaleBridge.loadModel a b d3 = q13 := by
  rw [three_gap_consistency hd1 hd2 hd3 hq12 hq13, ScaleBridge.third_front_consistent_iff hd12]
  have denominator12 := sub_ne_zero.mpr hq12
  have denominator13 := sub_ne_zero.mpr hq13
  constructor
  · rintro ⟨nonnegative, equalWidths⟩
    have cross := (div_eq_div_iff denominator12 denominator13).1 equalWidths
    refine ⟨nonnegative, ?_⟩
    linear_combination -cross
  · rintro ⟨nonnegative, cross⟩
    refine ⟨nonnegative, (div_eq_div_iff denominator12 denominator13).2 ?_⟩
    linear_combination -cross

end

end LeanPool.CasimirInterfaceGap
