/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Bounds

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPhysicalAnalytic

/-! # Literal C.6 analytic remainder, without a bounded-h assumption -/

@[expose] public section

noncomputable section
open Matrix Set
open scoped Matrix.Norms.Operator BigOperators

namespace C153.FastPairC6
open C153.BoundedLostMass C153.BoundedPhysical C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

/-- The actual Schur center after subtracting the diverging harmonic terms. -/
def C6Remainder (m : PhysicalThree) (z : ℂ) (i j : Fin 2) : ℂ :=
  physicalChartC m z i j - if i = 0 ∧ j = 0 then highModes m z else 0

theorem physicalC_analyticAt (m : PhysicalThree) (z : ℂ) (hz : z ≠ 0)
    (hDz : actualD m z ≠ 0) (i j : Fin 2) :
    AnalyticAt ℂ (fun w => physicalChartC m w i j) z := by
  have hD : AnalyticAt ℂ (actualD m) z := (tilted_entry_analyticAt m hz 0 0).neg
  have hInv : AnalyticAt ℂ (fun w => (actualD m w)⁻¹) z :=
    hD.inv hDz
  have hU := tilted_entry_analyticAt m hz i.succ 0
  have hV := tilted_entry_analyticAt m hz 0 j.succ
  have hE := tilted_entry_analyticAt m hz i.succ j.succ
  simpa only [physicalChartC, correctedCenter, actualE, actualU, actualV, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, vecMulVec_apply] using
    hE.fun_add (hInv.fun_mul (hU.fun_mul hV))

theorem highModes_analyticAt (m : PhysicalThree) (z : ℂ) (hz : z ≠ 0) :
    AnalyticAt ℂ (highModes m) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  exact (analyticAt_const.fun_mul ((h.pow 2).fun_sub analyticAt_const)).fun_add
    (analyticAt_const.fun_mul (((h.inv hz).pow 2).fun_sub analyticAt_const))

/-- The remainder is analytic on the interior and at each individual
regular band point: the literal large denominator is nonzero there. -/
theorem C6_remainder_analyticAt (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * (1 + R) * K ≤ d₂ m)
    (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) :
    AnalyticAt ℂ (fun w => C6Remainder m w i j) z := by
  have hA := positive_fastExit m K h (large_implies_basic m K R h.nonneg hR hlarge)
  have hD := norm_pos_iff.mp ((half_pos hA).trans_le (D_norm_lower m K R h hR hlarge z hz))
  have hc := physicalC_analyticAt m z hz.1 hD i j
  by_cases hdom : i = 0 ∧ j = 0
  · simpa only [C6Remainder, ite_eq_left hdom] using hc.fun_sub (highModes_analyticAt m z hz.1)
  · simpa only [C6Remainder, ite_eq_right hdom, sub_zero] using hc

theorem C6_all_remainders_bound (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * (1 + R) * K ≤ d₂ m)
    (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) :
    ‖C6Remainder m z i j‖ ≤ Cbound K R 0 := by
  by_cases hdom : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hdom
    have h1 := actual_C6_remainder_bound m K R h hR hlarge z hz
    simp only [C6Remainder, and_self, ite_true, Cbound, mul_zero, add_zero]
    apply h1.trans
    calc
      _ ≤ (2*R^2*(1+R)+5+2*R)*K + (2+2*R^2)*K :=
        le_add_of_nonneg_right (mul_nonneg (by positivity) h.nonneg)
      _ = _ := by ring
  · have h1 := schur_off_dominant_norm m K R h hR hlarge z hz i j (not_and_or.mp hdom)
    simp only [C6Remainder, ite_eq_right hdom, sub_zero, Cbound, mul_zero, add_zero]
    apply h1.trans
    calc
      _ ≤ (2*R^2*(1+R)+2*(1+R)+2*R^2)*K+5*K :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) h.nonneg)
      _ = _ := by ring

end C153.FastPairC6
