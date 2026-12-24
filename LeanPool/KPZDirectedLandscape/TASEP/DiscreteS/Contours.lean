/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Defs2
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.SmallCircle2
import Mathlib.Tactic.Ring

/-! MQR (2.28) and (2.29) on a positively oriented circle excluding one. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem discrete_circle_normalization (t : ℝ) (k d b : ℤ)
    (r : Set.Ioo (0 : ℝ) 1) :
    (Complex.exp ((t : ℂ) / 2) * (2 : ℂ) ^ (-b)) *
      ∑ j ∈ Finset.range (d.toNat + 1),
        (-1 : ℂ) ^ j * (polyChoose k j : ℂ) * (poissonCoeff t (d - j) : ℂ) =
    (∮ w in C(0, r.val), (1 - w) ^ k * Complex.exp (t * (w - 1 / 2)) /
      ((2 : ℂ) ^ b * w ^ (d + 1))) / (2 * Real.pi * Complex.I) := by
  rw [← discrete_small_circle_coefficient t k d r.property.1 r.property.2,
    ← mul_div_assoc, ← circleIntegral.integral_const_mul]
  congr 1
  apply circleIntegral.integral_congr r.property.1.le
  intro w _
  dsimp only
  rw [show (t : ℂ) * (w - 1 / 2) = (t : ℂ) / 2 + t * (w - 1) by ring, Complex.exp_add]
  simp only [zpow_neg, div_eq_mul_inv, mul_inv]
  ring

open Classical in
theorem discrete_s_contours (t : ℝ) (n : ℕ+) (x z : ℤ) (r : Set.Ioo (0 : ℝ) 1) :
    (discreteS t n x z : ℂ) =
      (∮ w in C(0, r.val), (1 - w) ^ n.val *
        Complex.exp (t * (w - 1 / 2)) /
        ((2 : ℂ) ^ (z - x) * w ^ ((n.val : ℤ) + 1 + z - x))) /
          (2 * Real.pi * Complex.I) ∧
    (discreteSBar t n x z : ℂ) =
      (∮ w in C(0, r.val), (1 - w) ^ (z - x + n.val - 1) *
        Complex.exp (t * (w - 1 / 2)) /
        ((2 : ℂ) ^ (x - z) * w ^ n.val)) / (2 * Real.pi * Complex.I) := by
  constructor
  · have h := discrete_circle_normalization t n.val (z + n.val - x) (z - x) r
    simp only [neg_sub, zpow_natCast,
      show z + (n.val : ℤ) - x + 1 = (n.val : ℤ) + 1 + z - x by omega] at h
    simpa only [discreteS, psiMode, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_zpow, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_neg, Complex.ofReal_one, ← mul_assoc] using h
  · have hn : 0 < n.val := n.property
    have hexp : (n.val : ℤ) - 1 + 1 = (n.val : ℤ) := by omega
    have hrange : ((n.val : ℤ) - 1).toNat + 1 = n.val := by omega
    have h := discrete_circle_normalization t (z - x + n.val - 1) ((n.val : ℤ) - 1) (x - z) r
    simp only [neg_sub, hexp, zpow_natCast, hrange] at h
    simpa only [discreteSBar, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_zpow, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_neg, Complex.ofReal_one] using h

end KPZDirectedLandscape.TASEP
