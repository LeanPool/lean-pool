/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Negative exponential cutoff for the independent certificate

Source: `literature/source/verify_template.py`, lines 51–53, including the comment
that `e > 2` implies `exp(-BITS) < 1/S`; manuscript §4.1, lines 392–396 gives the
surrounding exponential/reciprocal method. DAG node: `R01_ExpCutoff`.

The statement uses the existing 960-bit scale and interval interpretation. It gives
strict real bounds and enclosure by the checker's returned pair `(0,1)`, including
the threshold itself. It does not use the Taylor evaluator or a rounded reciprocal.
The independent checker is not identified with the manuscript's missing 320-bit
attachment, and no numerical evaluation is a proof premise.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- The inclusive negative cutoff encloses a strictly positive exponential below one unit.

Source: `literature/source/verify_template.py`, lines 51–53; DAG `R01_ExpCutoff`.
The returned integer interval `(0,1)` denotes `[0, 1 / scale]`, not an exact zero.

Proof. Put S = 2^960 in the integers and s = (S : ℝ). Both are positive since
2 is positive, and compatibility of casts with natural powers gives s = (2 : ℝ)^960.
Cast the hypothesis x ≤ -960*S to the reals and divide by s > 0. It becomes
x/s ≤ -960. In particular the cutoff is disjoint from the exact-zero branch.

Let e = Real.exp 1. The Mathlib theorem `Real.exp_one_gt_two` gives 2 < e.
For every positive natural n, 2^n < e^n: the n = 1 case is this inequality;
the induction step is 2^(n+1) = 2^n*2 < e^n*2 < e^n*e = e^(n+1),
using positivity of 2 and e^n. At n = 960 this gives s < e^960.
Mathlib's `Real.exp_nat_mul`, at real argument 1 and natural multiplier 960,
identifies e^960 with exp(960). Hence 0 < s < exp(960).

Write B = exp(960). Since s and B are positive, 1/B < 1/s: multiply this
inequality by the positive product s*B to obtain the already proved s < B.
Mathlib's `Real.exp_neg` rewrites exp(-960) as B⁻¹ = 1/B, giving
exp(-960) < 1/s. Apply `Real.exp_monotone` to x/s ≤ -960 and combine the
result with this strict bound. Then `Real.exp_pos` at x/s supplies the lower bound,
so 0 < exp(x/s) < 1/s. At x = -960*S the monotonicity comparison is an
equality, but the upper bound remains strict because the power comparison was strict.

Finally, the existing interpretation of I = (0,1) is [0/s,1/s] = [0,1/s].
Weakening the strict bounds proves that I encloses exp(x/s). Its endpoints satisfy
0 ≤ 0 ≤ 1, proving order and nonnegativity of both endpoints. A zero lower endpoint
does not assert that the enclosed exponential vanishes. The source returns this pair
immediately, so it is never supplied to the positive-interval reciprocal operation.

The five analytic facts are the DAG leaves `M_R01_RealExpOneGtTwo`,
`M_R01_RealExpNatMul`, `M_R01_RealExpNeg`, `M_R01_RealExpMonotone`, and
`M_R01_RealExpPos`. The remaining steps are integer casts and real order arithmetic. -/
theorem exp_cutoff (x : ℤ) (hx : x ≤ -(bits : ℤ) * scale) :
    let I : ScaledInterval := (0, 1)
    let v := Real.exp ((x : ℝ) / (scale : ℝ))
    0 < v ∧ v < 1 / (scale : ℝ) ∧
      I.Ordered ∧ 0 ≤ I.1 ∧ 0 ≤ I.2 ∧ I.Encloses v := by
  have hs : (scale : ℝ) = (2 : ℝ) ^ bits := by
    simp only [scale, Int.cast_pow, Int.cast_ofNat]
  have hspos : 0 < (scale : ℝ) := by
    rw [hs]
    exact pow_pos (by norm_num) _
  have hx' : (x : ℝ) ≤ -(bits : ℝ) * (scale : ℝ) := by
    exact_mod_cast hx
  have harg : (x : ℝ) / (scale : ℝ) ≤ -(bits : ℝ) :=
    (div_le_iff₀ hspos).2 hx'
  have hpower : (scale : ℝ) < Real.exp (bits : ℝ) := by
    rw [hs, ← mul_one (bits : ℝ), Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : bits ≠ 0)
  have hcut : Real.exp (-(bits : ℝ)) < 1 / (scale : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt hspos hpower
  have hlt := (Real.exp_monotone harg).trans_lt hcut
  have hpos := Real.exp_pos ((x : ℝ) / (scale : ℝ))
  refine ⟨hpos, hlt, ?_, by decide, by decide, ?_⟩
  · exact (by decide : (0 : ℤ) ≤ 1)
  · simpa only [ScaledInterval.Encloses, ScaledInterval.toSet, Set.mem_Icc,
      Int.cast_zero, Int.cast_one, zero_div] using And.intro hpos.le hlt.le

end Hilbert16.Certificate.IntervalProgram
