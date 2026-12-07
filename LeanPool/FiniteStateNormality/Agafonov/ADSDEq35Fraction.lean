/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Fraction comparison for ADSD Eq. (35)

The corrected denominator comparison after Eq. (35) of ADSD Theorem V.2
(PDF p. 9): a blockwise quotient `A / C` is bounded by the final quotient
`N / B` when the numerators satisfy `0 ≤ A ≤ N` and the denominators satisfy
`0 < B ≤ C`. This is real algebra only; it does not by itself provide the
gambler that wins along the needed indices.
-/

@[expose] public section



namespace Agafonov

/-- Corrected fraction comparison for ADSD Eq. (35): if `0 ≤ A ≤ N` and
`0 < B ≤ C`, then `A / C ≤ N / B`. -/
theorem ADSD_eqThirtyFive_fraction_le
    (A C N B : ℝ)
    (hA : 0 ≤ A) (hAB : A ≤ N)
    (hB : 0 < B) (hBC : B ≤ C) :
    A / C ≤ N / B := by
  have hC : 0 < C := lt_of_lt_of_le hB hBC
  calc
    A / C ≤ N / C := div_le_div_of_nonneg_right hAB hC.le
    _ ≤ N / B := div_le_div_of_nonneg_left (hA.trans hAB) hB hBC


end Agafonov
