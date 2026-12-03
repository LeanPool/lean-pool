/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Asymptotics
public import LeanPool.CGMS.Main.BoundingFunctions
import LeanPool.CGMS.Main.Theorem
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.ForMathlib.Analysis

/-!
# A sharper constant for Theorem 1.1: `R(k, k) ≤ (4 - 1/519) ^ k`

The proof of Theorem 1.1 (`ramsey_diagonal_exp_improvement`) gives `R(k, k) ≤ (4 - 1/2000) ^ k` for
large `k`. Paulson's Isabelle proof of `Main_1_1` ends with `ε = 0.00134` instead. Two steps of
the Lean chain are looser than the argument requires: `lemma_123` bounds the
double supremum `ffGGSup (2/5) 0` by `2 - 1/2 ^ 11`, although the three curve bounds `appendixA2`,
`appendixA3`,
`appendixA4` that it assembles hold with better constants, and `two_pow_two_sub_delta_le` converts
the
exponent `2 - δ'` into the base `4 - 1/2000`, although `2 ^ (2 - δ') ≈ 4 - 1/745`.

This file tightens both steps. It proves sharper versions `appendixA2_sharp` and `appendixA4_sharp`
of `appendixA2` and `appendixA4`
(by the same tangent-line argument, with tighter rational logarithm bounds), isolates the final part
of the chain with the bound on the supremum and the base as parameters
(`ramsey_diagonal_le_pow_of`), and obtains the explicit constants `4 - 1/745`, `4 - 1/606` and
`4 - 1/519`. Nothing about the book algorithm, the choice `μ = 2/5` or the split curve `x_of` is
changed; the results are sharper statements of what the argument already proves, not new
combinatorics. The constant `4 - 1/745` already implies Paulson's `ε = 0.00134`. For comparison,
the paper itself states `ε = 2^(-10)` for its first proof and `ε = 2^(-7)` for its second, and
Gupta, Ndiaye, Norin and Wei optimised the method to `R(k, k) ≤ 3.8^(k+o(k))`.

This file is not part of the Isabelle development: it evaluates the final numerical steps of the
same argument more tightly.

## Main declarations

* `CGMS.appendixA2_sharp`, `CGMS.appendixA4_sharp`: `gg (xOf y) y ≤ 2 - 7/10000` and `f2 (xOf y) y
  ≤ 2 - 7/10000`
  on their ranges.
* `CGMS.lemma_123_of`: `ffGGSup (2/5) 0 ≤ B` from the three curve bounds at level `B`.
* `CGMS.lemma_123_sharp`: `ffGGSup (2/5) 0 ≤ 2 - 7/10000`.
* `CGMS.ramsey_diagonal_le_pow_of`: `R(k, k) ≤ c ^ k` for large `k`, whenever
  `ffGGSup (2/5) 0 ≤ B` and `(B + 1/2 ^ 18) * log 2 ≤ log c`.
* `CGMS.ramsey_diagonal_exp_improvement_519`: `R(k, k) ≤ (4 - 1/519) ^ k` for all large `k`.
* `CGMS.limsup_diagonalRamseyRootSequence_le_cgms_sharp`: `limsup R(k, k) ^ (1/k) ≤ 4 - 1/519`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
* [P. Gupta, N. Ndiaye, S. Norin and L. Wei, *Optimizing the CGMS upper bound on Ramsey
  numbers*](https://arxiv.org/abs/2407.19026)
-/

public section

/-!
### The sharper bound `appendixA2_sharp`

Sharpening of `appendixA2`: `gg (x_of y) y ≤ 2 - 7/10000` for `y ∈ [0, 3/4]`.
Same tangent-line argument as `appendixA2` at `y0 = 0.4339`, with tighter rational logarithm bounds
(integer power comparisons with exponents up to 2129) and the slope bound `1/100000`.
The true maximum is about `1.9992819`, so the margin is about `1.8e-5`.
-/

section TheProofA2Sharp

namespace CGMS

/-! The integer inequalities below are checked with `decide +kernel`: the kernel evaluates
`Nat.pow`, `Nat.mul` and `Nat.ble` with GMP arithmetic, so each check takes about 10 ms
(measured on the pinned toolchain). `norm_num` does not evaluate powers with exponents above
256 unless `exponentiation.threshold` is raised, which the gates forbid. -/

/-- `logb₂(5/2) ≤ 850/643`, via `5^643 ≤ 2^1493`. -/
private theorem sh_52_le : Real.logb 2 (5 / 2 : ℝ) ≤ 850 / 643 := by
  have := logb_div_le_of_pow_le (a := 5) (b := 2) (m := 850) (n := 643) (by decide +kernel)
  push_cast at this
  exact this

/-- `logb₂(5/3) ≤ 1569/2129`, via integer powers. -/
private theorem sh_53_le : Real.logb 2 (5 / 3 : ℝ) ≤ 1569 / 2129 := by
  have := logb_div_le_of_pow_le (a := 5) (b := 3) (m := 1569) (n := 2129) (by decide +kernel)
  push_cast at this
  exact this

/-- `1258/1707 ≤ logb₂(5/3)`, via `5^1707 ≥ 3^1707 * 2^1258`. -/
private theorem sh_53_ge : (1258 / 1707 : ℝ) ≤ Real.logb 2 (5 / 3 : ℝ) := by
  have := le_logb_div_of_pow_le (a := 5) (b := 3) (m := 1258) (n := 1707) (by decide +kernel)
  push_cast at this
  exact this

/-- `logb₂(123964/108475) ≤ 295/1532`, via `123964^1532 ≤ 108475^1532*2^295`. -/
private theorem sh_r_le : Real.logb 2 ((123964 : ℝ) / 108475) ≤ 295 / 1532 := by
  have := logb_div_le_of_pow_le (a := 123964) (b := 108475) (m := 295) (n := 1532)
    (by decide +kernel)
  push_cast at this
  exact this

/-- `207/1075 ≤ logb₂(123964/108475)`, via `123964^1075 ≥ 108475^1075*2^207`. -/
private theorem sh_r_ge : (207 / 1075 : ℝ) ≤ Real.logb 2 ((123964 : ℝ) / 108475) := by
  have := le_logb_div_of_pow_le (a := 123964) (b := 108475) (m := 207) (n := 1075)
    (by decide +kernel)
  push_cast at this
  exact this

/-- **`sh_gg_y0_le`**: `gg (x_of y0) y0 ≤ 199929/100000` at
`y0 = 0.4339`. -/
private theorem sh_gg_y0_le :
    gg (xOf (4339 / 10000 : ℝ)) (4339 / 10000 : ℝ) ≤ 199929 / 100000 := by
  have hxy0 : xOf (4339 / 10000 : ℝ) = 40287 / 50000 := by unfold xOf; norm_num
  have harg : (2 : ℝ) * (xOf (4339 / 10000) + 4339 / 10000) / (5 * (4339 / 10000)) =
      123964 / 108475 := by rw [hxy0]; norm_num
  rw [gg_eq, harg]
  have hx0nn : (0 : ℝ) ≤ xOf (4339 / 10000 : ℝ) := by rw [hxy0]; norm_num
  have hy0nn : (0 : ℝ) ≤ (4339 / 10000 : ℝ) := by norm_num
  have h1 := sh_52_le
  have h2 : xOf (4339 / 10000 : ℝ) * Real.logb 2 (5 / 3) ≤
      xOf (4339 / 10000 : ℝ) * (1569 / 2129) := mul_le_mul_of_nonneg_left sh_53_le hx0nn
  have h3 : (4339 / 10000 : ℝ) * Real.logb 2 (123964 / 108475) ≤
      (4339 / 10000 : ℝ) * (295 / 1532) := mul_le_mul_of_nonneg_left sh_r_le hy0nn
  rw [hxy0] at h2
  nlinarith [h1, h2, h3]

/-- **`sh_Dg_x_y0_bound`**: `|Dg_x y0| ≤ 1/100000` at `y0 = 0.4339`. -/
private theorem sh_dgX_y0_bound : |dgX (4339 / 10000 : ℝ)| ≤ 1 / 100000 := by
  have hKeq : (2727 : ℝ) + 4339 / 10000 * 8000 = 30991 / 5 := by norm_num
  have hCeq : (2727 : ℝ) / (Real.log 2 * (2727 + 4339 / 10000 * 8000)) =
      13635 / (30991 * Real.log 2) := by rw [hKeq]; ring
  have hargeq : ((2727 : ℝ) + 4339 / 10000 * 8000) / (4339 / 10000 * 12500) =
      123964 / 108475 := by norm_num
  have hln2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hln2pos : (0 : ℝ) < Real.log 2 := by linarith
  have hC_lt : (13635 : ℝ) / (30991 * Real.log 2) < 13635 / (30991 * (0.6931471803 : ℝ)) := by
    apply div_lt_div_of_pos_left (by norm_num) (by norm_num)
    nlinarith [hln2gt]
  have hC_gt : (13635 : ℝ) / (30991 * (0.6931471808 : ℝ)) < 13635 / (30991 * Real.log 2) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith [hln2lt]
  rw [abs_le]
  unfold dgX
  rw [hCeq, hargeq]
  constructor
  · nlinarith [sh_53_ge, sh_r_ge, hC_lt]
  · nlinarith [sh_53_le, sh_r_le, hC_gt]

/-- **`A2_sharp`**: `gg (x_of y) y ≤ 2 - 7/10000` for `y ∈ [0,3/4]`. -/
private theorem appendixA2_sharp {y : ℝ} (hy0 : 0 ≤ y) (hy34 : y ≤ 3 / 4) : gg (xOf y) y ≤ 2 - 7 /
    10000 :=
    by
  have h := abs_le.1 sh_dgX_y0_bound
  have := le_add_of_concaveOn_hasDerivAt concaveOn_gg_xOf
    (hasDerivAt_dgX (y := 4339 / 10000) (by norm_num)) ⟨by norm_num, by norm_num⟩ ⟨hy0, hy34⟩
    h.1 h.2 (by norm_num) (by norm_num) (c := 1 / 100000 * (4339 / 10000)) (by norm_num)
    (by norm_num)
  beta_reduce at this
  linarith [sh_gg_y0_le]

end CGMS

end TheProofA2Sharp

/-!
### The sharper bound `appendixA4_sharp`

Sharpening of `appendixA4`: `f2 (x_of y) y ≤ 2 - 7/10000` for `y ∈ [0.341, 3/4]`.
Same tangent-line argument as `appendixA4`, with the base point `y0 = 2829/6250 = 0.45264`
(the true maximiser) and tighter rational logarithm bounds.
-/

section TheProofA4Sharp

namespace CGMS

/-! The integer inequalities below are checked with `decide +kernel`: the kernel evaluates
`Nat.pow`, `Nat.mul` and `Nat.ble` with GMP arithmetic, so each check takes about 10 ms
(measured on the pinned toolchain). `norm_num` does not evaluate powers with exponents above
256 unless `exponentiation.threshold` is raised, which the gates forbid. -/

/-- `logb₂(125000/147877) ≥ -145/598`. -/
private theorem logb_sharp_u_ge : Real.logb 2 ((125000 : ℝ) / 147877) ≥ -145 / 598 := by
  have := neg_le_logb_div_of_pow_le (a := 125000) (b := 147877) (m := 145) (n := 598)
    (by decide +kernel)
  push_cast at this
  linarith

/-- `logb₂(22877/147877) ≥ -1532/569`. -/
private theorem logb_sharp_q_ge : Real.logb 2 ((22877 : ℝ) / 147877) ≥ -1532 / 569 := by
  have := neg_le_logb_div_of_pow_le (a := 22877) (b := 147877) (m := 1532) (n := 569)
    (by decide +kernel)
  push_cast at this
  linarith

/-- `logb₂(22877/147877) ≤ -1742/647`. -/
private theorem logb_sharp_q_le : Real.logb 2 ((22877 : ℝ) / 147877) ≤ -1742 / 647 := by
  have := logb_div_le_neg_of_pow_le (a := 22877) (b := 147877) (m := 1742) (n := 647)
    (by decide +kernel)
  push_cast at this
  linarith

/-- `f2 (x_of y0) y0 ≤ 399857/200000` at `y0 = 2829/6250`. -/
private theorem f2_sharp_y0_le : f2 (xOf (2829 / 6250 : ℝ)) (2829 / 6250 : ℝ) ≤ 399857 / 200000 :=
    by
  have hxy0 : xOf (2829 / 6250 : ℝ) = 102123 / 125000 := by unfold xOf; norm_num
  have h2mx : (2 : ℝ) - 102123 / 125000 = 147877 / 125000 := by norm_num
  have hinv : (1 : ℝ) / (2 - 102123 / 125000) = 125000 / 147877 := by rw [h2mx]; norm_num
  have h1mu : (1 : ℝ) - 125000 / 147877 = 22877 / 147877 := by norm_num
  unfold f2 f1
  rw [hxy0, hinv]
  unfold binEntropyTwo
  rw [h1mu, h2mx]
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hterm3_ge' : (0.0055797274 : ℝ) ≤ (22877 : ℝ) / 147877 / (40 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hln2lt]
  have h1 := logb_sharp_u_ge
  have h2 := logb_sharp_q_ge
  have hbridge : (1 : ℝ) / (40 * Real.log 2) * ((1 - 102123 / 125000) / (147877 / 125000)) =
      (22877 : ℝ) / 147877 / (40 * Real.log 2) := by
    rw [show ((1 : ℝ) - 102123 / 125000) / (147877 / 125000) = 22877 / 147877 from by norm_num]
    ring
  rw [hbridge]
  nlinarith [h1, h2, hterm3_ge']

/-- Derivative at `y0` is `≤ 3/100000` and `≥ -3/100000`. -/
private theorem df2gy_sharp_bounds :
    (-3 / 100000 : ℝ) ≤
        1 + 3 / 5 * (df1 (xOf (2829 / 6250 : ℝ)) + delta (xOf (2829 / 6250 : ℝ))) ∧
      1 + 3 / 5 * (df1 (xOf (2829 / 6250 : ℝ)) + delta (xOf (2829 / 6250 : ℝ))) ≤
        3 / 100000 := by
  have hxy0 : xOf (2829 / 6250 : ℝ) = 102123 / 125000 := by unfold xOf; norm_num
  rw [hxy0]
  have h2mx : (2 : ℝ) - 102123 / 125000 = 147877 / 125000 := by norm_num
  have hdf1eq : df1 ((102123 : ℝ) / 125000) = 1 + Real.logb 2 (22877 / 147877) := by
    unfold df1
    rw [h2mx, show (2 : ℝ) * ((1 - 102123 / 125000) / (147877 / 125000)) = 2 * (22877 / 147877)
      from by norm_num,
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rw [hdf1eq]
  unfold delta
  rw [h2mx]
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hq0ge := logb_sharp_q_ge
  have hq0le := logb_sharp_q_le
  have hdelta_le : (1 : ℝ) / (Real.log 2 * 40 * (147877 / 125000 : ℝ) ^ 2) ≤ 0.0257711211 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hln2gt]
  have hdelta_ge : (0.0257711210 : ℝ) ≤ 1 / (Real.log 2 * 40 * (147877 / 125000 : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hln2lt]
  constructor <;> nlinarith [hq0ge, hq0le, hdelta_le, hdelta_ge]

/-- **`A4_sharp`**: `f2 (x_of y) y ≤ 2 - 7/10000` for `y ∈ [0.341,3/4]`. -/
private theorem appendixA4_sharp {y : ℝ} (hy0 : 0.341 ≤ y) (hy34 : y ≤ 3 / 4) :
    f2 (xOf y) y ≤ 2 - 7 / 10000 := by
  have hxy1 : xOf (2829 / 6250 : ℝ) < 1 := by unfold xOf; norm_num
  have h := df2gy_sharp_bounds
  have := le_add_of_concaveOn_hasDerivAt concaveOn_f2_xOf (hasDerivAt_f2_xOf hxy1)
    ⟨by norm_num, by norm_num⟩ ⟨hy0, hy34⟩ h.1 h.2 (by norm_num) (by norm_num)
    (c := 3 / 100000 * (3 / 4 - 2829 / 6250)) (by norm_num) (by norm_num)
  beta_reduce at this
  linarith [f2_sharp_y0_le]

end CGMS

end TheProofA4Sharp


/-!
### The constants supported by the existing numerics

The bounds `appendixA2` and `appendixA4` already hold with the constant `2 - 6/10000`; this section
records them in
that form (`appendixA2_six`, `appendixA4_six`), together with the logarithm inequalities
`(2 - (δ - 1/2 ^ 18)) * log 2 ≤ log (4 - ε)` that convert such a constant into a base `4 - ε`.
-/

section TheProofSharpBaseline

namespace CGMS

/-- `appendixA2` with the constant its own internal numerics already support. -/
private theorem appendixA2_six {y : ℝ} (hy0 : 0 ≤ y) (hy34 : y ≤ 3 / 4) : gg (xOf y) y ≤ 2 - 6 /
    10000 := by
  have h := abs_le.1 dgX_y0_bound
  have := le_add_of_concaveOn_hasDerivAt concaveOn_gg_xOf
    (hasDerivAt_dgX (y := 4339 / 10000) (by norm_num)) ⟨by norm_num, by norm_num⟩ ⟨hy0, hy34⟩
    h.1 h.2 (by norm_num) (by norm_num) (c := 1 / 10000 * (4339 / 10000)) (by norm_num)
    (by norm_num)
  beta_reduce at this
  linarith [gg_y0_le]

/-- `appendixA4` with the constant its own internal numerics already support. -/
private theorem appendixA4_six {y : ℝ} (hy0 : 0.341 ≤ y) (hy34 : y ≤ 3 / 4) : f2 (xOf y) y ≤ 2 - 6
    / 10000
    := by
  have hxy1 : xOf (4526 / 10000 : ℝ) < 1 := by unfold xOf; norm_num
  have := le_add_of_concaveOn_hasDerivAt concaveOn_f2_xOf (hasDerivAt_f2_xOf hxy1)
    ⟨by norm_num, by norm_num⟩ ⟨hy0, hy34⟩ df2gy_nonneg df2gy_le le_rfl (by norm_num)
    (c := 10820833173209402 / 45632152413452837005 * (3 / 4 - 4526 / 10000)) (by norm_num)
    (by norm_num)
  beta_reduce at this
  linarith [f2_y0_le]

/-- Comparison of `log (4 - c)` with `(2 - s) * log 2`, given `c / (4 - c) ≤ 0.6931471803 * s`. -/
private theorem log_bound {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < 4 - c)
    (h : c / (4 - c) ≤ s * 0.6931471803) : (2 - s) * Real.log 2 ≤ Real.log (4 - c) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos four_pos hc)
  have h2 : (4 : ℝ) / (4 - c) - 1 = c / (4 - c) := by field_simp; ring
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div four_pos.ne' hc.ne', h2, h4] at h1
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hs]

/-- `(2 - (6/10000 - 1/2 ^ 18)) * log 2 ≤ log (4 - 1/606)`. -/
private theorem sharp_log_bound_606 :
    (2 - (6 / 10000 - 1 / 2 ^ 18 : ℝ)) * Real.log 2 ≤ Real.log (4 - 1 / 606 : ℝ) := by
  exact log_bound (s := 6 / 10000 - 1 / 2 ^ 18) (c := 1 / 606)
    (by norm_num) (by norm_num) (by norm_num)

/-- `(2 - (13/20000 - 1/2 ^ 18)) * log 2 ≤ log (4 - 1/559)`. -/
private theorem sharp_log_bound_559 :
    (2 - (13 / 20000 - 1 / 2 ^ 18 : ℝ)) * Real.log 2 ≤ Real.log (4 - 1 / 559 : ℝ) := by
  exact log_bound (s := 13 / 20000 - 1 / 2 ^ 18) (c := 1 / 559)
    (by norm_num) (by norm_num) (by norm_num)

/-- `(2 - (7/10000 - 1/2 ^ 18)) * log 2 ≤ log (4 - 1/519)`. -/
private theorem sharp_log_bound_519 :
    (2 - (7 / 10000 - 1 / 2 ^ 18 : ℝ)) * Real.log 2 ≤ Real.log (4 - 1 / 519 : ℝ) := by
  exact log_bound (s := 7 / 10000 - 1 / 2 ^ 18) (c := 1 / 519)
    (by norm_num) (by norm_num) (by norm_num)

/-- `(2 - (1/2 ^ 11 - 1/2 ^ 18)) * log 2 ≤ log (4 - 1/745)`. -/
private theorem sharp_log_bound_745 :
    (2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ)) * Real.log 2 ≤ Real.log (4 - 1 / 745 : ℝ) := by
  exact log_bound (s := 1 / 2 ^ 11 - 1 / 2 ^ 18) (c := 1 / 745)
    (by norm_num) (by norm_num) (by norm_num)

end CGMS

end TheProofSharpBaseline

/-!
### Parametrised end of the proof: from curve bounds to `R(k,k) ≤ c^k`

The final theorem `ramsey_diagonal_exp_improvement` states `R(k,k) ≤ (4 - 1/2000)^k`.
Two steps of that chain are looser than the argument needs:
-/

section TheProofSharpChain

namespace CGMS

open SimpleGraph

/-- The proof of `appendixA3` already gives `f1 (x_of y) y ≤ 1.999` on `[0, 0.341]`. -/
private theorem appendixA3_999 {y : ℝ} (hy0 : 0 ≤ y) (hy341 : y ≤ 0.341) : f1 (xOf y) y ≤ 1.999 :=
    by
  have hxlo : (0.5454 : ℝ) ≤ xOf y := by unfold xOf; linarith
  have hxhi : xOf y ≤ (3 / 4 : ℝ) := by unfold xOf; linarith
  have hmono : f1 (xOf y) (yOf (xOf y)) ≤ f1 (3 / 4 : ℝ) (yOf (3 / 4 : ℝ)) :=
    f1_y_monotoneOn ⟨hxlo, hxhi⟩ ⟨by norm_num, le_refl _⟩ hxhi
  rw [yOf_xOf] at hmono
  exact hmono.trans f1_34_bound

/-- **Lemma 12.3 at an arbitrary level.** If the three curve bounds along `x_of` hold at level
`B ≥ 1.9`, then `ffGGSup (2/5) 0 ≤ B`. Same case split as `lemma_123`. -/
private theorem lemma_123_of {B : ℝ} (hB : 1.9 ≤ B)
    (hA2 : ∀ y : ℝ, 0 ≤ y → y ≤ 3 / 4 → gg (xOf y) y ≤ B)
    (hA3 : ∀ y : ℝ, 0 ≤ y → y ≤ 0.341 → f1 (xOf y) y ≤ B)
    (hA4 : ∀ y : ℝ, 0.341 ≤ y → y ≤ 3 / 4 → f2 (xOf y) y ≤ B) :
    ffGGSup (2 / 5) 0 ≤ B := by
  refine ffGGSup_le fun x hx => ffGGSupY_le fun y hy => ?_
  simp only [add_zero]
  refine max_le hB ?_
  rcases le_or_gt x (xOf y) with hcase | hcase
  · exact (min_le_right _ _).trans ((gg_increasing hcase hx.1 hy.1).trans (hA2 y hy.1 hy.2))
  · have hxof : xOf y ∈ Set.Icc (1 / 2 : ℝ) 1 := xOf_mapsTo ⟨hy.1, hy.2⟩
    refine (min_le_left _ _).trans
      ((antimono_on_ff y hxof ⟨by linarith [hxof.1], hx.2⟩ hcase.le).trans ?_)
    unfold ff
    beta_reduce
    split_ifs with h
    · exact hA3 y hy.1 (by unfold xOf at h; linarith)
    · exact hA4 y (by unfold xOf at h; linarith) hy.2

/-- For all large `k`, `logb 2 R(k,k) / k ≤ ffGGSup (2/5) (1/2^18)`: the conclusion of
`logb_ramseyNumber_div_le_ffGGSup` with every hypothesis discharged, before any numerical bound on
the supremum. -/
private theorem eventually_logb_ramsey_le_ffGGSup : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 16 ≤ k ∧
    Real.logb 2 (ramseyNumber ![k, k] : ℝ) / k ≤ ffGGSup (2 / 5) (1 / 2 ^ 18) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 eventually_sizeConditions
  exact ⟨N, fun k hk => ⟨(hN k hk).hk16, logb_ramseyNumber_div_le_ffGGSup basisHalf k (2 / 5) (1 /
      2 ^ 18) (1 / 2 ^ 19)
    (by norm_num) (le_refl _) (by norm_num) (by norm_num) (by norm_num) (hN k hk)⟩⟩

/-- **Parametrised exponential improvement.** If `ffGGSup (2/5) 0 ≤ B` and
`(B + 1/2^18) * log 2 ≤ log c` with `c > 0`, then `R(k,k) ≤ c^k` for all large `k`. -/
private theorem ramsey_diagonal_le_pow_of {B c : ℝ} (hsup : ffGGSup (2 / 5) 0 ≤ B) (hc : 0 < c)
    (hlog : (B + 1 / 2 ^ 18) * Real.log 2 ≤ Real.log c) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber ![k, k] : ℝ) ≤ c ^ k := by
  obtain ⟨N, hN⟩ := eventually_logb_ramsey_le_ffGGSup
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hk16, hfrom⟩ := hN k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hRN : (0 : ℝ) < ramseyNumber ![k, k] := by
    exact_mod_cast ramseyNumber_pos (by omega : 0 < k) (by omega : 0 < k)
  have hshift : ffGGSup (2 / 5 : ℝ) (1 / 2 ^ 18) ≤ ffGGSup (2 / 5 : ℝ) 0 + 1 / 2 ^ 18 :=
    ffGGSup_le_add_eta
  have h1 : Real.logb 2 (ramseyNumber ![k, k] : ℝ) ≤ (B + 1 / 2 ^ 18) * k :=
    (div_le_iff₀ hk0).1 (by linarith)
  have h2 : Real.log (ramseyNumber ![k, k] : ℝ) ≤ (B + 1 / 2 ^ 18) * k * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos one_lt_two)).1 h1
  refine (Real.log_le_log_iff hRN (pow_pos hc k)).1 ?_
  rw [Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hlog hk0.le]

end CGMS

end TheProofSharpChain

/-!
### Improved explicit constants

Instances of `ramsey_diagonal_le_pow_of`.
-/

section TheProofSharpMain

namespace CGMS

open SimpleGraph

/-- `R(k,k) ≤ (4 - 1/745)^k` for all large `k`. -/
theorem ramsey_diagonal_exp_improvement_745 : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    (ramseyNumber ![k, k] : ℝ) ≤ (4 - 1 / 745 : ℝ) ^ k := by
  refine ramsey_diagonal_le_pow_of (B := 2 - 1 / 2 ^ 11) (lemma_123 (le_refl _)) (by norm_num) ?_
  have h := sharp_log_bound_745
  have heq : (2 - 1 / 2 ^ 11 + 1 / 2 ^ 18 : ℝ) = 2 - (1 / 2 ^ 11 - 1 / 2 ^ 18) := by ring
  rw [heq]
  exact h

/-- Lemma 12.3 at the level the existing numerics support: `ffGGSup (2/5) 0 ≤ 2 - 6/10000`. -/
private theorem lemma_123_six : ffGGSup (2 / 5) 0 ≤ 2 - 6 / 10000 :=
  lemma_123_of (by norm_num) (fun _ h0 h34 => appendixA2_six h0 h34)
    (fun _ h0 h341 => (appendixA3_999 h0 h341).trans (by norm_num))
    (fun _ h341 h34 => appendixA4_six h341 h34)

/-- `R(k,k) ≤ (4 - 1/606)^k` for all large `k`. -/
private theorem ramsey_diagonal_exp_improvement_606 : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    (ramseyNumber ![k, k] : ℝ) ≤ (4 - 1 / 606 : ℝ) ^ k := by
  refine ramsey_diagonal_le_pow_of (B := 2 - 6 / 10000) lemma_123_six (by norm_num) ?_
  have h := sharp_log_bound_606
  have heq : (2 - 6 / 10000 + 1 / 2 ^ 18 : ℝ) = 2 - (6 / 10000 - 1 / 2 ^ 18) := by ring
  rw [heq]
  exact h

/-- Lemma 12.3 with tightened numerics: `ffGGSup (2/5) 0 ≤ 2 - 7/10000`. -/
private theorem lemma_123_sharp : ffGGSup (2 / 5) 0 ≤ 2 - 7 / 10000 :=
  lemma_123_of (by norm_num) (fun _ h0 h34 => appendixA2_sharp h0 h34)
    (fun _ h0 h341 => (appendixA3_999 h0 h341).trans (by norm_num))
    (fun _ h341 h34 => appendixA4_sharp h341 h34)

/-- `R(k,k) ≤ (4 - 1/519)^k` for all large `k`. -/
theorem ramsey_diagonal_exp_improvement_519 : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    (ramseyNumber ![k, k] : ℝ) ≤ (4 - 1 / 519 : ℝ) ^ k := by
  refine ramsey_diagonal_le_pow_of (B := 2 - 7 / 10000) lemma_123_sharp (by norm_num) ?_
  have h := sharp_log_bound_519
  have heq : (2 - 7 / 10000 + 1 / 2 ^ 18 : ℝ) = 2 - (7 / 10000 - 1 / 2 ^ 18) := by ring
  rw [heq]
  exact h

end CGMS

end TheProofSharpMain

/-!
### `limsup R(k,k)^(1/k) ≤ 4 - 1/519`

The limsup form of `ramsey_diagonal_exp_improvement_519`. It sharpens
`limsup_diagonalRamseyRootSequence_le_cgms` (`4 - 1/2000`) using the same argument with tightened
numerics.
-/

section SharpCgmsLimsup

namespace CGMS

open Filter Topology

/-- **`limsup R(k,k)^(1/k) ≤ 4 - 1/519`** (the CGMS argument with tightened numerics). -/
theorem limsup_diagonalRamseyRootSequence_le_cgms_sharp :
    limsup diagonalRamseyRootSequence atTop ≤ 4 - 1 / 519 := by
  apply limsup_diagonalRamseyRootSequence_le_of_eventually_le_pow (by norm_num)
  obtain ⟨N, hN⟩ := ramsey_diagonal_exp_improvement_519
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [diagonalRamseySequence_apply]
  exact hN k hk

end CGMS

end SharpCgmsLimsup
