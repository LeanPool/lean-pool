/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Main.BoundingFunctions
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.ForMathlib.Analysis

/-!
# Theorem 1.1: the exponential improvement for diagonal Ramsey numbers

This file concludes the proof of Theorem 1.1 of the paper, `R(k, k) ≤ (4 - ε)^k` for some `ε > 0`
and all large `k`; here `ε = 1/2000`. It first proves the numerical inequalities `appendixA2`,
`appendixA3` and
`appendixA4` of the paper's appendix A (the "monster calculation"), by a concavity argument that
replaces
Isabelle's interval arithmetic. These give the bound `ffGGSup (2/5) 0 ≤ 2 - δ` (`lemma_123`).
Combined with Paulson's `From_11_1` (`logb_ramseyNumber_div_le_ffGGSup`), this yields
`logb_ramseyNumber_div_le_of_sizeConditions` and the conditional form
`ramseyNumber_diag_le_of_sizeConditions`
of the theorem, which takes the long list of size conditions on `k` as hypotheses. The last section
discharges the remaining hypothesis `hxsmall` and assembles the unconditional statement
`ramsey_diagonal_exp_improvement`.

This file translates part of the Isabelle theory `The_Proof.thy` (lines 560–986) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.appendixA2`, `CGMS.appendixA4`: the inequalities `gg (xOf y) y ≤ 2 - 1/2 ^ 11` and
  `f2 (xOf y) y ≤ 2 - 1/2 ^ 11`.
* `CGMS.gg_increasing`: `gg` is increasing in its first argument (Observation A.1).
* `CGMS.lemma_123`: `ffGGSup (2/5) 0 ≤ 2 - δ` for `δ ≤ 1/2 ^ 11`.
* `CGMS.logb_ramseyNumber_div_le_of_sizeConditions`: `log₂ (RN k k) / k ≤ 2 - δ'` under the
  hypotheses of `logb_ramseyNumber_div_le_ffGGSup`.
* `CGMS.ramseyNumber_diag_le_of_sizeConditions`: `RN k k ≤ (4 - 1/2000) ^ k` under the same
  hypotheses.
* `CGMS.eventually_hxsmall`: the hypothesis `hxsmall` holds for all large `k`.
* `CGMS.ramsey_diagonal_exp_improvement`: for all large `k`, `R(k, k) ≤ (4 - 1/2000) ^ k`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### The inequality `appendixA2`

Lean counterpart of `The_Proof.thy` lines 754–815 ("Claims A.2–A.4"): `gg (x_of y) y ≤ 2 - 1/2^11`
for `y ∈ [0, 3/4]`.
-/

section TheProofA2

namespace CGMS

/-! The integer inequalities below are checked with `decide +kernel`: the kernel evaluates
`Nat.pow`, `Nat.mul` and `Nat.ble` with GMP arithmetic, so each check takes about 10 ms
(measured on the pinned toolchain). `norm_num` does not evaluate powers with exponents above
256 unless `exponentiation.threshold` is raised, which the gates forbid. -/





/-- `logb₂(5/2) ≤ 271/205`, via `5^205 ≤ 2^476`. -/
private theorem logb_5_2_le : Real.logb 2 (5 / 2 : ℝ) ≤ 271 / 205 := by
  have := logb_div_le_of_pow_le (a := 5) (b := 2) (m := 271) (n := 205) (by decide +kernel)
  push_cast at this
  exact this

/-- `logb₂(5/3) ≤ 213/289`, via `5^289 ≤ 3^289 * 2^213`. -/
private theorem logb_5_3_le : Real.logb 2 (5 / 3 : ℝ) ≤ 213 / 289 := by
  have := logb_div_le_of_pow_le (a := 5) (b := 3) (m := 213) (n := 289) (by decide +kernel)
  push_cast at this
  exact this

/-- `14/19 ≤ logb₂(5/3)`, via `5^19 ≥ 3^19 * 2^14`. -/
private theorem logb_5_3_ge : (14 / 19 : ℝ) ≤ Real.logb 2 (5 / 3 : ℝ) := by
  have := le_logb_div_of_pow_le (a := 5) (b := 3) (m := 14) (n := 19) (by decide +kernel)
  push_cast at this
  exact this

/-- `logb₂(123964/108475) ≤ 57/296`, via `123964^296 ≤ 108475^296*2^57`. -/
private theorem logb_r_le : Real.logb 2 ((123964 : ℝ) / 108475) ≤ 57 / 296 := by
  have := logb_div_le_of_pow_le (a := 123964) (b := 108475) (m := 57) (n := 296) (by decide +kernel)
  push_cast at this
  exact this

/-- `31/161 ≤ logb₂(123964/108475)`, via `123964^161 ≥ 108475^161*2^31`. -/
private theorem logb_r_ge : (31 / 161 : ℝ) ≤ Real.logb 2 ((123964 : ℝ) / 108475) := by
  have := le_logb_div_of_pow_le (a := 123964) (b := 108475) (m := 31) (n := 161) (by decide +kernel)
  push_cast at this
  exact this

/-- **`gg_y0_le`**: `gg (x_of y0) y0 ≤ 350617496951/175365200000` at
`y0 = 0.4339`. -/
theorem gg_y0_le :
    gg (xOf (4339 / 10000 : ℝ)) (4339 / 10000 : ℝ) ≤ 350617496951 / 175365200000 := by
  have hxy0 : xOf (4339 / 10000 : ℝ) = 40287 / 50000 := by unfold xOf; norm_num
  have harg : (2 : ℝ) * (xOf (4339 / 10000) + 4339 / 10000) / (5 * (4339 / 10000)) =
      123964 / 108475 := by rw [hxy0]; norm_num
  rw [gg_eq, harg]
  have hx0nn : (0 : ℝ) ≤ xOf (4339 / 10000 : ℝ) := by rw [hxy0]; norm_num
  have hy0nn : (0 : ℝ) ≤ (4339 / 10000 : ℝ) := by norm_num
  have h1 := logb_5_2_le
  have h2 : xOf (4339 / 10000 : ℝ) * Real.logb 2 (5 / 3) ≤
      xOf (4339 / 10000 : ℝ) * (213 / 289) := mul_le_mul_of_nonneg_left logb_5_3_le hx0nn
  have h3 : (4339 / 10000 : ℝ) * Real.logb 2 (123964 / 108475) ≤
      (4339 / 10000 : ℝ) * (57 / 296) := mul_le_mul_of_nonneg_left logb_r_le hy0nn
  rw [hxy0] at h2
  nlinarith [h1, h2, h3]

/-- **`dgX_y0_bound`**: `|Dg_x y0| ≤ 1/10000` at `y0 = 0.4339`. -/
theorem dgX_y0_bound : |dgX (4339 / 10000 : ℝ)| ≤ 1 / 10000 := by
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
  · nlinarith [logb_5_3_ge, logb_r_ge, hC_lt]
  · nlinarith [logb_5_3_le, logb_r_le, hC_gt]


/-- **`A2`**: `gg (x_of y) y ≤ 2 - 1/2^11` for `y ∈ [0,3/4]`. Lean
counterpart of Isabelle's `A2` (`The_Proof.thy` lines 754–815). -/
private theorem appendixA2 {y : ℝ} (hy0 : 0 ≤ y) (hy34 : y ≤ 3 / 4) : gg (xOf y) y ≤ 2 - 1 / 2 ^ 11
    := by
  have h := abs_le.1 dgX_y0_bound
  have := le_add_of_concaveOn_hasDerivAt concaveOn_gg_xOf
    (hasDerivAt_dgX (y := 4339 / 10000) (by norm_num)) ⟨by norm_num, by norm_num⟩ ⟨hy0, hy34⟩
    h.1 h.2 (by norm_num) (by norm_num) (c := 1 / 10000 * (4339 / 10000)) (by norm_num)
    (by norm_num)
  beta_reduce at this
  linarith [gg_y0_le]

end CGMS

end TheProofA2

/-!
### Concavity of `y ↦ f2 (x_of y) y` (for `appendixA4`)

This section has no direct counterpart in `The_Proof.thy`. It applies the strategy used for
`appendixA2`
(see `CGMS/Main/BoundingFunctions.lean`) to `f2` instead of `gg`: it shows that `y ↦ f2 (x_of y) y`
is
concave on `[0.341, 3/4]` via a closed-form second derivative, using the first derivatives of
`df1` and `delta` (`hasDerivAt_df1`, `hasDerivAt_delta`) composed with `x_of`.
-/

section TheProofF2XOfConcave

namespace CGMS

/-- `df1 x = 1 + logb₂(1-x) - logb₂(2-x)` for `x < 1`. -/
private theorem df1_eq {x : ℝ} (hx1 : x < 1) : df1 x = 1 + Real.logb 2 (1 - x) - Real.logb 2 (2 -
    x) := by
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  have h1mx_pos : (0 : ℝ) < 1 - x := by linarith
  unfold df1
  rw [show (2 : ℝ) * ((1 - x) / (2 - x)) = 2 * (1 - x) / (2 - x) from by ring,
    Real.logb_div (by positivity) h2mx_pos.ne', Real.logb_mul (by norm_num) h1mx_pos.ne',
    Real.logb_self_eq_one (by norm_num)]

/-- **`hasDerivAt_df1`**: `df1` has derivative `-1/(ln2·(1-x)·(2-x))`
at `x`, given `x < 1`. -/
private theorem hasDerivAt_df1 {x : ℝ} (hx1 : x < 1) :
    HasDerivAt df1 (-1 / (Real.log 2 * (1 - x) * (2 - x))) x := by
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  have h1mx_pos : (0 : ℝ) < 1 - x := by linarith
  have hc : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hg : HasDerivAt (fun x : ℝ => (2 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (2 : ℝ)
  have hlog1 := HasDerivAt.comp_of_eq (hh₂ := Real.hasDerivAt_log h1mx_pos.ne') (hh := hc)
    (hy := rfl)
  have hlog2 := HasDerivAt.comp_of_eq (hh₂ := Real.hasDerivAt_log h2mx_pos.ne') (hh := hg)
    (hy := rfl)
  have hlog1' : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - x)⁻¹ * -1) x := hlog1
  have hlog2' : HasDerivAt (fun x : ℝ => Real.log (2 - x)) ((2 - x)⁻¹ * -1) x := hlog2
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb1 : HasDerivAt (fun x : ℝ => Real.logb 2 (1 - x)) (((1 - x)⁻¹ * -1) / Real.log 2) x :=
      by
    have heq : (fun x : ℝ => Real.logb 2 (1 - x)) = fun x => Real.log (1 - x) / Real.log 2 := by
      funext x; unfold Real.logb; rfl
    rw [heq]; exact hlog1'.div_const _
  have hlogb2 : HasDerivAt (fun x : ℝ => Real.logb 2 (2 - x)) (((2 - x)⁻¹ * -1) / Real.log 2) x :=
      by
    have heq : (fun x : ℝ => Real.logb 2 (2 - x)) = fun x => Real.log (2 - x) / Real.log 2 := by
      funext x; unfold Real.logb; rfl
    rw [heq]; exact hlog2'.div_const _
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) x := hasDerivAt_const x _
  have hsum := (hconst.add hlogb1).sub hlogb2
  have heqform : df1 =ᶠ[nhds x] fun x : ℝ => (1 : ℝ) + Real.logb 2 (1 - x) - Real.logb 2 (2 - x) :=
      by
    filter_upwards [eventually_lt_nhds hx1] with x' hx1'
    exact df1_eq hx1'
  have hval : (0 : ℝ) + ((1 - x)⁻¹ * -1) / Real.log 2 - ((2 - x)⁻¹ * -1) / Real.log 2 =
      -1 / (Real.log 2 * (1 - x) * (2 - x)) := by
    field_simp
    ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq heqform

/-- **`hasDerivAt_delta`**: `delta` has derivative `1/(20ln2·(2-x)³)`
at `x`, given `x < 2`. -/
private theorem hasDerivAt_delta {x : ℝ} (hx2 : x < 2) :
    HasDerivAt delta (1 / (20 * Real.log 2 * (2 - x) ^ 3)) x := by
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  have h2mx_ne : (2 : ℝ) - x ≠ 0 := h2mx_pos.ne'
  have hg : HasDerivAt (fun x : ℝ => (2 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (2 : ℝ)
  have hgsq0 := hg.mul hg
  have hgsq1 : HasDerivAt (fun x : ℝ => ((2 : ℝ) - x) * ((2 : ℝ) - x))
      ((-1 : ℝ) * (2 - x) + (2 - x) * (-1)) x := hgsq0
  have hgsq : HasDerivAt (fun x : ℝ => ((2 : ℝ) - x) ^ 2) (2 * (2 - x) * (-1)) x := by
    have heqf : (fun x : ℝ => ((2 : ℝ) - x) * (2 - x)) = fun x => ((2 : ℝ) - x) ^ 2 := by
      funext x; ring
    rw [heqf] at hgsq1
    have hveq : (-1 : ℝ) * (2 - x) + (2 - x) * (-1) = 2 * (2 - x) * (-1) := by ring
    rwa [hveq] at hgsq1
  have hgsq_ne : ((2 : ℝ) - x) ^ 2 ≠ 0 := by positivity
  have h0 := (hasDerivAt_const x (1 : ℝ)).fun_div hgsq hgsq_ne
  have heq0 : (0 * (2 - x) ^ 2 - 1 * (2 * (2 - x) * -1)) / ((2 - x) ^ 2) ^ 2 =
      2 / (2 - x) ^ 3 := by
    field_simp [h2mx_ne]
    ring
  rw [heq0] at h0
  have hscaled := h0.const_mul (1 / (40 * Real.log 2))
  have heqdelta : (fun x : ℝ => (1 / (40 * Real.log 2)) * (1 / (2 - x) ^ 2)) = delta := by
    funext x
    unfold delta
    rw [div_mul_div_comm, mul_comm (40 : ℝ) (Real.log 2)]
    norm_num
  rw [heqdelta] at hscaled
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2ne : Real.log 2 ≠ 0 := hln2pos.ne'
  have h2mx_cube_ne : ((2 : ℝ) - x) ^ 3 ≠ 0 := by positivity
  have hval : (1 / (40 * Real.log 2)) * (2 / (2 - x) ^ 3) = 1 / (20 * Real.log 2 * (2 - x) ^ 3) :=
      by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rwa [hval] at hscaled

/-- `x_of` has derivative `3/5` at any point. -/
private theorem hasDerivAt_xOf (y : ℝ) : HasDerivAt xOf (3 / 5 : ℝ) y := by
  have heq : xOf = fun y => (3 / 5 : ℝ) * y + (0.5454 : ℝ) := by funext y; unfold xOf; ring
  rw [heq]
  have h0 := (hasDerivAt_id y).const_mul (3 / 5 : ℝ)
  simpa using h0.add_const (0.5454 : ℝ)

/-- **`hasDerivAt_f1_x_of`**: `y ↦ f1 (x_of y) y` has derivative
`1 + (3/5)·df1 (x_of y)` at `y`, given `x_of y < 1`. -/
private theorem hasDerivAt_f1_xOf {y : ℝ} (hxy1 : xOf y < 1) :
    HasDerivAt (fun y => f1 (xOf y) y) (1 + 3 / 5 * df1 (xOf y)) y := by
  have hx_of' := hasDerivAt_xOf y
  have hg := hasDerivAt_two_sub_mul_binEntropyTwo hxy1
  have hgcomp0 := HasDerivAt.comp_of_eq (hh₂ := hg) (hh := hx_of') (hy := rfl)
  have hgcomp : HasDerivAt (fun y => (2 - xOf y) * binEntropyTwo (1 / (2 - xOf y)))
      ((df1 (xOf y) - 1) * (3 / 5)) y := hgcomp0
  have hsum1 := hx_of'.add hgcomp
  have hidy : HasDerivAt (fun y : ℝ => y) (1 : ℝ) y := hasDerivAt_id y
  have hsum2 := hsum1.add hidy
  have heqf1 : (fun y => f1 (xOf y) y) =
      fun y => xOf y + (2 - xOf y) * binEntropyTwo (1 / (2 - xOf y)) + y := by
    funext y; unfold f1; ring
  rw [heqf1]
  have hval : (3 / 5 : ℝ) + (df1 (xOf y) - 1) * (3 / 5) + 1 = 1 + 3 / 5 * df1 (xOf y) := by ring
  rwa [hval] at hsum2

/-- **`hasDerivAt_f2_x_of`**: `y ↦ f2 (x_of y) y` has derivative
`1 + (3/5)·(df1 (x_of y) + delta (x_of y))` at `y`, given `x_of y < 1`. -/
theorem hasDerivAt_f2_xOf {y : ℝ} (hxy1 : xOf y < 1) :
    HasDerivAt (fun y => f2 (xOf y) y)
      (1 + 3 / 5 * (df1 (xOf y) + delta (xOf y))) y := by
  have hf1y := hasDerivAt_f1_xOf hxy1
  have hx_of' := hasDerivAt_xOf y
  have h2mx_pos : (0 : ℝ) < 2 - xOf y := by linarith
  have hc : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) (xOf y) := by
    simpa using (hasDerivAt_id (xOf y)).const_sub (1 : ℝ)
  have hg : HasDerivAt (fun x : ℝ => (2 : ℝ) - x) (-1) (xOf y) := by
    simpa using (hasDerivAt_id (xOf y)).const_sub (2 : ℝ)
  have hq0 := hc.fun_div hg h2mx_pos.ne'
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / (2 - x)) (-1 / (2 - xOf y) ^ 2) (xOf y) := by
    have heq : (-1 * (2 - xOf y) - (1 - xOf y) * (-1)) / (2 - xOf y) ^ 2 =
        (-1 : ℝ) / (2 - xOf y) ^ 2 := by ring
    rwa [heq] at hq0
  have hqcomp0 := HasDerivAt.comp_of_eq (hh₂ := hq) (hh := hx_of') (hy := rfl)
  have hqcomp : HasDerivAt (fun y => (1 - xOf y) / (2 - xOf y))
      ((-1 / (2 - xOf y) ^ 2) * (3 / 5)) y := hqcomp0
  have hscaled := hqcomp.const_mul (1 / (40 * Real.log 2))
  have hsub := hf1y.sub hscaled
  have heqf2 : (fun y => f2 (xOf y) y) =
      fun y => f1 (xOf y) y - (1 / (40 * Real.log 2)) * ((1 - xOf y) / (2 - xOf y)) := by
    funext y; unfold f2; ring
  rw [heqf2]
  have hval : (1 + 3 / 5 * df1 (xOf y)) -
      (1 / (40 * Real.log 2)) * ((-1 / (2 - xOf y) ^ 2) * (3 / 5)) =
      1 + 3 / 5 * (df1 (xOf y) + delta (xOf y)) := by
    unfold delta
    have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h2mx_sq_pos : (0 : ℝ) < (2 - xOf y) ^ 2 := by positivity
    field_simp
    ring
  rwa [hval] at hsub

/-- **`D2f2_x_of`**: the second derivative of `y ↦ f2 (x_of y) y`. -/
noncomputable def d2f2XOf (y : ℝ) : ℝ :=
  9 / 25 * (-1 / (Real.log 2 * (1 - xOf y) * (2 - xOf y)) +
    1 / (20 * Real.log 2 * (2 - xOf y) ^ 3))

/-- `df1'(x) + delta'(x) < 0` for `x ∈ [3/4,1)`. -/
private theorem df1'_add_delta'_neg {x : ℝ} (hlo : (3 / 4 : ℝ) ≤ x) (hhi : x < 1) :
    -1 / (Real.log 2 * (1 - x) * (2 - x)) + 1 / (20 * Real.log 2 * (2 - x) ^ 3) < 0 := by
  have h1mx_pos : (0 : ℝ) < 1 - x := by linarith
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hA : (0 : ℝ) < Real.log 2 * (1 - x) * (2 - x) := by positivity
  have hlt : Real.log 2 * (1 - x) * (2 - x) < 20 * Real.log 2 * (2 - x) ^ 3 := by nlinarith
  have hrecip : (1 : ℝ) / (20 * Real.log 2 * (2 - x) ^ 3) < 1 / (Real.log 2 * (1 - x) * (2 - x)) :=
    one_div_lt_one_div_of_lt hA hlt
  have hne : (-1 : ℝ) / (Real.log 2 * (1 - x) * (2 - x)) = -(1 / (Real.log 2 * (1 - x) * (2 - x)))
      := by
    ring
  rw [hne]
  linarith [hrecip]

/-- **`D2f2_x_of_neg`**: `D2f2_x_of y < 0` for `y ∈ [0.341,3/4]`. -/
private theorem d2f2XOf_neg {y : ℝ} (hlo : (0.341 : ℝ) ≤ y) (hhi : y ≤ 3 / 4) : d2f2XOf y < 0 := by
  have hxlo : (3 / 4 : ℝ) ≤ xOf y := by unfold xOf; linarith
  have hxhi : xOf y < 1 := by unfold xOf; linarith
  unfold d2f2XOf
  nlinarith [df1'_add_delta'_neg hxlo hxhi]

/-- **`hasDerivAt_D2f2_x_of`**: the first derivative of `y ↦ f2 (x_of y) y`
(itself `hasDerivAt_f2_x_of`'s value, as a function of `y`) has
derivative `D2f2_x_of y` at `y`, given `x_of y < 1`. -/
private theorem hasDerivAt_d2f2XOf {y : ℝ} (hxy1 : xOf y < 1) :
    HasDerivAt (fun y => 1 + 3 / 5 * (df1 (xOf y) + delta (xOf y))) (d2f2XOf y) y := by
  have hx_of' := hasDerivAt_xOf y
  have hdf1' := hasDerivAt_df1 hxy1
  have hdelta' := hasDerivAt_delta (by linarith : xOf y < 2)
  have hdf1comp0 := HasDerivAt.comp_of_eq (hh₂ := hdf1') (hh := hx_of') (hy := rfl)
  have hdeltacomp0 := HasDerivAt.comp_of_eq (hh₂ := hdelta') (hh := hx_of') (hy := rfl)
  have hdf1comp : HasDerivAt (fun y => df1 (xOf y))
      (-1 / (Real.log 2 * (1 - xOf y) * (2 - xOf y)) * (3 / 5)) y := hdf1comp0
  have hdeltacomp : HasDerivAt (fun y => delta (xOf y))
      (1 / (20 * Real.log 2 * (2 - xOf y) ^ 3) * (3 / 5)) y := hdeltacomp0
  have hsum := hdf1comp.add hdeltacomp
  have hscaled := hsum.const_mul (3 / 5 : ℝ)
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) y := hasDerivAt_const y _
  have hfinal := hconst.add hscaled
  have hval : (0 : ℝ) + 3 / 5 * (-1 / (Real.log 2 * (1 - xOf y) * (2 - xOf y)) * (3 / 5) +
      1 / (20 * Real.log 2 * (2 - xOf y) ^ 3) * (3 / 5)) = d2f2XOf y := by
    unfold d2f2XOf
    ring
  rwa [hval] at hfinal

/-- **`continuousOn_f2_x_of`**: `y ↦ f2 (x_of y) y` is continuous on
`[0.341,3/4]`. -/
private theorem continuousOn_f2_xOf : ContinuousOn (fun y => f2 (xOf y) y) (Set.Icc (0.341 : ℝ) (3
    / 4))
    := by
  have hxof_cont : ContinuousOn xOf (Set.Icc (0.341 : ℝ) (3 / 4)) := by
    have heq : xOf = fun y => (3 / 5 : ℝ) * y + 0.5454 := by funext y; unfold xOf; ring
    rw [heq]
    exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
  have h2mxof_ne : ∀ y ∈ Set.Icc (0.341 : ℝ) (3 / 4), (2 : ℝ) - xOf y ≠ 0 := by
    intro y hy
    have hxy2 : xOf y < 2 := by unfold xOf; linarith [hy.2]
    linarith
  have hHcomp : ContinuousOn (fun y => binEntropyTwo (1 / (2 - xOf y))) (Set.Icc (0.341 : ℝ) (3 /
      4)) := by
    apply continuous_binEntropyTwo.comp_continuousOn
    exact continuousOn_const.div (continuousOn_const.sub hxof_cont) h2mxof_ne
  have hf1cont : ContinuousOn (fun y => f1 (xOf y) y) (Set.Icc (0.341 : ℝ) (3 / 4)) := by
    have heqf1 : (fun y => f1 (xOf y) y) =
        fun y => xOf y + y + (2 - xOf y) * binEntropyTwo (1 / (2 - xOf y)) := by
      funext y; unfold f1; ring
    rw [heqf1]
    exact (hxof_cont.add continuousOn_id).add ((continuousOn_const.sub hxof_cont).mul hHcomp)
  have hqcont : ContinuousOn (fun y => (1 - xOf y) / (2 - xOf y)) (Set.Icc (0.341 : ℝ) (3 / 4)) :=
    (continuousOn_const.sub hxof_cont).div (continuousOn_const.sub hxof_cont) h2mxof_ne
  have heqf2 : (fun y => f2 (xOf y) y) =
      fun y => f1 (xOf y) y - (1 / (40 * Real.log 2)) * ((1 - xOf y) / (2 - xOf y)) := by
    funext y; unfold f2; ring
  rw [heqf2]
  exact hf1cont.sub (continuousOn_const.mul hqcont)

/-- **`concaveOn_f2_x_of`**: `y ↦ f2 (x_of y) y` is concave on
`[0.341,3/4]`. -/
theorem concaveOn_f2_xOf : ConcaveOn ℝ (Set.Icc (0.341 : ℝ) (3 / 4)) (fun y => f2 (xOf y) y) := by
  have hD : Convex ℝ (Set.Icc (0.341 : ℝ) (3 / 4)) := convex_Icc _ _
  have hint : interior (Set.Icc (0.341 : ℝ) (3 / 4)) = Set.Ioo (0.341 : ℝ) (3 / 4) := interior_Icc
  apply concaveOn_of_hasDerivWithinAt2_nonpos hD
    (f' := fun y => 1 + 3 / 5 * (df1 (xOf y) + delta (xOf y))) (f'' := d2f2XOf)
    continuousOn_f2_xOf
  · intro y hy
    rw [hint] at hy
    have hxy1 : xOf y < 1 := by unfold xOf; linarith [hy.2]
    exact (hasDerivAt_f2_xOf hxy1).hasDerivWithinAt
  · intro y hy
    rw [hint] at hy
    have hxy1 : xOf y < 1 := by unfold xOf; linarith [hy.2]
    exact (hasDerivAt_d2f2XOf hxy1).hasDerivWithinAt
  · intro y hy
    rw [hint] at hy
    exact (d2f2XOf_neg hy.1.le hy.2.le).le

end CGMS

end TheProofF2XOfConcave

/-!
### The inequality `appendixA4`

Lean counterpart of `The_Proof.thy` lines 840–845 ("Claims A.2–A.4"): `f2 (x_of y) y ≤ 2 - 1/2^11`
for `y ∈ [0.341, 3/4]`.
-/

section TheProofA4

namespace CGMS

/-! The integer inequalities below are checked with `decide +kernel`: the kernel evaluates
`Nat.pow`, `Nat.mul` and `Nat.ble` with GMP arithmetic, so each check takes about 10 ms
(measured on the pinned toolchain). `norm_num` does not evaluate powers with exponents above
256 unless `exponentiation.threshold` is raised, which the gates forbid. -/

/-- `logb₂(3125/3697) ≥ -65/268`, via `3125^268·2^65 ≥ 3697^268`. -/
private theorem logb_u0_ge : Real.logb 2 ((3125 : ℝ) / 3697) ≥ -65 / 268 := by
  have := neg_le_logb_div_of_pow_le (a := 3125) (b := 3697) (m := 65) (n := 268)
    (by decide +kernel)
  push_cast at this
  linarith

/-- `logb₂(572/3697) ≥ -35/13`, via `572^13·2^35 ≥ 3697^13`. -/
private theorem logb_q0_ge : Real.logb 2 ((572 : ℝ) / 3697) ≥ -35 / 13 := by
  have := neg_le_logb_div_of_pow_le (a := 572) (b := 3697) (m := 35) (n := 13)
    (by decide +kernel)
  push_cast at this
  linarith

/-- `logb₂(572/3697) ≤ -778/289`, via `572^289·2^778 ≤ 3697^289`. -/
private theorem logb_q0_le : Real.logb 2 ((572 : ℝ) / 3697) ≤ -778 / 289 := by
  have := logb_div_le_neg_of_pow_le (a := 572) (b := 3697) (m := 778) (n := 289)
    (by decide +kernel)
  push_cast at this
  linarith

/-- **`f2_y0_le`**: `f2 (x_of y0) y0 ≤ 1340884593529557277/670671341941325000`
at `y0 = 0.4526`. -/
theorem f2_y0_le : f2 (xOf (4526 / 10000 : ℝ)) (4526 / 10000 : ℝ) ≤
    1340884593529557277 / 670671341941325000 := by
  have hxy0 : xOf (4526 / 10000 : ℝ) = 2553 / 3125 := by unfold xOf; norm_num
  have h2mx : (2 : ℝ) - 2553 / 3125 = 3697 / 3125 := by norm_num
  have hinv : (1 : ℝ) / (2 - 2553 / 3125) = 3125 / 3697 := by rw [h2mx]; norm_num
  have h1mu : (1 : ℝ) - 3125 / 3697 = 572 / 3697 := by norm_num
  unfold f2 f1
  rw [hxy0, hinv]
  unfold binEntropyTwo
  rw [h1mu, h2mx]
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hterm3_ge' : (2234375000 : ℝ) / 400400801159 ≤ (572 : ℝ) / 3697 / (40 * Real.log 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hln2lt]
  have h1 := logb_u0_ge
  have h2 := logb_q0_ge
  have hbridge : (1 : ℝ) / (40 * Real.log 2) * ((1 - 2553 / 3125) / (3697 / 3125)) =
      (572 : ℝ) / 3697 / (40 * Real.log 2) := by
    rw [show ((1 : ℝ) - 2553 / 3125) / (3697 / 3125) = 572 / 3697 from by norm_num]
    ring
  rw [hbridge]
  nlinarith [h1, h2, hterm3_ge']

/-- **`Df2gy_nonneg`**: `0 ≤ 1 + (3/5)·(df1 (x_of y0) + delta (x_of y0))`
at `y0 = 0.4526`. -/
theorem df2gy_nonneg :
    (0 : ℝ) ≤ 1 + 3 / 5 * (df1 (xOf (4526 / 10000 : ℝ)) + delta (xOf (4526 / 10000 : ℝ))) := by
  have hxy0 : xOf (4526 / 10000 : ℝ) = 2553 / 3125 := by unfold xOf; norm_num
  rw [hxy0]
  have h2mx : (2 : ℝ) - 2553 / 3125 = 3697 / 3125 := by norm_num
  have hdf1eq : df1 ((2553 : ℝ) / 3125) = 1 + Real.logb 2 (572 / 3697) := by
    unfold df1
    rw [h2mx,
        show (2 : ℝ) * ((1 - 2553 / 3125) / (3697 / 3125)) = 2 * (572 / 3697) from by norm_num,
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rw [hdf1eq]
  unfold delta
  rw [h2mx]
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hq0ge := logb_q0_ge
  have hdelta_ge : (1 : ℝ) / 39 ≤ 1 / (Real.log 2 * 40 * (3697 / 3125 : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hln2lt]
  nlinarith [hq0ge, hdelta_ge]

/-- **`Df2gy_le`**: `1 + (3/5)·(df1 (x_of y0) + delta (x_of y0)) ≤
10820833173209402/45632152413452837005` at `y0 = 0.4526`. -/
theorem df2gy_le :
    1 + 3 / 5 * (df1 (xOf (4526 / 10000 : ℝ)) + delta (xOf (4526 / 10000 : ℝ))) ≤
      (10820833173209402 : ℝ) / 45632152413452837005 := by
  have hxy0 : xOf (4526 / 10000 : ℝ) = 2553 / 3125 := by unfold xOf; norm_num
  rw [hxy0]
  have h2mx : (2 : ℝ) - 2553 / 3125 = 3697 / 3125 := by norm_num
  have hdf1eq : df1 ((2553 : ℝ) / 3125) = 1 + Real.logb 2 (572 / 3697) := by
    unfold df1
    rw [h2mx,
        show (2 : ℝ) * ((1 - 2553 / 3125) / (3697 / 3125)) = 2 * (572 / 3697) from by norm_num,
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rw [hdf1eq]
  unfold delta
  rw [h2mx]
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hq0le := logb_q0_le
  have hdelta_le : (1 : ℝ) / (Real.log 2 * 40 * (3697 / 3125 : ℝ) ^ 2) ≤
      2441406250000000 / 94738032692289627 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hln2gt]
  nlinarith [hq0le, hdelta_le]

/-- **`A4`**: `f2 (x_of y) y ≤ 2 - 1/2^11` for `y ∈ [0.341,3/4]`. Lean
counterpart of Isabelle's `A4` (`The_Proof.thy` lines 840–845). -/
private theorem appendixA4 {y : ℝ} (hy0 : 0.341 ≤ y) (hy34 : y ≤ 3 / 4) : f2 (xOf y) y ≤ 2 - 1 / 2
    ^ 11 :=
    by
  have hxy1 : xOf (4526 / 10000 : ℝ) < 1 := by unfold xOf; norm_num
  have := le_add_of_concaveOn_hasDerivAt concaveOn_f2_xOf (hasDerivAt_f2_xOf hxy1)
    ⟨by norm_num, by norm_num⟩ ⟨hy0, hy34⟩ df2gy_nonneg df2gy_le le_rfl (by norm_num)
    (c := 10820833173209402 / 45632152413452837005 * (3 / 4 - 4526 / 10000)) (by norm_num)
    (by norm_num)
  beta_reduce at this
  linarith [f2_y0_le]

end CGMS

end TheProofA4

/-!
### Observation A.1: `gg_increasing`

Lean counterpart of `The_Proof.thy` lines 560–571 ("the monster calculation from appendix A",
Observation A.1): `gg` is increasing in its first argument. This is a self-contained algebraic
monotonicity statement and needs no derivatives, unlike `hasDerivAt_f1`, `hasDerivAt_f2` and
`antimono_on_ff`.
-/

section TheProofGGIncreasing

namespace CGMS

/-- **`gg_increasing`**: `gg` is increasing in its first argument.
Lean counterpart of `The_Proof.thy` lines 564–571. -/
theorem gg_increasing {x x' y : ℝ} (hxx' : x ≤ x') (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gg x y ≤ gg x' y := by
  rw [gg_eq, gg_eq]
  have hlog53nn : (0 : ℝ) ≤ Real.logb 2 (5 / 3) := Real.logb_nonneg (by norm_num) (by norm_num)
  have hterm1 : x * Real.logb 2 (5 / 3) ≤ x' * Real.logb 2 (5 / 3) :=
    mul_le_mul_of_nonneg_right hxx' hlog53nn
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · rw [← hy0]
    simp
    linarith [hterm1]
  · have harg : 2 * (x + y) / (5 * y) ≤ 2 * (x' + y) / (5 * y) :=
      div_le_div_of_nonneg_right (by linarith [hxx']) (by linarith [hypos])
    have hargpos : (0 : ℝ) < 2 * (x + y) / (5 * y) := by positivity
    have hlogmono : Real.logb 2 (2 * (x + y) / (5 * y)) ≤ Real.logb 2 (2 * (x' + y) / (5 * y)) :=
      Real.logb_le_logb_of_le (by norm_num) hargpos harg
    have hterm2 : y * Real.logb 2 (2 * (x + y) / (5 * y)) ≤
        y * Real.logb 2 (2 * (x' + y) / (5 * y)) :=
      mul_le_mul_of_nonneg_left hlogmono hy
    linarith [hterm1, hterm2]

end CGMS

end TheProofGGIncreasing

/-!
### The bound `lemma_123`

Lean counterpart of `The_Proof.thy` lines 869–893 ("the truly horrible Lemma 12.3"): the double
supremum `⨆ x∈[0,1]. ⨆ y∈[0,3/4]. ffGG (2/5) x y ≤ 2 - δ` for `δ ≤ 1/2^11`, assembling
`gg_increasing`, `antimono_on_ff`, `appendixA2`, `appendixA3` and `appendixA4`. This is the payoff
of the whole "monster
calculation from appendix A".
-/

section TheProofLemma123

namespace CGMS

/-- **`ffGGSupY_le`**: an upper bound `B` for `ffGG μ x y+η` at every
`y∈[0,3/4]` (with `x` fixed) upper-bounds `ffGGSupY μ x η`. -/
theorem ffGGSupY_le {μ x η B : ℝ}
    (h : ∀ y ∈ Set.Icc (0 : ℝ) (3 / 4), ffGG μ x y + η ≤ B) : ffGGSupY μ x η ≤ B := by
  have := Set.nonempty_Icc_subtype (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  apply ciSup_le
  rintro y
  exact h y.val y.property

/-- **`ffGGSup_le`**: an upper bound `B` for `ffGGSupY μ x η` at every
`x∈[0,1]` upper-bounds `ffGGSup μ η`. -/
theorem ffGGSup_le {μ η B : ℝ} (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ffGGSupY μ x η ≤ B) :
    ffGGSup μ η ≤ B := by
  apply ciSup_le
  rintro x
  exact h x.val x.property

/-- **`lemma_123`**: `ffGGSup (2/5) 0 ≤ 2-δ` for `δ ≤ 1/2^11`. Lean
counterpart of Isabelle's `123` (`The_Proof.thy` lines 869–893). -/
theorem lemma_123 {δ : ℝ} (hδ : δ ≤ 1 / 2 ^ 11) : ffGGSup (2 / 5) 0 ≤ 2 - δ := by
  apply ffGGSup_le
  intro x hx
  apply ffGGSupY_le
  intro y hy
  simp only [add_zero]
  have hmin : min (ff x y) (gg x y) ≤ 2 - 1 / 2 ^ 11 := by
    by_cases hcase : x ≤ xOf y
    · have hgg_mono : gg x y ≤ gg (xOf y) y := gg_increasing hcase hx.1 hy.1
      have hA2 := appendixA2 hy.1 hy.2
      exact le_trans (min_le_right _ _) (le_trans hgg_mono hA2)
    · push Not at hcase
      have hxof_mem : xOf y ∈ Set.Icc (1 / 2 : ℝ) 1 := xOf_mapsTo ⟨hy.1, hy.2⟩
      have hx_mem : x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hxof_mem.1], hx.2⟩
      have hff_mono : ff x y ≤ ff (xOf y) y :=
        antimono_on_ff y hxof_mem hx_mem hcase.le
      have hffxof_le : ff (xOf y) y ≤ 2 - 1 / 2 ^ 11 := by
        by_cases hxof34 : xOf y < 3 / 4
        · have heq : ff (xOf y) y = f1 (xOf y) y := by unfold ff; rw [ite_eq_left hxof34]
          have hy0341 : y ≤ (0.341 : ℝ) := by unfold xOf at hxof34; linarith
          rw [heq]
          exact appendixA3 hy.1 hy0341
        · push Not at hxof34
          have heq : ff (xOf y) y = f2 (xOf y) y := by unfold ff; rw [ite_eq_right (by linarith)]
          have hy0341 : (0.341 : ℝ) ≤ y := by unfold xOf at hxof34; linarith
          rw [heq]
          exact appendixA4 hy0341 hy.2
      exact le_trans (min_le_left _ _) (le_trans hff_mono hffxof_le)
  unfold ffGG
  apply max_le (by linarith)
  exact le_trans hmin (by linarith)

end CGMS

end TheProofLemma123

/-!
### `Aux_1_1` and `Main_1_1`

Lean counterpart of `The_Proof.thy` lines 913–986: `Aux_1_1` and `Main_1_1`, the target theorem
(Theorem 1.1).
-/

section TheProofMain11

namespace CGMS

open SimpleGraph

/-- `ffGGSup μ η ≤ ffGGSup μ 0 + η`: shifting every term of the double
supremum by a constant `η` shifts the supremum by `η`. -/
theorem ffGGSup_le_add_eta {μ η : ℝ} : ffGGSup μ η ≤ ffGGSup μ 0 + η := by
  apply ffGGSup_le
  intro x hx
  apply ffGGSupY_le
  intro y hy
  have h := le_ffGGSup_of_point (μ := μ) (η := (0 : ℝ)) hx.1 hx.2 hy.1 hy.2
  simp only [add_zero] at h
  linarith [h]

/-- **`logb_ramseyNumber_div_le_of_sizeConditions`**: `logb₂(RN k k)/k ≤ 2-δ'` where `δ' =
1/2^11-1/2^18`,
given `logb_ramseyNumber_div_le_ffGGSup`'s full hypothesis list specialized to `μ=2/5`,
`η=1/2^18`, `η'=1/2^19`. Lean counterpart of Isabelle's `Aux_1_1`
(`The_Proof.thy` lines 916–950). -/
private theorem logb_ramseyNumber_div_le_of_sizeConditions (basis : BookBasis) (k : ℕ)
    (hsize : SizeConditions basis (2 / 5) (1 / 2 ^ 19) k) :
    Real.logb 2 (ramseyNumber ![k, k] : ℝ) / k ≤ 2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ) := by
  have hfrom111 := logb_ramseyNumber_div_le_ffGGSup basis k (2 / 5) (1 / 2 ^ 18) (1 / 2 ^ 19)
    (by norm_num) (le_refl _) (by norm_num) (by norm_num) (by norm_num) hsize
  have hsupbound : ffGGSup (2 / 5 : ℝ) (1 / 2 ^ 18) ≤ ffGGSup (2 / 5 : ℝ) 0 + 1 / 2 ^ 18 :=
    ffGGSup_le_add_eta
  have hl123 : ffGGSup (2 / 5 : ℝ) 0 ≤ 2 - (1 / 2 ^ 11 : ℝ) := lemma_123 (le_refl _)
  linarith [hfrom111, hsupbound, hl123]

/-- The key numeric fact behind `ramseyNumber_diag_le_of_sizeConditions`: `(2-δ')·ln2 ≤ ln(4-ε)` for
`δ'=1/2^11-1/2^18`, `ε=1/2000`. -/
private theorem two_pow_two_sub_delta_le :
    (2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ)) * Real.log 2 ≤ Real.log (4 - 1 / 2000 : ℝ) := by
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have h4mepos : (0 : ℝ) < 4 - (1 / 2000 : ℝ) := by norm_num
  have hratpos : (0 : ℝ) < (4 : ℝ) / (4 - 1 / 2000) := by positivity
  have hlogdiv : Real.log ((4 : ℝ) / (4 - 1 / 2000)) = Real.log 4 - Real.log (4 - 1 / 2000) :=
    Real.log_div (by norm_num) (by norm_num)
  have hlogle : Real.log ((4 : ℝ) / (4 - 1 / 2000)) ≤ (4 : ℝ) / (4 - 1 / 2000) - 1 :=
    Real.log_le_sub_one_of_pos hratpos
  have hval : (4 : ℝ) / (4 - 1 / 2000) - 1 = 1 / 7999 := by norm_num
  rw [hval] at hlogle
  have hbound : (1 : ℝ) / 7999 ≤ (127 / 262144 : ℝ) * Real.log 2 := by nlinarith [hln2gt]
  have hcombined : Real.log 4 - Real.log (4 - (1 / 2000 : ℝ)) ≤ (127 / 262144 : ℝ) * Real.log 2 :=
      by
    rw [← hlogdiv]; linarith [hlogle, hbound]
  rw [hlog4] at hcombined
  have hδeq : (2 : ℝ) - (1 / 2 ^ 11 - 1 / 2 ^ 18) = 2 - 127 / 262144 := by norm_num
  rw [hδeq]
  linarith [hcombined]

/-- **`ramseyNumber_diag_le_of_sizeConditions`**: `RN k k ≤ (4-1/2000)^k`, given the same hypothesis
list as `logb_ramseyNumber_div_le_of_sizeConditions`. Lean counterpart of Isabelle's `Main_1_1`
(`The_Proof.thy` lines 952–986), Theorem 1.1, stated conditionally (see the section docstring);
the unconditional form is `ramsey_diagonal_exp_improvement`. -/
theorem ramseyNumber_diag_le_of_sizeConditions (basis : BookBasis) (k : ℕ)
    (hsize : SizeConditions basis (2 / 5) (1 / 2 ^ 19) k) :
    (ramseyNumber ![k, k] : ℝ) ≤ (4 - 1 / 2000 : ℝ) ^ k := by
  have haux := logb_ramseyNumber_div_le_of_sizeConditions basis k hsize
  have hk16 := hsize.hk16
  have hkpos : 0 < k := by omega
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hRNpos : 0 < ramseyNumber ![k, k] := ramseyNumber_pos hkpos hkpos
  have hlog_le : Real.logb 2 (ramseyNumber ![k, k] : ℝ) ≤ (2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ)) * k
      := by
    rw [div_le_iff₀ hkposR] at haux
    linarith [haux]
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le2 : Real.log (ramseyNumber ![k, k] : ℝ) ≤
      (2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ)) * k * Real.log 2 := by
    have heq : Real.logb 2 (ramseyNumber ![k, k] : ℝ) = Real.log (ramseyNumber ![k, k] : ℝ) /
        Real.log 2 :=
      rfl
    rw [heq, div_le_iff₀ hln2pos] at hlog_le
    linarith [hlog_le]
  have hkey := two_pow_two_sub_delta_le
  have hstep : (2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ)) * k * Real.log 2 ≤
      (k : ℝ) * Real.log (4 - 1 / 2000 : ℝ) :=
    calc (2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ)) * k * Real.log 2
        = (k : ℝ) * ((2 - (1 / 2 ^ 11 - 1 / 2 ^ 18 : ℝ)) * Real.log 2) := by ring
      _ ≤ (k : ℝ) * Real.log (4 - 1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hkey hkposR.le
  have hlog_le3 : Real.log (ramseyNumber ![k, k] : ℝ) ≤ (k : ℝ) * Real.log (4 - 1 / 2000 : ℝ) :=
    le_trans hlog_le2 hstep
  have hlog_pow : (k : ℝ) * Real.log (4 - 1 / 2000 : ℝ) = Real.log ((4 - 1 / 2000 : ℝ) ^ k) := by
    rw [Real.log_pow]
  rw [hlog_pow] at hlog_le3
  have h4mepow_pos : (0 : ℝ) < (4 - 1 / 2000 : ℝ) ^ k := by positivity
  exact (Real.log_le_log_iff (by exact_mod_cast hRNpos) h4mepow_pos).mp hlog_le3

end CGMS

end TheProofMain11


section Main11HxsmallAssembly

/-!
### The unconditional exponential improvement

This section proves `hxsmall` and the unconditional exponential improvement
`R(k, k) ≤ (4 - 1/2000) ^ k` for all large `k`. It shows `BigCloser101 basisHalf (k - t) k` on the
range relevant to `hxsmall` (`closer101_of`), deduces `eventually_hxsmall`, and obtains
`ramsey_diagonal_exp_improvement` by instantiating `ramseyNumber_diag_le_of_sizeConditions` with
`basisHalf`, once every
hypothesis has been discharged by the eventual-validity lemmas of `CGMS/Main/SizeConditions.lean`
and
`CGMS/Main/Numerics.lean`.
-/

open Filter Topology
namespace CGMS

open SimpleGraph

/-- `Big101a k` holds for `k ≥ 400`. -/
private theorem big101a_of {k : ℕ} (hk : 400 ≤ k) : Big101a k := by
  unfold Big101a
  have hkR : (400 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := Nat.div_add_mod k 10
  have h2 := Nat.mod_lt k (show 10 > 0 by norm_num)
  have h3 : ((k / 10 : ℕ) : ℝ) * 10 + ((k % 10 : ℕ) : ℝ) = k := by
    have : k / 10 * 10 + k % 10 = k := by omega
    exact_mod_cast this
  have h4 : ((k % 10 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp h2
  have hx : (0 : ℝ) ≤ ((k / 10 : ℕ) : ℝ) * 2 - (k:ℝ) / 200 := by nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hx2 : (76 : ℝ) ≤ ((k / 10 : ℕ) : ℝ) * 2 - (k:ℝ) / 200 := by nlinarith
  nlinarith

/-- `Big101b k` holds for `k ≥ 200`. -/
private theorem big101b_of {k : ℕ} (hk : 200 ≤ k) : Big101b k := by
  unfold Big101b
  have hkR : (200 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith


/-- `BigCloser101 basisHalf l k` holds for all large `k` and all `l` with `k / 100 < l` and `4 * l ≤
k`. -/
theorem closer101_of : ∃ K0 : ℕ, ∀ k l : ℕ, K0 ≤ k → (k : ℝ) / 100 < l → 4 * l ≤ k →
    BigCloser101 basisHalf l k := by
  obtain ⟨Nu, hU⟩ := eventually_uniform_big (μ0 := 1 / 40000) (μ1 := 1 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨Nf, hF⟩ := eventually_bigFar93Numeric (μ0 := 1 / 40000) (by norm_num)
  obtain ⟨No, hO⟩ := eventually_ok95 (μ0 := 1 / 40000) (by norm_num)
  obtain ⟨Nb, hB⟩ := eventually_main11_all_but_hxsmall
  refine ⟨max (max (30000 * Nu + 30000) (max Nf No)) (max Nb 1000), fun k l hk hl hl4 => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨⟨hk1, hk2, hk3⟩, hk4, hk5⟩ := hk
  have hkR : (30000 * (Nu:ℝ) + 30000) ≤ k := by exact_mod_cast hk1
  have hk400 : (1000 : ℝ) ≤ k := by exact_mod_cast hk5
  have hl4R : 4 * (l:ℝ) ≤ k := by exact_mod_cast hl4
  have hlR : (k:ℝ) < 100 * l := by linarith only [hl]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23⟩ := hB k hk4
  have hguard : (k:ℝ) / 30000 ≤ CloserGuard l k := by
    unfold CloserGuard
    have hg : (1 : ℝ) / 101 ≤ (l:ℝ) / ((k:ℝ) + l) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hlR]
    have hm : (1 : ℝ) / 101 ≤ min ((l:ℝ) / ((k:ℝ) + l)) (7 / 100) := le_min hg (by norm_num)
    have : (4 / 11 : ℝ) * (1 / 101) * ((k:ℝ) / 100) ≤ 4 / 11 * min ((l:ℝ) / ((k:ℝ) + l)) (7 / 100)
        * l := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hl.le
        (by positivity) (by positivity)
    linarith only [this, hk400]
  have h9 : 9 ≤ l := by
    have : (9 : ℝ) ≤ l := by linarith only [hlR, hk400]
    exact_mod_cast this
  refine ⟨h9, numericExpOneTwentieth, numericLogBound, monoLogstir, b15, b17, b7, b18, b19, b20,
    b8, b9, b10, b2, big101a_of (by omega), big101b_of (by omega), numericLog10,
        numericGamfOneFifth,
    numericGamfX320, ?_⟩
  have key : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      Nu ≤ l - m ∧ (1 / 40000 : ℝ) ≤ ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) ∧
        ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) ≤ 1 / 5 := by
    intro m _ hg
    have hg' : (k:ℝ) / 30000 ≤ ((l - m : ℕ) : ℝ) := hguard.trans hg
    have hle : ((l - m : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.sub_le l m
    have hpos : (0 : ℝ) < ((l - m : ℕ) : ℝ) := by linarith only [hg', hk400]
    refine ⟨?_, ?_, ?_⟩
    · have : (Nu:ℝ) ≤ ((l - m : ℕ) : ℝ) := by linarith only [hkR, hg']
      exact_mod_cast this
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hg', hpos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hle, hl4R]
  have U : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigBlue41 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigRed51 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigRed53 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigY65Bblue (l - m) ∧ Book.BigX72 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m)
          ∧
      BigX75 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigX71 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigZZ81 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) := by
    intro m hm hg
    obtain ⟨a, b, c⟩ := key m hm hg
    exact hU _ a _ b c
  have hε := b11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm hg; exact (U m hm hg).2.2.2.2.2.1
  · intro m hm hg; exact (U m hm hg).2.2.1
  · intro m hm hg; exact (U m hm hg).1
  · intro m hm hg; exact (U m hm hg).2.2.2.2.2.2.2
  · intro m hm hg; exact (U m hm hg).2.2.2.1
  · intro m hm hg; exact (U m hm hg).2.2.2.2.2.2.1
  · intro m hm hg
    obtain ⟨-, b, c⟩ := key m hm hg
    exact hF k hk2 _ b c
  · intro m hm hg
    obtain ⟨-, b, -⟩ := key m hm hg
    exact (hO k hk3 _ b).1
  · intro m hm hg h10
    obtain ⟨-, b, -⟩ := key m hm hg
    exact (hO k hk3 _ b).2 h10
  · intro m hm hg B hb hBk hBl hBμ
    refine book_clause basisHalf B hb ?_ ?_
    · rw [hBμ, hBl]; exact (U m hm hg).2.2.1
    · rw [hBk, basisHalf_p0Min]; exact hε


/-- **`Far_9_1`, unconditional.** For every `γ₀ > 0` there is `L` such that for all `l ≥ L` and
all `k` with `γ₀ ≤ γ ≤ 1/10`, where `γ = l/(k+l)`, `R(k,l) ≤ exp(-γk/20 + 1)·C(k+l,l)`. The size
hypotheses of `ramseyNumber_le_exp_mul_choose_far` are discharged uniformly in the density, with
`basis = basisHalf`. -/
theorem far91_of {γ₀ : ℝ} (hγ₀ : 0 < γ₀) : ∃ L : ℕ, ∀ k l : ℕ, L ≤ l →
    γ₀ ≤ (l : ℝ) / ((k : ℝ) + l) → (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 10 →
    (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 20) * k + 1) * ((k + l).choose l : ℝ) := by
  set g : ℝ := min γ₀ (1 / 10) with hgdef
  have hg0 : 0 < g := lt_min hγ₀ (by norm_num)
  have hg10 : g ≤ 1 / 10 := min_le_right _ _
  have hμ0 : 0 < g ^ 2 / 2 := by positivity
  obtain ⟨Nu, hU⟩ := eventually_uniform_big hμ0 (μ1 := 1 / 5)
    (by nlinarith only [hg0, hg10]) (by norm_num)
  obtain ⟨Nf, hF⟩ := eventually_bigFar93Numeric hμ0
  obtain ⟨No, hO⟩ := eventually_ok95 hμ0
  obtain ⟨Nb, hB⟩ := eventually_main11_all_but_hxsmall
  refine ⟨max (max (max Nu Nf) (max No Nb)) (max 3 ⌈2 * (Nu : ℝ) / g⌉₊),
    fun k l hl hγ hγ10 => ?_⟩
  simp only [max_le_iff] at hl
  obtain ⟨⟨⟨-, hlf⟩, hlo, hlb⟩, hl3, hlc⟩ := hl
  -- `γ ≤ 1/10` forces `9 l ≤ k`, so `k` is as large as `l`.
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hkl : 9 * (l : ℝ) ≤ k := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hγ10
    linarith only [hγ10]
  have hlk : l ≤ k := by
    have : (l : ℝ) ≤ k := by linarith only [hkl, hlpos]
    exact_mod_cast this
  have hγg : g ≤ (l : ℝ) / ((k : ℝ) + l) := (min_le_left _ _).trans hγ
  have hlc' : 2 * (Nu : ℝ) / g ≤ l := (Nat.le_ceil _).trans (by exact_mod_cast hlc)
  obtain ⟨b1, b2, -, -, -, -, b7, b8, b9, b10, b11, -, -, -, b15, -, b17, b18, b19, b20, -, -,
    -⟩ := hB k (hlb.trans hlk)
  -- The smaller instances `(l - m, k)` allowed by the guard have density in `[g²/2, 1/5]`
  -- and size at least `Nu`.
  have key : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) →
      Nu ≤ l - m ∧ g ^ 2 / 2 ≤ ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) ∧
        ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) ≤ 1 / 5 := by
    intro m _ hguard
    set l' : ℝ := ((l - m : ℕ) : ℝ)
    set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
    have hkpos : (0 : ℝ) < k + l := by positivity
    have hl'le : l' ≤ l := Nat.cast_le.mpr (Nat.sub_le l m)
    have hguard' : 10 / 11 * γ * l ≤ l' := hguard
    have hγl : g * l ≤ γ * l := mul_le_mul_of_nonneg_right hγg hlpos.le
    have hgl : 0 < g * l := mul_pos hg0 hlpos
    have hl'pos : 0 < l' := by linarith only [hguard', hγl, hgl]
    refine ⟨?_, ?_, ?_⟩
    · have hNu : (Nu : ℝ) ≤ l' := by
        have h2 : 2 * (Nu : ℝ) ≤ g * l := by
          rw [div_le_iff₀ hg0] at hlc'
          linarith only [hlc']
        linarith only [h2, hguard', hγl, hgl]
      exact Nat.cast_le.mp hNu
    · -- `l' / (k + l') ≥ l' / (k + l) ≥ (10/11) γ² ≥ g² / 2`.
      have h1 : l' / ((k : ℝ) + l) ≤ l' / ((k : ℝ) + l') :=
        div_le_div_of_nonneg_left hl'pos.le (by positivity) (add_le_add_right hl'le _)
      have hdenominator : γ * ((k : ℝ) + l) = l := by rw [hγdef]; field_simp
      have h2 : 10 / 11 * γ * γ ≤ l' / ((k : ℝ) + l) := by
        rwa [le_div_iff₀ hkpos, mul_assoc, hdenominator]
      have h3 : g ^ 2 / 2 ≤ 10 / 11 * γ * γ := by
        have hsquare := (sq_le_sq₀ hg0.le (hg0.le.trans hγg)).2 hγg
        linarith only [hsquare, sq_nonneg γ]
      exact h3.trans (h2.trans h1)
    · have h1 : l' / ((k : ℝ) + l') ≤ γ := by
        rw [hγdef, div_le_div_iff₀ (by positivity) hkpos]
        linarith only [mul_le_mul_of_nonneg_right hl'le (Nat.cast_nonneg k)]
      linarith only [h1, hγ10]
  have hp0min91 : basisHalf.p0Min ≤ 1 - (1 / 10) * (1 + 1 / 15) := by
    rw [basisHalf_p0Min]; norm_num
  refine ramseyNumber_le_exp_mul_choose_far l k (by omega) hγ10 basisHalf hp0min91
      numericExpOneTwentieth numericLogBound
    { mono := monoLogstir, ineq85 := b15, hub := b17, hk16 := b7, big39 := b18, big42a := b19,
      big42b := b20, bigY62_1 := b8, bigY62_2 := b9, big13 := b10, hp0Min := b2 }
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m hm hg; obtain ⟨a, b, c⟩ := key m hm hg; exact (hU _ a _ b c).2.2.2.2.2.1
  · intro m hm hg; obtain ⟨a, b, c⟩ := key m hm hg; exact (hU _ a _ b c).2.2.1
  · intro m hm hg; obtain ⟨a, b, c⟩ := key m hm hg; exact (hU _ a _ b c).1
  · intro m hm hg; obtain ⟨a, b, c⟩ := key m hm hg; exact (hU _ a _ b c).2.2.2.2.2.2.2
  · intro m hm hg; obtain ⟨a, b, c⟩ := key m hm hg; exact (hU _ a _ b c).2.2.2.1
  · intro m hm hg; obtain ⟨a, b, c⟩ := key m hm hg; exact (hU _ a _ b c).2.2.2.2.2.2.1
  · intro m hm hg; obtain ⟨-, b, c⟩ := key m hm hg; exact hF k (hlf.trans hlk) _ b c
  · intro m hm hg; obtain ⟨-, b, -⟩ := key m hm hg; exact (hO k (hlo.trans hlk) _ b).1
  · intro m hm hg B hb hBk hBl hBμ
    obtain ⟨a, b, c⟩ := key m hm hg
    refine book_clause basisHalf B hb ?_ ?_
    · rw [hBμ, hBl]; exact (hU _ a _ b c).2.2.1
    · rw [hBk, basisHalf_p0Min]; exact b11

/-- **The uniform size conditions for Paulson's `Closer_10_1`.** For every `γ₀ > 0` there is `L`
such that `BigCloser101 basisHalf l k` holds for all `l ≥ L` and all `k) with
`γ₀ ≤ l/(k+l) ≤ 1/5`. -/
theorem closer101_of_ge {γ₀ : ℝ} (hγ₀ : 0 < γ₀) : ∃ L : ℕ, ∀ k l : ℕ, L ≤ l →
    γ₀ ≤ (l : ℝ) / ((k : ℝ) + l) → (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5 →
    BigCloser101 basisHalf l k := by
  set g : ℝ := min γ₀ (7 / 100) with hgdef
  have hg0 : 0 < g := lt_min hγ₀ (by norm_num)
  have hg07 : g ≤ 7 / 100 := min_le_right _ _
  have hμ0 : 0 < g ^ 2 / 3 := by positivity
  obtain ⟨Nu, hU⟩ := eventually_uniform_big hμ0 (μ1 := 1 / 5)
    (by nlinarith only [hg0, hg07]) (by norm_num)
  obtain ⟨Nf, hF⟩ := eventually_bigFar93Numeric hμ0
  obtain ⟨No, hO⟩ := eventually_ok95 hμ0
  obtain ⟨Nb, hB⟩ := eventually_main11_all_but_hxsmall
  refine ⟨max (max (max Nf No) (max Nb 400)) (max 9 ⌈3 * (Nu : ℝ) / g⌉₊),
    fun k l hl hγ hγ5 => ?_⟩
  simp only [max_le_iff] at hl
  obtain ⟨⟨⟨hlf, hlo⟩, hlb, hl400⟩, hl9, hlc⟩ := hl
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hkl : 4 * (l : ℝ) ≤ k := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hγ5
    linarith only [hγ5]
  have hlk : l ≤ k := by
    have : (l : ℝ) ≤ k := by linarith only [hkl, hlpos]
    exact_mod_cast this
  have hγg : g ≤ (l : ℝ) / ((k : ℝ) + l) := (min_le_left _ _).trans hγ
  have hlc' : 3 * (Nu : ℝ) / g ≤ l := (Nat.le_ceil _).trans (by exact_mod_cast hlc)
  obtain ⟨-, -, -, -, -, -, b7, b8, b9, b10, b11, -, -, -, b15, -, b17, b18, b19, b20, -, -,
    -⟩ := hB k (hlb.trans hlk)
  have hb2 := (hB k (hlb.trans hlk)).2.1
  -- The guard: `CloserGuard l k = (4/11) min(γ, 0.07) l ≥ (4/11) g l`.
  have hguard : 4 / 11 * g * l ≤ CloserGuard l k := by
    unfold CloserGuard
    have hm : g ≤ min ((l : ℝ) / ((k : ℝ) + l)) (7 / 100) := le_min hγg hg07
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hlpos.le
  have key : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      Nu ≤ l - m ∧ g ^ 2 / 3 ≤ ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) ∧
        ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) ≤ 1 / 5 := by
    intro m _ hg
    set l' : ℝ := ((l - m : ℕ) : ℝ)
    set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
    have hkpos : (0 : ℝ) < k + l := by positivity
    have hl'le : l' ≤ l := Nat.cast_le.mpr (Nat.sub_le l m)
    have hg' : 4 / 11 * g * l ≤ l' := hguard.trans hg
    have hl'pos : 0 < l' := by
      have : 0 < 4 / 11 * g * l := by positivity
      exact this.trans_le hg'
    refine ⟨?_, ?_, ?_⟩
    · have hNu : (Nu : ℝ) ≤ l' := by
        have h2 : 3 * (Nu : ℝ) ≤ g * l := by
          rw [div_le_iff₀ hg0] at hlc'
          linarith only [hlc']
        linarith only [h2, hg', mul_nonneg hg0.le hlpos.le]
      exact Nat.cast_le.mp hNu
    · have h1 : l' / ((k : ℝ) + l) ≤ l' / ((k : ℝ) + l') :=
        div_le_div_of_nonneg_left hl'pos.le (by positivity) (add_le_add_right hl'le _)
      have hdenominator : γ * ((k : ℝ) + l) = l := by rw [hγdef]; field_simp
      have h2 : 4 / 11 * g * γ ≤ l' / ((k : ℝ) + l) := by
        rwa [le_div_iff₀ hkpos, mul_assoc, hdenominator]
      have h3 : g ^ 2 / 3 ≤ 4 / 11 * g * γ := by
        linarith only [mul_le_mul_of_nonneg_left hγg hg0.le, sq_nonneg g]
      exact h3.trans (h2.trans h1)
    · have h1 : l' / ((k : ℝ) + l') ≤ γ := by
        rw [hγdef, div_le_div_iff₀ (by positivity) hkpos]
        linarith only [mul_le_mul_of_nonneg_right hl'le (Nat.cast_nonneg k)]
      exact h1.trans hγ5
  refine ⟨hl9, numericExpOneTwentieth, numericLogBound, monoLogstir, b15, b17, b7, b18, b19, b20,
    b8, b9, b10, hb2, big101a_of (by omega), big101b_of (by omega), numericLog10,
    numericGamfOneFifth, numericGamfX320, ?_⟩
  have U : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigBlue41 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigRed51 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigRed53 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigY65Bblue (l - m) ∧ Book.BigX72 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m)
          ∧
      BigX75 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigX71 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) ∧
      BigZZ81 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m) := by
    intro m hm hg
    obtain ⟨a, b, c⟩ := key m hm hg
    exact hU _ a _ b c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm hg; exact (U m hm hg).2.2.2.2.2.1
  · intro m hm hg; exact (U m hm hg).2.2.1
  · intro m hm hg; exact (U m hm hg).1
  · intro m hm hg; exact (U m hm hg).2.2.2.2.2.2.2
  · intro m hm hg; exact (U m hm hg).2.2.2.1
  · intro m hm hg; exact (U m hm hg).2.2.2.2.2.2.1
  · intro m hm hg
    obtain ⟨-, b, c⟩ := key m hm hg
    exact hF k (hlf.trans hlk) _ b c
  · intro m hm hg
    obtain ⟨-, b, -⟩ := key m hm hg
    exact (hO k (hlo.trans hlk) _ b).1
  · intro m hm hg h10
    obtain ⟨-, b, -⟩ := key m hm hg
    exact (hO k (hlo.trans hlk) _ b).2 h10
  · intro m hm hg B hb hBk hBl hBμ
    refine book_clause basisHalf B hb ?_ ?_
    · rw [hBμ, hBl]; exact (U m hm hg).2.2.1
    · rw [hBk, basisHalf_p0Min]; exact b11

/-- **`hxsmall` holds for all large `k`** (with `basis = basisHalf`). -/
private theorem eventually_hxsmall : ∃ K1 : ℕ, ∀ k : ℕ, K1 ≤ k → ∀ t : ℕ, t < k →
    (3 / 4 ≤ (t : ℝ) / k → (t : ℝ) / k < 0.99 →
      okFun101 basisHalf (((k - t : ℕ) : ℝ) / ((k : ℝ) + ((k - t : ℕ) : ℝ))) k = 3) := by
  obtain ⟨K0, hK⟩ := closer101_of
  refine ⟨max K0 1, fun k hk t ht h34 h99 => ?_⟩
  obtain ⟨hk0, hk1⟩ := max_le_iff.1 hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hL : ((k - t : ℕ) : ℝ) = k - t := Nat.cast_sub ht.le
  have htk : (t : ℝ) < k := by exact_mod_cast ht
  rw [le_div_iff₀ hkR] at h34
  rw [div_lt_iff₀ hkR] at h99
  unfold okFun101
  have hceil : Nat.ceil ((((k - t : ℕ) : ℝ) / ((k : ℝ) + ((k - t : ℕ) : ℝ))) /
      (1 - ((k - t : ℕ) : ℝ) / ((k : ℝ) + ((k - t : ℕ) : ℝ))) * k) = k - t := by
    refine (congrArg Nat.ceil (?_ : _ = ((k - t : ℕ) : ℝ))).trans (Nat.ceil_natCast _)
    rw [hL]
    have : (k : ℝ) + (k - t) ≠ 0 := by linarith
    have h3 : 1 - ((k : ℝ) - t) / ((k : ℝ) + (k - t)) = k / ((k : ℝ) + (k - t)) := by
      field_simp
      ring
    rw [h3]
    field_simp
  rw [hceil, ite_eq_left]
  refine hK k (k - t) hk0 ?_ ?_
  · rw [hL]; norm_num at h99; linarith
  · have : (4 : ℝ) * ((k - t : ℕ) : ℝ) ≤ k := by rw [hL]; linarith
    exact_mod_cast this


/-- **The size conditions hold for all large `k`**, for the parameters of the main proof:
`basis = basisHalf`, `μ = 2/5`, `η' = 1/2^19`. -/
theorem eventually_sizeConditions :
    ∀ᶠ k in Filter.atTop, SizeConditions basisHalf (2 / 5) (1 / 2 ^ 19) k := by
  obtain ⟨N1, h1⟩ := eventually_main11_all_but_hxsmall
  obtain ⟨N2, h2⟩ := eventually_hxsmall
  refine Filter.eventually_atTop.2 ⟨max N1 N2, fun k hk => ?_⟩
  obtain ⟨hp0min12, hp0Min613, bigX71, big53, big41, bigY65B, hk16, big1, big2, big13, hεk, hbigμ,
    hbig_le1, bigX75, ineq85, bigzz81, hub, big39, big42a, big42b, ineq86, hpowrle, hok111_le,
    hok10_1_le⟩ := h1 k ((le_max_left _ _).trans hk)
  exact { hp0min12, bigX71, big53, big41, bigY65B, hk16, big1, big2, big13, hp0Min613, hεk, hbigμ,
          hbig_le1, bigX75, ineq85, bigzz81, hub, big39, big42a, big42b, ineq86, hpowrle,
          hok111_le, hxsmall := h2 k ((le_max_right _ _).trans hk), hok10_1_le }

/-- **Theorem 1.1** with the constant `1/2000`: `R(k, k) ≤ (4 - 1/2000)^k` for all large `k`. -/
theorem ramsey_diagonal_exp_improvement : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    (ramseyNumber ![k, k] : ℝ) ≤ (4 - 1 / 2000 : ℝ) ^ k := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 eventually_sizeConditions
  exact ⟨N, fun k hk => ramseyNumber_diag_le_of_sizeConditions basisHalf k (hN k hk)⟩

end CGMS

end Main11HxsmallAssembly
