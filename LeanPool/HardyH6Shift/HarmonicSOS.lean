/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizhe Sun
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import LeanPool.HardyH6Shift.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Harmonic-SOS & Exact Poisson Lower-Bound Certificates (`HarmonicSOS.lean`)

Exact rational sum-of-squares and Poisson quadratic-form certificates underlying the
analytic $H^6(\mathbb{D})$ and $H^4(\mathbb{D})$ backward-shift operator-norm bounds:

1. `h6_harmonic_sos_pointwise_nonneg`: 10-square exact rational `LDLᵀ` SOS certifying
   `((x - 1)² + y²)³ + U₆(x, y) ≤ (4088731 / 1000000) * (x² + y²)³` for all `(x, y) ∈ ℝ²`,
   where `U₆(x, y) = Re ∑_{k=1}^6 α_k ((x - 1) + i y)^k` is harmonic with `U₆(1, 0) = 0`.
2. `h4_harmonic_sos_golden_ratio_reproof`: single-square degree-4 harmonic polynomial SOS
   identity certifying `‖B‖_{H⁴}⁴ ≤ φ = (1 + √5) / 2`.
3. `h6_poisson_deg8_lower_bound_and_bracket`: exact rational Poisson-kernel evaluation of the
   degree-3 (`> 4.08720971`) and degree-8 (`> 4.087914116330`) Möbius witnesses at `a = 9/10`,
   plus the rational sixth-root bracket `1.264494546052 < ‖B‖_{H⁶} < 1.264536656320`
   (relative width `< 0.00334%`).
-/

@[expose] public section

namespace HardyH6Shift

section HardyH6HarmonicSOS

lemma h6HarmonicPoly_at_one_zero : h6HarmonicPoly 1 0 = 0 := by
  unfold h6HarmonicPoly
  ring

/-- Each summand in `h6HarmonicPoly` is `Re((w - 1)^k)` for `w = x + i y`. -/
theorem h6HarmonicPoly_eq_re_complex (w : ℂ) :
    h6HarmonicPoly w.re w.im =
      ((33023438257 : ℝ) / 500000000) * ((w - 1) ^ 1).re
      + ((-27462529119 : ℝ) / 1000000000) * ((w - 1) ^ 2).re
      + ((1315774881 : ℝ) / 200000000) * ((w - 1) ^ 3).re
      + ((-267562843 : ℝ) / 1000000000) * ((w - 1) ^ 4).re
      + ((-38021471 : ℝ) / 1000000000) * ((w - 1) ^ 5).re
      + ((-1297393 : ℝ) / 500000000) * ((w - 1) ^ 6).re := by
  unfold h6HarmonicPoly
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- **First Certified Degree-6 Harmonic Polynomial SOS Upper Bound (`‖B‖_{H⁶}⁶ ≤
4088731/1000000`):**
Decomposes `(4088731 / 1000000) |w|⁶ - |w - 1|⁶ - U₆(x, y)` into 10 strictly positively weighted
rational squares (`6` even in `y` + `4` odd in `y`) via exact rational `LDLᵀ`. -/
theorem h6_harmonic_sos_pointwise_nonneg (x y : ℝ) :
    0 ≤ ((4088731 : ℝ) / 1000000) * (x ^ 2 + y ^ 2) ^ 3
        - ((x - 1) ^ 2 + y ^ 2) ^ 3
        - h6HarmonicPoly x y := by
  have hid :
      ((4088731 : ℝ) / 1000000) * (x ^ 2 + y ^ 2) ^ 3
      - ((x - 1) ^ 2 + y ^ 2) ^ 3
      - h6HarmonicPoly x y =
      ((24830104049 : ℝ) / 250000000) * (1 + ((-33901067675 : ℝ) / 49660208098) * x +
        ((-26191657419 : ℝ) / 124150520245) * x ^ 2 + ((-93174805737 : ℝ) / 248301040490) * y ^ 2 +
        ((24748182793 : ℝ) / 397281664784) * x ^ 3 + ((8160879827 : ℝ) / 198640832392) * x * y ^ 2)
        ^ 2
      + ((3610798900991871163763 : ℝ) / 124150520245000000000) * (x + ((-7027644106963139596515 :
        ℝ) / 14443195603967484655052) * x ^ 2 + ((-126718341930363067335 : ℝ) /
        7221597801983742327526) * y ^ 2 + ((-8810948251702772480673 : ℝ) / 28886391207934969310104)
        * x ^ 3 + ((-68944701395873446988855 : ℝ) / 187761542851577300515676) * x * y ^ 2) ^ 2
      + ((693608803236288658554573347 : ℝ) / 1444319560396748465505200000000000) * (x ^ 2 +
        ((-13989291109699263333138435626 : ℝ) / 9016914442071752561209453511) * y ^ 2 +
        ((269527832716821438644499385 : ℝ) / 1387217606472577317109146694) * x ^ 3 +
        ((17196472255414239351822783485 : ℝ) / 27050743326215257683628360533) * x * y ^ 2) ^ 2
      + ((983966034691013370095036407386783 : ℝ) / 586099438734663916478614478215000000000) * (y ^
        2 + ((3835243124293554898746931519488845 : ℝ) / 23615184832584320882280873777282792) * x ^
        3 + ((5280589775585857973715285479516945 : ℝ) / 5903796208146080220570218444320698) * x * y
        ^ 2) ^ 2
      + ((465192160509748219345836904323448254233 : ℝ) /
        1416911089955059252936852426636967520000000000) * (x ^ 3 +
        ((-13919455037190868500488075824990504882195 : ℝ) /
        6047498086626726851495879756204827305029) * x * y ^ 2) ^ 2
      + ((5745503146774606093971472477640772649020704719 : ℝ) /
        4528366567266093066400114761446174686005715200000000) * (x * y ^ 2) ^ 2
      + ((28845760147 : ℝ) / 1250000000) * (y + ((-120315958465 : ℝ) / 230766081176) * x * y +
        ((-115889463920 : ℝ) / 374994881911) * x ^ 2 * y + ((-21097618697 : ℝ) / 57691520294) * y ^
        3) ^ 2
      + ((34474134230258839 : ℝ) / 5999918110576000000000) * (x * y + ((17274707475871600 : ℝ) /
        103422402690776517) * x ^ 2 * y + ((2601094495789088 : ℝ) / 34474134230258839) * y ^ 3) ^ 2
      + ((71429935606869254685097 : ℝ) / 26217579082111847059500000000) * (x ^ 2 * y +
        ((-21661377897681110437797 : ℝ) / 71429935606869254685097) * y ^ 3) ^ 2
      + ((419756474681651767517514661 : ℝ) / 357149678034346273425485000000000) * (y ^ 3) ^ 2 := by
    unfold h6HarmonicPoly
    ring
  rw [hid]
  positivity

/-- **Exact Single-Square Degree-4 Harmonic SOS Identity (Proposition 6):**
For any `φ` satisfying `φ² = φ + 1` and all `(x, y) ∈ ℝ²`,
`φ (x² + y²)² - ((x - 1)² + y²)² - Re((8 φ + 4)(w - 1) - 2(φ + 1)(w - 1)²)
  = (φ - 1)(x² + y² + 2 φ x - (3 φ + 1))²`. -/
theorem h4_harmonic_sos_golden_ratio_eq (φ x y : ℝ) (hφ_eq : φ ^ 2 = φ + 1) :
    φ * (x ^ 2 + y ^ 2) ^ 2 - ((x - 1) ^ 2 + y ^ 2) ^ 2
      - ((8 * φ + 4) * (x - 1) - 2 * (φ + 1) * ((x - 1) ^ 2 - y ^ 2)) =
    (φ - 1) * (x ^ 2 + y ^ 2 + 2 * φ * x - (3 * φ + 1)) ^ 2 := by
  linear_combination
    (φ * (-4 * x ^ 2 + 12 * x - 9) - 4 * x ^ 3 + 6 * x ^ 2 - 4 * x * y ^ 2
      + 4 * x + 6 * y ^ 2 - 6) * hφ_eq

/-- **Degree-4 Harmonic SOS Reproof of `‖B‖_{H⁴}⁴ ≤ φ = (1 + √5)/2` (Bampouras–Llinares):**
Immediate nonnegativity corollary of `h4_harmonic_sos_golden_ratio_eq` for `φ > 1`. -/
theorem h4_harmonic_sos_golden_ratio_reproof (φ x y : ℝ)
    (hφ_eq : φ ^ 2 = φ + 1) (hφ_gt : 1 < φ) :
    0 ≤ φ * (x ^ 2 + y ^ 2) ^ 2 - ((x - 1) ^ 2 + y ^ 2) ^ 2
        - ((8 * φ + 4) * (x - 1) - 2 * (φ + 1) * ((x - 1) ^ 2 - y ^ 2)) := by
  have h1 : 0 < φ - 1 := by linarith
  rw [h4_harmonic_sos_golden_ratio_eq φ x y hφ_eq]
  positivity

/-- **Certified `H⁶` Lower Bounds (Deg-3 & Deg-8 Exact Poisson at `a = 9/10`) & `≤ 0.00334%`
Bracket:**
Certifies directly in Lean's kernel:
1. Degree-3 witness `[-8/25, 1, -1/10, 1/20]` gives `> 4.08720971`.
2. Degree-8 witness `[-1621/5000, 1, -1003/10000, 493/10000, 7/5000, 41/10000, 1/1000, 3/5000,
3/10000]`
   gives `> 4.087914116330`.
3. Exact 6th-root bracket `1.264494546052 < ‖B‖_{H⁶} < 1.264536656320` with relative width
   `(UB - LB) / LB < 334 / 10000000 = 0.00334%`. -/
theorem h6_poisson_deg8_lower_bound_and_bracket :
    let c3 : List ℚ := [-8 / 25, 1, -1 / 10, 1 / 20]
    let c8 : List ℚ :=
      [-1621 / 5000, 1, -1003 / 10000, 493 / 10000, 7 / 5000, 41 / 10000,
        1 / 1000, 3 / 5000, 3 / 10000]
    let lb6 : ℚ := 4087914116330 / 1000000000000
    let ub6 : ℚ := 4088731 / 1000000
    let lbNorm : ℚ := 1264494546052 / 1000000000000
    let ubNorm : ℚ := 1264536656320 / 1000000000000
    408720971 / 100000000 < h6PoissonRatioQ (9 / 10) c3 ∧
    lb6 < h6PoissonRatioQ (9 / 10) c8 ∧
    lbNorm ^ 6 < lb6 ∧
    ub6 < ubNorm ^ 6 ∧
    (ubNorm - lbNorm) / lbNorm < 334 / 10000000 := by
  intro c3 c8 lb6 ub6 lbNorm ubNorm
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · change (408720971 / 100000000 : ℚ) < h6PoissonRatioQ (9 / 10) h6Deg3WitnessCoeffs
    decide +kernel
  · change (4087914116330 / 1000000000000 : ℚ) < h6PoissonRatioQ (9 / 10) h6Deg8WitnessCoeffs
    decide +kernel

/-- **Certified Operator-Norm Root Bounds (Table 1 Rows 3–5):**
Certifies the rational sixth-root and fourth-root bounds displayed in Table 1:
- `1.2644582^6 < 4.08720971` (degree-3 Möbius witness),
- `407 / 100 < 1.2635694^6` (inner-minus-constant ceiling),
- `1.1278384 < φ^(1/4) < 1.1278385` (`φ = (1 + √5)/2`). -/
theorem table1_operator_norm_root_bounds :
    ((12644582 : ℝ) / 10000000) ^ 6 < (408720971 : ℝ) / 100000000 ∧
    ((407 : ℝ) / 100) < ((12635694 : ℝ) / 10000000) ^ 6 ∧
    ((11278384 : ℝ) / 10000000) ^ 4 < (1 + Real.sqrt 5) / 2 ∧
    (1 + Real.sqrt 5) / 2 < ((11278385 : ℝ) / 10000000) ^ 4 := by
  have h5_lo : (2236067977 : ℝ) / 1000000000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5_hi : Real.sqrt 5 < (2236067978 : ℝ) / 1000000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h1 : ((11278384 : ℝ) / 10000000) ^ 4 < (1 + (2236067977 : ℝ) / 1000000000) / 2 := by
      norm_num
    linarith
  · have h2 : (1 + (2236067978 : ℝ) / 1000000000) / 2 < ((11278385 : ℝ) / 10000000) ^ 4 := by
      norm_num
    linarith

/-- Concrete pointwise witness for `h6_harmonic_sos_pointwise_nonneg` at `(x, y) = (0, 0)`. -/
example : 0 ≤ ((4088731 : ℝ) / 1000000) * (0 ^ 2 + 0 ^ 2) ^ 3
    - ((0 - 1) ^ 2 + 0 ^ 2) ^ 3 - h6HarmonicPoly 0 0 :=
  h6_harmonic_sos_pointwise_nonneg 0 0

end HardyH6HarmonicSOS

end HardyH6Shift
