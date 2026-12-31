/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizhe Sun
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Analysis.Complex.MeanValue
public import LeanPool.HardyH6Shift.Core
public import LeanPool.HardyH6Shift.Upper
public import LeanPool.HardyH6Shift.Mobius
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified $H^6(\mathbb{D})$ Inner-Minus-Constant Ceiling `< 407/100` & Refutation (`Inner.lean`)

Proves that no inner-minus-constant function `I - c` can attain the backward-shift norm on
`H^6(𝔻)`, contrasting sharply with `H^4(𝔻)` (Bampouras–Llinares):

1. `inner_hardyNormPow_sub_const_six` and `inner_hardyNormPow_backwardShift_six`:
   exact `H^6(𝔻)` norm formulas for `I - c` and `B(I - c)` for every inner function `I`
   and every constant `c ∈ ℂ`.
2. `innerH6DenReal_le_innerH6DenComplex`: pure algebraic phase-alignment lower bound.
3. `innerH6_putinar_sos_ceiling`: global exact-rational facial-reduced degree-6 Putinar SOS
   certificate (4 blocks, 25 strictly positive rational squares) on `[0, 1] × [0, ∞)`.
4. `inner_minus_constant_h6_ceiling` and `h6_backwardShift_certified_bracket_and_refutation`:
   `‖B(I - c)‖_{H^6}^6 ≤ (407/100) * ‖I - c‖_{H^6}^6` (strict whenever `I - c ≢ 0`),
   strictly below the degree-8 Möbius witness `4.087914116330...`, together with the
   unified `0.00334%` operator-norm bracket.
-/

@[expose] public section

open Complex Metric Real Set MeasureTheory
open scoped Topology

namespace HardyH6Shift

section InnerAlgebraicBounds

/-- Pure algebraic phase-alignment inequality: for any `w₀, c ∈ ℂ` with `‖w₀‖ ≤ 1`,
`innerH6DenReal ‖w₀‖ ‖c‖ ≤ innerH6DenComplex w₀ c`. -/
theorem innerH6DenReal_le_innerH6DenComplex (w0 c : ℂ) (hw0 : ‖w0‖ ≤ 1) :
    innerH6DenReal ‖w0‖ ‖c‖ ≤ innerH6DenComplex w0 c := by
  set a : ℝ := ‖w0‖
  set r : ℝ := ‖c‖
  set q : ℂ := (starRingEnd ℂ) c * w0
  have ha0 : 0 ≤ a := norm_nonneg w0
  have hr0 : 0 ≤ r := norm_nonneg c
  have hqn : ‖q‖ = a * r := by
    dsimp only [q, a, r]
    rw [Complex.norm_mul, Complex.norm_conj, mul_comm]
  by_cases har : a * r = 0
  · have hq0 : q = 0 := norm_eq_zero.mp (hqn.trans har)
    have har2 : a ^ 2 * r ^ 2 = 0 := by nlinarith
    have har3 : a ^ 3 * r ^ 3 = 0 := by nlinarith
    unfold innerH6DenReal innerH6DenComplex
    change 1 + 9 * r ^ 2 + 9 * r ^ 4 + r ^ 6 - 6 * a * r * (1 + 3 * r ^ 2 + r ^ 4)
        + 6 * a ^ 2 * r ^ 2 * (1 + r ^ 2) - 2 * a ^ 3 * r ^ 3 ≤
      1 + 9 * r ^ 2 + 9 * r ^ 4 + r ^ 6 - 6 * q.re * (1 + 3 * r ^ 2 + r ^ 4)
        + 6 * (q ^ 2).re * (1 + r ^ 2) - 2 * (q ^ 3).re
    rw [hq0]
    simp only [Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hzero_poly : -6 * a * r * (1 + 3 * r ^ 2 + r ^ 4)
        + 6 * a ^ 2 * r ^ 2 * (1 + r ^ 2) - 2 * a ^ 3 * r ^ 3 = 0 := by
      linear_combination (-6 * (1 + 3 * r ^ 2 + r ^ 4)) * har
        + (6 * (1 + r ^ 2)) * har2 - 2 * har3
    linarith
  · have har_pos : 0 < a * r := lt_of_le_of_ne (mul_nonneg ha0 hr0) (Ne.symm har)
    set u : ℝ := q.re / (a * r)
    have hqre : q.re = a * r * u := by
      dsimp only [u]; rw [mul_div_cancel₀ _ har_pos.ne']
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]
      rw [div_le_one har_pos, ← hqn]
      exact Complex.re_le_norm q
    have hu_ge : -1 ≤ u := by
      dsimp only [u]
      rw [le_div_iff₀ har_pos, ← hqn]
      linarith [(abs_le.mp (Complex.abs_re_le_norm q)).1]
    have hqim_sq : q.im ^ 2 = (a * r) ^ 2 * (1 - u ^ 2) := by
      have hns : q.re ^ 2 + q.im ^ 2 = (a * r) ^ 2 := by
        have := Complex.normSq_eq_norm_sq q
        rw [hqn, Complex.normSq_apply] at this
        linarith
      rw [hqre] at hns
      nlinarith
    have hq2_re : (q ^ 2).re = (a * r) ^ 2 * (2 * u ^ 2 - 1) := by
      have h : (q ^ 2).re = q.re ^ 2 - q.im ^ 2 := by simp [pow_two, Complex.mul_re]
      rw [h, hqre, hqim_sq]; ring
    have hq3_re : (q ^ 3).re = (a * r) ^ 3 * (4 * u ^ 3 - 3 * u) := by
      have h : (q ^ 3).re = q.re ^ 3 - 3 * q.re * q.im ^ 2 := by
        simp [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im]; ring
      rw [h, hqre, hqim_sq]; ring
    have hdiff : innerH6DenComplex w0 c - innerH6DenReal a r =
        2 * a * r * (1 - u) *
          (3 * (1 - 2 * a * r + r ^ 2) ^ 2 + 3 * r ^ 2 * (1 - a ^ 2) +
            2 * a * r * (1 - u) * (3 * (1 - r) ^ 2 + 2 * r * (3 - a * (2 + u)))) := by
      unfold innerH6DenComplex innerH6DenReal
      change (1 + 9 * r ^ 2 + 9 * r ^ 4 + r ^ 6 - 6 * q.re * (1 + 3 * r ^ 2 + r ^ 4)
          + 6 * (q ^ 2).re * (1 + r ^ 2) - 2 * (q ^ 3).re)
        - (1 + 9 * r ^ 2 + 9 * r ^ 4 + r ^ 6 - 6 * a * r * (1 + 3 * r ^ 2 + r ^ 4)
          + 6 * a ^ 2 * r ^ 2 * (1 + r ^ 2) - 2 * a ^ 3 * r ^ 3) = _
      rw [hqre, hq2_re, hq3_re]
      ring
    have h1mu : 0 ≤ 1 - u := by linarith
    have h1ma2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h3m : 0 ≤ 3 - a * (2 + u) := by nlinarith
    have hnonneg : 0 ≤ innerH6DenComplex w0 c - innerH6DenReal a r := by
      rw [hdiff]
      positivity
    linarith

/-- **Global Facial-Reduced Degree-6 Putinar SOS Certificate:**
For ALL `a ∈ [0, 1]` and ALL `r ≥ 0`:
`2 * (407 * innerH6DenReal a r - 100 * innerH6NumReal a) ≥ (1 - a) + (r - 1) ^ 6`.
This simultaneously proves `innerH6NumReal a / innerH6DenReal a r ≤ 407 / 100` everywhere and
strictly `< 407 / 100` for every `(a, r) ≠ (1, 1)`. -/
theorem innerH6_putinar_sos_ceiling {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) :
    (1 - a) + (r - 1) ^ 6 ≤ 2 * (407 * innerH6DenReal a r - 100 * innerH6NumReal a) := by
  set u : ℝ := 1 - a
  set t : ℝ := r - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
  have ht1 : 0 ≤ 1 + t := by dsimp only [t]; linarith
  have ha_eq : a = 1 - u := by dsimp only [u]; ring
  have hr_eq : r = 1 + t := by dsimp only [t]; ring
  have hid :
      2 * (407 * innerH6DenReal (1 - u) (1 + t) - 100 * innerH6NumReal (1 - u)) - (u + t ^ 6) =
      (
        (813 : ℝ) * (t ^ 3 + ((693 : ℝ) / 271) * u + ((193 : ℝ) / 1626) * u * t + ((623 : ℝ) / 813)
          * u * t ^ 2 + ((-1024 : ℝ) / 813) * u ^ 2 + ((718 : ℝ) / 813) * u ^ 2 * t + ((215 : ℝ) /
          813) * u ^ 3) ^ 2
        + ((46230 : ℝ) / 271) * (u + ((35797 : ℝ) / 18492) * u * t + ((8389 : ℝ) / 15410) * u * t ^
          2 + ((1277 : ℝ) / 30820) * u ^ 2 + ((-20903 : ℝ) / 92460) * u ^ 2 * t + ((9341 : ℝ) /
          30820) * u ^ 3) ^ 2
        + ((4540181 : ℝ) / 12328) * (u * t + ((18909146 : ℝ) / 13620543) * u * t ^ 2 + ((10239467 :
          ℝ) / 13620543) * u ^ 2 + ((640235 : ℝ) / 4540181) * u ^ 2 * t + ((-9638281 : ℝ) /
          13620543) * u ^ 3) ^ 2
        + ((15168177304 : ℝ) / 204308145) * (u * t ^ 2 + ((-2516093698 : ℝ) / 1896022163) * u ^ 2 +
          ((2389414497 : ℝ) / 15168177304) * u ^ 2 * t + ((26312899061 : ℝ) / 30336354608) * u ^ 3)
          ^ 2
        + ((4558555450831 : ℝ) / 7584088652) * (u ^ 2 + ((2232911102643 : ℝ) / 4558555450831) * u ^
          2 * t + ((-2923457921893 : ℝ) / 4558555450831) * u ^ 3) ^ 2
        + ((9656802934009275 : ℝ) / 36468443606648) * (u ^ 2 * t + ((3992876459986149 : ℝ) /
          6437868622672850) * u ^ 3) ^ 2
        + ((908620739452655007 : ℝ) / 6437868622672850) * (u ^ 3) ^ 2)
      + u * (
        (2168 : ℝ) * (1 + ((485 : ℝ) / 271) * t + ((295 : ℝ) / 542) * u + ((285 : ℝ) / 2168) * t ^
          2 + ((44 : ℝ) / 271) * u * t + ((59 : ℝ) / 2168) * u ^ 2) ^ 2
        + ((135795 : ℝ) / 271) * (t + ((2637 : ℝ) / 45265) * u + ((240362 : ℝ) / 135795) * t ^ 2 +
          ((137678 : ℝ) / 135795) * u * t + ((29108 : ℝ) / 135795) * u ^ 2) ^ 2
        + ((8195158 : ℝ) / 45265) * (u + ((-1610583 : ℝ) / 16390316) * t ^ 2 + ((7867809 : ℝ) /
          8195158) * u * t + ((1958173 : ℝ) / 16390316) * u ^ 2) ^ 2
        + ((288274807 : ℝ) / 49170948) * (t ^ 2 + ((1650346525 : ℝ) / 288274807) * u * t +
          ((799060000 : ℝ) / 288274807) * u ^ 2) ^ 2
        + ((78117686113 : ℝ) / 1153099228) * (u * t + ((49262812867 : ℝ) / 78117686113) * u ^ 2) ^ 2
        + ((9436652563116 : ℝ) / 78117686113) * (u ^ 2) ^ 2)
      + (u * (1 - u)) * (
        (2105 : ℝ) * (1 + ((3424 : ℝ) / 2105) * t + ((1172 : ℝ) / 2105) * u + ((-64 : ℝ) / 421) * t
          ^ 2 + ((121 : ℝ) / 2105) * u * t + ((-108 : ℝ) / 2105) * u ^ 2) ^ 2
        + ((920959 : ℝ) / 2105) * (t + ((72877 : ℝ) / 920959) * u + ((1642980 : ℝ) / 920959) * t ^
          2 + ((1090771 : ℝ) / 920959) * u * t + ((10634 : ℝ) / 70843) * u ^ 2) ^ 2
        + ((250248896 : ℝ) / 920959) * (u + ((-10037765 : ℝ) / 62562224) * t ^ 2 + ((165428517 : ℝ)
          / 250248896) * u * t + ((263333759 : ℝ) / 250248896) * u ^ 2) ^ 2
        + ((217918497 : ℝ) / 15640556) * (t ^ 2 + ((1079940157 : ℝ) / 290557996) * u * t +
          ((-231580859 : ℝ) / 871673988) * u ^ 2) ^ 2
        + ((83738615573 : ℝ) / 581115992) * (u * t + ((20435064237 : ℝ) / 83738615573) * u ^ 2) ^ 2
        + ((139249426013545 : ℝ) / 502431693438) * (u ^ 2) ^ 2)
      + (u * (1 + t)) * (
        (3094 : ℝ) * (1 + ((5801 : ℝ) / 3094) * t + ((1399 : ℝ) / 3094) * u + ((1033 : ℝ) / 3094) *
          t ^ 2 + ((682 : ℝ) / 1547) * u * t + ((125 : ℝ) / 3094) * u ^ 2) ^ 2
        + ((3544467 : ℝ) / 3094) * (t + ((239257 : ℝ) / 1181489) * u + ((1995845 : ℝ) / 1181489) *
          t ^ 2 + ((2405926 : ℝ) / 3544467) * u * t + ((96569 : ℝ) / 1181489) * u ^ 2) ^ 2
        + ((249816205 : ℝ) / 1181489) * (u + ((-46049277 : ℝ) / 249816205) * t ^ 2 + ((93073698 :
          ℝ) / 249816205) * u * t + ((85678951 : ℝ) / 249816205) * u ^ 2) ^ 2
        + ((4209587899 : ℝ) / 249816205) * (t ^ 2 + ((11124801494 : ℝ) / 4209587899) * u * t +
          ((33137703 : ℝ) / 382689809) * u ^ 2) ^ 2
        + ((2245539743476 : ℝ) / 12628763697) * (u * t + ((586750435557 : ℝ) / 2245539743476) * u ^
          2) ^ 2
        + ((584197002524791 : ℝ) / 2245539743476) * (u ^ 2) ^ 2) := by
    unfold innerH6DenReal innerH6NumReal
    ring
  have hpos : 0 ≤ 2 * (407 * innerH6DenReal (1 - u) (1 + t) - 100 * innerH6NumReal (1 - u)) - (u +
    t ^ 6) := by
    rw [hid]
    positivity
  rw [← ha_eq, ← hr_eq] at hpos
  linarith

end InnerAlgebraicBounds

section InnerAnalyticBridge

/-- Pointwise algebraic remainder identity: `‖w - c‖⁶ - H_c(w)` is divisible by `‖w‖² - 1`. -/
private lemma norm_sub_pow_six_sub_harmonic_eq (w c : ℂ) :
    let s := ‖w‖ ^ 2
    let rc := ‖c‖ ^ 2
    let q := (starRingEnd ℂ) c * w
    let x := q.re
    ‖w - c‖ ^ 6 -
      (1 + 9 * rc + 9 * rc ^ 2 + rc ^ 3
        - 6 * q.re * (1 + 3 * rc + rc ^ 2)
        + 6 * (q ^ 2).re * (1 + rc)
        - 2 * (q ^ 3).re) =
      (s - 1) * (9 * rc ^ 2 + 3 * rc * s - 18 * rc * x + 9 * rc + s ^ 2 - 6 * s * x + s + 12 * x ^
        2 - 6 * x + 1) := by
  intro s rc q x
  have hns : ‖w - c‖ ^ 2 = s + rc - 2 * x := by
    dsimp only [s, rc, x, q]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re]
    ring
  have h6 : ‖w - c‖ ^ 6 = (s + rc - 2 * x) ^ 3 := by
    calc ‖w - c‖ ^ 6 = (‖w - c‖ ^ 2) ^ 3 := by ring
      _ = (s + rc - 2 * x) ^ 3 := by rw [hns]
  have hqnorm : q.re ^ 2 + q.im ^ 2 = rc * s := by
    have h1 := Complex.normSq_eq_norm_sq q
    have h2 : ‖q‖ ^ 2 = rc * s := by
      dsimp only [q, rc, s]
      rw [Complex.norm_mul, mul_pow, Complex.norm_conj]
    rw [h2, Complex.normSq_apply] at h1
    linarith
  have hq2 : (q ^ 2).re = 2 * x ^ 2 - rc * s := by
    have h : (q ^ 2).re = q.re ^ 2 - q.im ^ 2 := by simp [pow_two, Complex.mul_re]
    dsimp only [x]; linarith
  have hq3 : (q ^ 3).re = 4 * x ^ 3 - 3 * x * rc * s := by
    have h : (q ^ 3).re = q.re ^ 3 - 3 * q.re * q.im ^ 2 := by
      simp [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im]; ring
    dsimp only [x]
    linear_combination h - 3 * q.re * hqnorm
  rw [h6, hq2, hq3]
  dsimp only [x]
  ring

/-- For an inner function `I`, `circleMeanPow I 2 r → 1` as `r → 1⁻`. -/
lemma inner_circleMeanPow_two_tendsto_one {I : ℂ → ℂ} (hI : IsInnerFunction I) :
    Filter.Tendsto (circleMeanPow I 2) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hbdd : BddAbove (circleMeanPow I 2 '' Set.Ico (0 : ℝ) 1) := by
    refine ⟨1, ?_⟩
    rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    unfold circleMeanPow
    have hint : CircleIntegrable (fun z => ‖I z‖ ^ 2) 0 r :=
      ContinuousOn.circleIntegrable hr0
        ((hI.1.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball
          hr1))).norm.pow 2)
    refine Real.circleAverage_mono_on_of_le_circle hint fun z hz => ?_
    rw [abs_of_nonneg hr0] at hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (sphere_subset_closedBall.trans (closedBall_subset_ball
      hr1)) hz
    have hle : ‖I z‖ ≤ 1 := hI.2.1 z hzb
    nlinarith [norm_nonneg (I z)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : 1 - ε < hardyNormPow 2 I := by rw [hI.2.2]; linarith
  have hne : (circleMeanPow I 2 '' Set.Ico (0 : ℝ) 1).Nonempty := ⟨circleMeanPow I 2 0, 0, by simp,
    rfl⟩
  obtain ⟨_, ⟨r0, ⟨hr0_0, hr0_1⟩, rfl⟩, hr0_gt⟩ := exists_lt_of_lt_csSup hne hlt
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hr0_1] with r hr1 hr_gt
  have hr_ge0 : 0 ≤ r := le_trans hr0_0 hr_gt.1.le
  have hmono : circleMeanPow I 2 r0 ≤ circleMeanPow I 2 r :=
    circleMeanPow_even_mono hI.1 1 hr0_0 hr_gt.1.le hr1
  have hle1 : circleMeanPow I 2 r ≤ 1 := by
    have hsup : circleMeanPow I 2 r ≤ hardyNormPow 2 I := le_csSup hbdd ⟨r, ⟨hr_ge0, hr1⟩, rfl⟩
    rwa [hI.2.2] at hsup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Exact $H^6$ Norm of `I - c` for Every Inner Function `I`:**
For every inner function `I` (`IsInnerFunction I`) and every `c : ℂ`, `I - c ∈ H⁶(𝔻)` and
`‖I - c‖_{H⁶}⁶ = innerH6DenComplex (I 0) c`. -/
theorem inner_hardyNormPow_sub_const_six {I : ℂ → ℂ} (hI : IsInnerFunction I) (c : ℂ) :
    MemHardyP 6 (fun z => I z - c) ∧
    hardyNormPow 6 (fun z => I z - c) = innerH6DenComplex (I 0) c := by
  have hdiff : DifferentiableOn ℂ (fun z => I z - c) (Metric.ball 0 1) :=
    hI.1.sub (differentiableOn_const c)
  have hbdd : BddAbove (circleMeanPow (fun z => I z - c) 6 '' Set.Ico (0 : ℝ) 1) := by
    refine ⟨(1 + ‖c‖) ^ 6, ?_⟩
    rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    unfold circleMeanPow
    have hcont : ContinuousOn (fun z => I z - c) (Metric.sphere 0 r) :=
      hdiff.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr1))
    refine Real.circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable hr0
      (hcont.norm.pow 6)) ?_
    intro z hz
    rw [abs_of_nonneg hr0] at hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (sphere_subset_closedBall.trans (closedBall_subset_ball
      hr1)) hz
    have htri : ‖I z - c‖ ≤ 1 + ‖c‖ := (norm_sub_le (I z) c).trans (by linarith [hI.2.1 z hzb])
    exact pow_le_pow_left₀ (norm_nonneg _) htri 6
  have hmem : MemHardyP 6 (fun z => I z - c) := ⟨hdiff, hbdd⟩
  -- Show circleMeanPow (I - c) 6 r → innerH6DenComplex (I 0) c as r → 1⁻
  set rc : ℝ := ‖c‖ ^ 2
  set K : ℝ := 9 * rc ^ 2 + 12 * rc + 18 * rc * ‖c‖ + 3 + 12 * ‖c‖ + 12 * rc
  have hK_nonneg : 0 ≤ K := by dsimp only [K, rc]; positivity
  have happrox : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      |circleMeanPow (fun z => I z - c) 6 r - innerH6DenComplex (I 0) c| ≤
        K * (1 - circleMeanPow I 2 r) := by
    intro r ⟨hr0, hr1⟩
    have hsub : closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 := closedBall_subset_ball hr1
    have hI_cont : ContinuousOn I (Metric.sphere 0 r) :=
      hI.1.continuousOn.mono (sphere_subset_closedBall.trans hsub)
    let qf : ℂ → ℂ := fun z => (starRingEnd ℂ) c * I z
    have hqf_diff : DifferentiableOn ℂ qf (Metric.ball 0 1) :=
      (differentiableOn_const _).mul hI.1
    have hqf_mean : ∀ k : ℕ, 1 ≤ k →
        Real.circleAverage (fun z => (qf z ^ k).re) 0 r = ((qf 0) ^ k).re := by
      intro k _
      have hd : DifferentiableOn ℂ (fun z => qf z ^ k) (Metric.ball 0 1) := hqf_diff.pow k
      have hdc : DiffContOnCl ℂ (fun z => qf z ^ k) (Metric.ball 0 |r|) := by
        rw [abs_of_nonneg hr0]
        exact ⟨hd.mono (ball_subset_ball hr1.le),
          hd.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
      have hint : CircleIntegrable (fun z => qf z ^ k) 0 r :=
        ContinuousOn.circleIntegrable hr0 (hd.continuousOn.mono (sphere_subset_closedBall.trans
          hsub))
      have hcomm := Complex.reCLM.circleAverage_comp_comm hint
      have hcomp : (Complex.reCLM ∘ fun z => qf z ^ k) = fun z => (qf z ^ k).re := rfl
      rw [hcomp] at hcomm
      rw [hcomm, hdc.circleAverage]
      rfl
    let Hc : ℂ → ℝ := fun z =>
      (1 + 9 * rc + 9 * rc ^ 2 + rc ^ 3)
        + (-6 * (1 + 3 * rc + rc ^ 2)) * (qf z ^ 1).re
        + (6 * (1 + rc)) * (qf z ^ 2).re
        + (-2) * (qf z ^ 3).re
    have hint_c : CircleIntegrable (fun _ : ℂ => 1 + 9 * rc + 9 * rc ^ 2 + rc ^ 3) 0 r :=
      ContinuousOn.circleIntegrable hr0 continuousOn_const
    have hint_qk : ∀ k : ℕ, CircleIntegrable (fun z => (qf z ^ k).re) 0 r := fun k =>
      ContinuousOn.circleIntegrable hr0
        (Complex.continuous_re.comp_continuousOn
          (((continuousOn_const.mul hI_cont).pow k)))
    have hint_Hc : CircleIntegrable Hc 0 r :=
      circleIntegrable_add (circleIntegrable_add (circleIntegrable_add hint_c
        (circleIntegrable_const_mul _ (hint_qk 1)))
        (circleIntegrable_const_mul _ (hint_qk 2))) (circleIntegrable_const_mul _ (hint_qk 3))
    have hHc_avg : Real.circleAverage Hc 0 r = innerH6DenComplex (I 0) c := by
      dsimp only [Hc]
      rw [Real.circleAverage_fun_add (circleIntegrable_add (circleIntegrable_add hint_c
        (circleIntegrable_const_mul _ (hint_qk 1)))
          (circleIntegrable_const_mul _ (hint_qk 2))) (circleIntegrable_const_mul _ (hint_qk 3)),
        Real.circleAverage_fun_add (circleIntegrable_add hint_c (circleIntegrable_const_mul _
          (hint_qk 1)))
          (circleIntegrable_const_mul _ (hint_qk 2)),
        Real.circleAverage_fun_add hint_c (circleIntegrable_const_mul _ (hint_qk 1)),
        Real.circleAverage_const]
      have hsm : ∀ (a : ℝ) (k : ℕ), 1 ≤ k →
          Real.circleAverage (fun z => a * (qf z ^ k).re) 0 r = a * ((qf 0) ^ k).re := by
        intro a k hk
        have hf : (fun z => a * (qf z ^ k).re) = a • (fun z => (qf z ^ k).re) := rfl
        rw [hf, Real.circleAverage_smul, hqf_mean k hk, smul_eq_mul]
      rw [hsm _ 1 (by omega), hsm _ 2 (by omega), hsm _ 3 (by omega)]
      unfold innerH6DenComplex
      dsimp only [qf, rc]
      simp only [pow_one]
      ring
    have hint_lhs : CircleIntegrable (fun z => ‖I z - c‖ ^ 6) 0 r :=
      ContinuousOn.circleIntegrable hr0 ((hI_cont.sub continuousOn_const).norm.pow 6)
    have hint_diff : CircleIntegrable (fun z => ‖I z - c‖ ^ 6 - Hc z) 0 r :=
      circleIntegrable_sub hint_lhs hint_Hc
    have hint_abs : CircleIntegrable (fun z => |‖I z - c‖ ^ 6 - Hc z|) 0 r :=
      hint_diff.abs
    have hint_I2 : CircleIntegrable (fun z => ‖I z‖ ^ 2) 0 r :=
      ContinuousOn.circleIntegrable hr0 (hI_cont.norm.pow 2)
    have hint_rhs : CircleIntegrable (fun z => K * (1 - ‖I z‖ ^ 2)) 0 r :=
      circleIntegrable_const_mul K (circleIntegrable_sub (ContinuousOn.circleIntegrable hr0
        continuousOn_const) hint_I2)
    have hpt_abs : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
        |‖I z - c‖ ^ 6 - Hc z| ≤ K * (1 - ‖I z‖ ^ 2) := by
      intro z hz
      rw [abs_of_nonneg hr0] at hz
      have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (sphere_subset_closedBall.trans hsub) hz
      have hIz : ‖I z‖ ≤ 1 := hI.2.1 z hzb
      set s : ℝ := ‖I z‖ ^ 2
      have hs0 : 0 ≤ s := sq_nonneg _
      have hs1 : s ≤ 1 := by dsimp only [s]; nlinarith [norm_nonneg (I z)]
      set x : ℝ := (qf z).re
      have hx_abs : |x| ≤ ‖c‖ := by
        calc |x| ≤ ‖qf z‖ := Complex.abs_re_le_norm _
          _ = ‖c‖ * ‖I z‖ := by simp [qf]
          _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hIz (norm_nonneg c)
          _ = ‖c‖ := mul_one _
      have hx2 : x ^ 2 ≤ rc := by
        dsimp only [rc]
        nlinarith [abs_le.mp hx_abs]
      have hHc_eq : Hc z = 1 + 9 * rc + 9 * rc ^ 2 + rc ^ 3
          - 6 * (qf z).re * (1 + 3 * rc + rc ^ 2)
          + 6 * (qf z ^ 2).re * (1 + rc)
          - 2 * (qf z ^ 3).re := by
        dsimp only [Hc]; simp only [pow_one]; ring
      rw [hHc_eq]
      have hrem := norm_sub_pow_six_sub_harmonic_eq (I z) c
      dsimp only at hrem
      change |‖I z - c‖ ^ 6 - (1 + 9 * rc + 9 * rc ^ 2 + rc ^ 3
          - 6 * (qf z).re * (1 + 3 * rc + rc ^ 2)
          + 6 * (qf z ^ 2).re * (1 + rc)
          - 2 * (qf z ^ 3).re)| ≤ K * (1 - s)
      rw [hrem, abs_mul, abs_of_nonpos (by linarith : s - 1 ≤ 0)]
      have hneg : -(s - 1) = 1 - s := by ring
      rw [hneg, mul_comm (1 - s)]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have hrc0 : 0 ≤ rc := sq_nonneg _
      have hbd1 : |9 * rc ^ 2 + 3 * rc * s - 18 * rc * x + 9 * rc + s ^ 2 - 6 * s * x + s + 12 * x
        ^ 2 - 6 * x + 1| ≤
          K := by
        dsimp only [K]
        have hxlo : -‖c‖ ≤ x := (abs_le.mp hx_abs).1
        have hxhi : x ≤ ‖c‖ := (abs_le.mp hx_abs).2
        rw [abs_le]
        constructor <;> nlinarith [norm_nonneg c]
      exact hbd1
    have hdiff_eq : circleMeanPow (fun z => I z - c) 6 r - innerH6DenComplex (I 0) c =
        Real.circleAverage (fun z => ‖I z - c‖ ^ 6 - Hc z) 0 r := by
      unfold circleMeanPow
      rw [Real.circleAverage_fun_sub hint_lhs hint_Hc, hHc_avg]
    have hrhs_avg : Real.circleAverage (fun z => K * (1 - ‖I z‖ ^ 2)) 0 r =
        K * (1 - circleMeanPow I 2 r) := by
      have hsm : (fun z => K * (1 - ‖I z‖ ^ 2)) = K • (fun z => 1 - ‖I z‖ ^ 2) := rfl
      rw [hsm, Real.circleAverage_smul,
        Real.circleAverage_fun_sub (ContinuousOn.circleIntegrable hr0 continuousOn_const) hint_I2,
        Real.circleAverage_const, smul_eq_mul]
      rfl
    rw [hdiff_eq]
    calc |Real.circleAverage (fun z => ‖I z - c‖ ^ 6 - Hc z) 0 r|
        ≤ Real.circleAverage (fun z => |‖I z - c‖ ^ 6 - Hc z|) 0 r :=
          Real.abs_circleAverage_le_circleAverage_abs
      _ ≤ Real.circleAverage (fun z => K * (1 - ‖I z‖ ^ 2)) 0 r :=
          Real.circleAverage_mono hint_abs hint_rhs hpt_abs
      _ = K * (1 - circleMeanPow I 2 r) := hrhs_avg
  -- Deduce limit as r → 1⁻ equals innerH6DenComplex (I 0) c
  have htend : Filter.Tendsto (circleMeanPow (fun z => I z - c) 6) (𝓝[<] (1 : ℝ))
      (𝓝 (innerH6DenComplex (I 0) c)) := by
    have htend0 : Filter.Tendsto (fun r => K * (1 - circleMeanPow I 2 r)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h1 := inner_circleMeanPow_two_tendsto_one hI
      have h2 : Filter.Tendsto (fun r => K * (1 - circleMeanPow I 2 r)) (𝓝[<] (1 : ℝ))
          (𝓝 (K * (1 - 1))) := (tendsto_const_nhds.sub h1).const_mul K
      simpa using h2
    rw [Metric.tendsto_nhds] at htend0 ⊢
    intro ε hε
    filter_upwards [htend0 ε hε, self_mem_nhdsWithin, Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)]
      with r hdist hr1 hr0
    rw [Real.dist_eq] at hdist ⊢
    have hnn : 0 ≤ K * (1 - circleMeanPow I 2 r) := by
      refine mul_nonneg hK_nonneg ?_
      have hle := circleMeanPow_le_hardyNormPow (p := 2)
        ⟨hI.1, by
          refine ⟨1, ?_⟩
          rintro y ⟨r', ⟨hr'0, hr'1⟩, rfl⟩
          unfold circleMeanPow
          refine Real.circleAverage_mono_on_of_le_circle
            (ContinuousOn.circleIntegrable hr'0
              ((hI.1.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball
                hr'1))).norm.pow 2))
            fun z hz => ?_
          rw [abs_of_nonneg hr'0] at hz
          have hle1 := hI.2.1 z ((sphere_subset_closedBall.trans (closedBall_subset_ball hr'1)) hz)
          nlinarith [norm_nonneg (I z)]⟩ hr0.1.le hr1
      rw [hI.2.2] at hle
      linarith
    have hlt : K * (1 - circleMeanPow I 2 r) < ε := by
      rw [sub_zero, abs_of_nonneg hnn] at hdist
      exact hdist
    exact lt_of_le_of_lt (happrox r ⟨hr0.1.le, hr1⟩) hlt
  -- Since circleMeanPow (I - c) 6 is monotone on [0, 1), sSup equals its limit as r → 1⁻
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨circleMeanPow (fun z => I z - c) 6 0, ⟨0, by simp, rfl⟩⟩ ?_
    rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hr1] with R hR1 hRgt
    exact circleMeanPow_even_mono hdiff 3 hr0 hRgt.1.le hR1
  · refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr1 hr0
    exact circleMeanPow_le_hardyNormPow hmem hr0.1.le hr1

/-- **Exact $H^6$ Norm of `B(I - c)` for Every Inner Function `I`:**
For every inner function `I` and every `c : ℂ`,
`‖B(I - c)‖_{H⁶}⁶ = (1 - ‖I 0‖²) (1 + 4 ‖I 0‖² + ‖I 0‖⁴)`. -/
theorem inner_hardyNormPow_backwardShift_six {I : ℂ → ℂ} (hI : IsInnerFunction I) (c : ℂ) :
    hardyNormPow 6 (backwardShift (fun z => I z - c)) = innerH6NumReal ‖I 0‖ := by
  have hmem := (inner_hardyNormPow_sub_const_six hI c).1
  have hB := memHardyP_and_hardyNormPow_backwardShift_eq (m := 3) (by omega) hmem
  have hsub : (fun z => (I z - c) - (I 0 - c)) = fun z => I z - I 0 := by ext z; ring
  rw [hB.2.2, hsub, (inner_hardyNormPow_sub_const_six hI (I 0)).2]
  unfold innerH6DenComplex innerH6NumReal
  set a : ℝ := ‖I 0‖
  have hq : (starRingEnd ℂ) (I 0) * I 0 = ((a ^ 2 : ℝ) : ℂ) := by
    dsimp only [a]
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hre1 : ((starRingEnd ℂ) (I 0) * I 0).re = a ^ 2 := by
    rw [hq, Complex.ofReal_re]
  have hre2 : (((starRingEnd ℂ) (I 0) * I 0) ^ 2).re = a ^ 4 := by
    rw [hq, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
  have hre3 : (((starRingEnd ℂ) (I 0) * I 0) ^ 3).re = a ^ 6 := by
    rw [hq, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
  rw [hre1, hre2, hre3]
  ring

/-- **Main Theorem — Certified Inner-Minus-Constant $H^6$ Ceiling `< 407/100`:**
For EVERY inner function `I` on `𝔻` and EVERY `c : ℂ`:
1. `‖B(I - c)‖_{H⁶}⁶ ≤ (407 / 100) * ‖I - c‖_{H⁶}⁶`,
2. Whenever `0 < ‖I - c‖_{H⁶}⁶`, STRICTLY `‖B(I - c)‖_{H⁶}⁶ < (407 / 100) * ‖I - c‖_{H⁶}⁶`. -/
theorem inner_minus_constant_h6_ceiling {I : ℂ → ℂ} (hI : IsInnerFunction I) (c : ℂ) :
    hardyNormPow 6 (backwardShift (fun z => I z - c)) ≤
      ((407 : ℝ) / 100) * hardyNormPow 6 (fun z => I z - c) ∧
    (0 < hardyNormPow 6 (fun z => I z - c) →
      hardyNormPow 6 (backwardShift (fun z => I z - c)) <
        ((407 : ℝ) / 100) * hardyNormPow 6 (fun z => I z - c)) := by
  have hnum := inner_hardyNormPow_backwardShift_six hI c
  have hden := (inner_hardyNormPow_sub_const_six hI c).2
  have ha0 : 0 ≤ ‖I 0‖ := norm_nonneg _
  have ha1 : ‖I 0‖ ≤ 1 := hI.2.1 0 (mem_ball_self zero_lt_one)
  have hr0 : 0 ≤ ‖c‖ := norm_nonneg _
  have hphase := innerH6DenReal_le_innerH6DenComplex (I 0) c ha1
  have hsos := innerH6_putinar_sos_ceiling ha0 ha1 hr0
  have hgap : (1 - ‖I 0‖) + (‖c‖ - 1) ^ 6 ≤
      2 * (407 * innerH6DenComplex (I 0) c - 100 * innerH6NumReal ‖I 0‖) := by
    linarith
  rw [hnum, hden]
  refine ⟨by linarith [show 0 ≤ (1 - ‖I 0‖) + (‖c‖ - 1) ^ 6 by positivity], fun hpos => ?_⟩
  by_cases ha_eq1 : ‖I 0‖ = 1
  · have hnum0 : innerH6NumReal ‖I 0‖ = 0 := by
      unfold innerH6NumReal; rw [ha_eq1]; ring
    rw [hnum0]
    linarith
  · have h1ma_pos : 0 < 1 - ‖I 0‖ := lt_of_le_of_ne (by linarith) (by intro h; exact ha_eq1 (by
      linarith))
    have hpow_nn : 0 ≤ (‖c‖ - 1) ^ 6 := by positivity
    linarith

/-- **Certified Operator-Norm Ceiling for Inner-Minus-Constant Functions (Table 1 Row 4):**
For every inner function `I` on `𝔻` and every constant `c : ℂ` with `0 < ‖I - c‖_{H⁶}⁶`,
`‖B(I - c)‖_{H⁶} < (12635694 / 10000000) * ‖I - c‖_{H⁶}`. -/
theorem inner_minus_constant_h6_norm_ceiling {I : ℂ → ℂ} (hI : IsInnerFunction I) (c : ℂ)
    (hpos : 0 < hardyNormPow 6 (fun z => I z - c)) :
    hardyNorm 6 (backwardShift (fun z => I z - c)) <
      ((12635694 : ℝ) / 10000000) * hardyNorm 6 (fun z => I z - c) := by
  have hpow := (inner_minus_constant_h6_ceiling hI c).2 hpos
  have h407 : ((407 : ℝ) / 100) < ((12635694 : ℝ) / 10000000) ^ (6 : ℕ) :=
    table1_operator_norm_root_bounds.2.1
  have hstep : hardyNormPow 6 (backwardShift (fun z => I z - c)) <
      ((12635694 : ℝ) / 10000000) ^ (6 : ℕ) * hardyNormPow 6 (fun z => I z - c) :=
    lt_trans hpow (mul_lt_mul_of_pos_right h407 hpos)
  have hBnn : 0 ≤ hardyNormPow 6 (backwardShift (fun z => I z - c)) := by
    have hmem := (inner_hardyNormPow_sub_const_six hI c).1
    have hBmem := (memHardyP_and_hardyNormPow_backwardShift_eq (m := 3) (by norm_num) hmem).2.1
    exact hardyNormPow_nonneg hBmem
  have hroot : (((12635694 : ℝ) / 10000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) =
      (12635694 : ℝ) / 10000000 := by
    simpa using Real.pow_rpow_inv_natCast (x := (12635694 : ℝ) / 10000000)
      (n := 6) (by positivity) (by norm_num)
  unfold hardyNorm
  calc (hardyNormPow 6 (backwardShift (fun z => I z - c))) ^ ((6 : ℝ)⁻¹)
      < (((12635694 : ℝ) / 10000000) ^ (6 : ℕ) *
          hardyNormPow 6 (fun z => I z - c)) ^ ((6 : ℝ)⁻¹) :=
        Real.rpow_lt_rpow hBnn hstep (by positivity)
    _ = (((12635694 : ℝ) / 10000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) *
          (hardyNormPow 6 (fun z => I z - c)) ^ ((6 : ℝ)⁻¹) :=
        Real.mul_rpow (by positivity) hpos.le
    _ = ((12635694 : ℝ) / 10000000) * (hardyNormPow 6 (fun z => I z - c)) ^ ((6 : ℝ)⁻¹) := by
        rw [hroot]

/-- **Unified Headline Theorem (Theorems 1 and 2 on Genuine Mathlib $H^6(\mathbb{D})$):**
Combines the upper bound, explicit degree-8 Möbius lower bound, and inner-minus-constant refutation:
1. Certified upper bound: `‖B f‖_{H⁶} ≤ (1264536656320 / 1000000000000) * ‖f‖_{H⁶}` for all `f ∈
H⁶(𝔻)`.
2. Explicit degree-8 Möbius lower bound: `h6Deg8Witness ∈ H⁶(𝔻)` satisfies
   `‖B f₈‖_{H⁶} > (1264494546052 / 1000000000000) * ‖f₈‖_{H⁶}` (`< 0.00334%` relative bracket).
3. Strict refutation of inner-minus-constant extremality: for every inner function `I` and `c : ℂ`
   with `‖I - c‖_{H⁶}⁶ > 0`,
   `‖B(I - c)‖_{H⁶}⁶ / ‖I - c‖_{H⁶}⁶ < 407 / 100 < ‖B f₈‖_{H⁶}⁶ / ‖f₈‖_{H⁶}⁶`. -/
theorem h6_backwardShift_certified_bracket_and_refutation :
    (∀ {f : ℂ → ℂ}, MemHardyP 6 f →
      hardyNorm 6 (backwardShift f) ≤ ((1264536656320 : ℝ) / 1000000000000) * hardyNorm 6 f) ∧
    (MemHardyP 6 h6Deg8Witness ∧
      0 < hardyNormPow 6 h6Deg8Witness ∧
      ((1264494546052 : ℝ) / 1000000000000) * hardyNorm 6 h6Deg8Witness <
        hardyNorm 6 (backwardShift h6Deg8Witness)) ∧
    (∀ {I : ℂ → ℂ} (c : ℂ), IsInnerFunction I →
      0 < hardyNormPow 6 (fun z => I z - c) →
      hardyNormPow 6 (backwardShift (fun z => I z - c)) / hardyNormPow 6 (fun z => I z - c) <
        ((407 : ℝ) / 100) ∧
      ((407 : ℝ) / 100) <
        hardyNormPow 6 (backwardShift h6Deg8Witness) / hardyNormPow 6 h6Deg8Witness) := by
  have hlb := h6_backwardShift_deg8_lower_bound
  refine ⟨fun hf => h6_backwardShift_norm_le hf, ⟨hlb.1, hlb.2.1, hlb.2.2.2⟩, ?_⟩
  intro I c hI hpos
  have hceil := (inner_minus_constant_h6_ceiling hI c).2 hpos
  refine ⟨(div_lt_iff₀ hpos).mpr hceil, ?_⟩
  rw [lt_div_iff₀ hlb.2.1]
  have h407 : ((407 : ℝ) / 100) < (4087914116330 : ℝ) / 1000000000000 := by norm_num
  exact lt_trans (mul_lt_mul_of_pos_right h407 hlb.2.1) hlb.2.2.1

/-! ## Concrete Non-Vacuity `example` Witnesses -/

/-- Non-vacuity witness 1: the identity function `I(z) = z` is an inner function on `𝔻`. -/
lemma id_isInnerFunction : IsInnerFunction (fun z : ℂ => z) := by
  have hdc : DiffContOnCl ℂ (fun z : ℂ => z) (Metric.ball 0 1) :=
    ⟨differentiableOn_id, continuousOn_id⟩
  have hh2 := hardyNormPow_even_eq_circleMeanPow_one 1 hdc
  refine ⟨differentiableOn_id, fun z hz => (mem_ball_zero_iff.mp hz).le, ?_⟩
  rw [hh2.2]
  unfold circleMeanPow
  have hcongr : Set.EqOn (fun z : ℂ => ‖z‖ ^ 2) (fun _ : ℂ => (1 : ℝ)) (Metric.sphere 0 |(1 :
    ℝ)|) := by
    intro z hz
    dsimp only
    rw [abs_one, mem_sphere_iff_norm, sub_zero] at hz
    rw [hz]; norm_num
  rw [Real.circleAverage_congr_sphere hcongr, Real.circleAverage_const]

/-- Non-vacuity witness 2: applying the certified `H⁶` bracket and inner ceiling to `I(z) = z` at
`c = 0`. -/
example :
    hardyNormPow 6 (backwardShift (fun z : ℂ => z - (0 : ℂ))) /
      hardyNormPow 6 (fun z : ℂ => z - (0 : ℂ)) < ((407 : ℝ) / 100) ∧
    ((407 : ℝ) / 100) <
      hardyNormPow 6 (backwardShift h6Deg8Witness) / hardyNormPow 6 h6Deg8Witness := by
  have hpos : 0 < hardyNormPow 6 (fun z : ℂ => z - (0 : ℂ)) := by
    rw [(inner_hardyNormPow_sub_const_six id_isInnerFunction 0).2]
    unfold innerH6DenComplex
    norm_num
  exact h6_backwardShift_certified_bracket_and_refutation.2.2 0 id_isInnerFunction hpos

/-- Non-vacuity witness 3: `H⁴` exact golden-ratio attainment witness. -/
example :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let f : ℂ → ℂ := fun z => mobiusAtom (Real.sqrt (φ / 2)) z - (((Real.sqrt (2 * φ))⁻¹ : ℝ) : ℂ)
    MemHardyP 4 f ∧ 0 < hardyNormPow 4 f ∧ hardyNormPow 4 (backwardShift f) = φ * hardyNormPow 4
      f :=
  h4_backwardShift_golden_ratio_sharp

end InnerAnalyticBridge

end HardyH6Shift
