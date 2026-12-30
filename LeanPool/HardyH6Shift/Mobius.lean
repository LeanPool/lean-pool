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
public import LeanPool.HardyH6Shift.HarmonicSOS
public import LeanPool.HardyH6Shift.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Möbius–Poisson Integral Equality, Degree-8 $H^6$ Lower Bound & $H^4$ Sharpness
(`Mobius.lean`)

Links the rational Poisson quadratic form `poissonQuadFormQ` to actual Hardy-space circle
averages of explicit holomorphic Möbius polynomials `mobiusPoly a c`, proving:

1. `circleAverage_mobiusPoly_norm_sq_eq_poissonQuadFormQ` and `hardyNormPow_mobiusPoly_h6_ratio`:
   exact `H^6(𝔻)` norm equality for `f(z) = ∑ c_k ((z + a)/(1 + a z))^k` and `B f`.
2. `h6_backwardShift_deg8_lower_bound`: the explicit degree-8 witness `h6Deg8Witness` (`a = 9/10`)
   satisfies `‖B f₈‖_{H^6}^6 > 4.087914116330 * ‖f₈‖_{H^6}^6` and
   `‖B f₈‖_{H^6} > 1.264494546052 * ‖f₈‖_{H^6}`.
3. `h4_backwardShift_golden_ratio_sharp`: exact attainment `‖B f‖_{H^4}^4 = φ * ‖f‖_{H^4}^4`
   by `f(z) = w_{√(φ/2)}(z) - 1/√(2φ)`.
-/

@[expose] public section

open Complex Metric Real Set MeasureTheory
open scoped Topology

namespace HardyH6Shift

section MobiusPoissonAndSharpness

lemma mobiusAtom_denom_ne_zero {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 : ℂ) + (a : ℂ) * z ≠ 0 := by
  intro h0
  have heq : (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
  have hnorm : ‖(a : ℂ) * z‖ = 1 := by rw [heq, norm_neg, norm_one]
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hlt : |a| * ‖z‖ < 1 := by
    calc |a| * ‖z‖ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hz (abs_nonneg a)
      _ = |a| := mul_one _
      _ < 1 := ha
  linarith

lemma mobiusAtom_zero (a : ℝ) : mobiusAtom a 0 = (a : ℂ) := by
  simp [mobiusAtom]

/-- On the unit circle `|z| = 1`, `|w_a(z)| = 1` for every real `a ∈ (-1, 1)`. -/
lemma norm_mobiusAtom_eq_one {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖mobiusAtom a z‖ = 1 := by
  have hden := mobiusAtom_denom_ne_zero ha hz.le
  rw [mobiusAtom, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hsq : ‖z + (a : ℂ)‖ ^ 2 = ‖(1 : ℂ) + (a : ℂ) * z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [hz, one_pow, Complex.normSq_apply] at this
      linarith
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    linear_combination (1 - a ^ 2) * hzsq
  nlinarith [norm_nonneg (z + (a : ℂ)), norm_nonneg ((1 : ℂ) + (a : ℂ) * z)]

/-- `mobiusAtom a` is holomorphic on `closedBall 0 1` whenever `|a| < 1`. -/
lemma mobiusAtom_diffContOnCl {a : ℝ} (ha : |a| < 1) :
    DiffContOnCl ℂ (mobiusAtom a) (Metric.ball 0 1) := by
  have hdiff_cl : DifferentiableOn ℂ (mobiusAtom a) (closedBall 0 1) := by
    intro z hz
    have hnum : DifferentiableAt ℂ (fun w : ℂ => w + (a : ℂ)) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have hden : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) + (a : ℂ) * w) z :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
    have hne : (1 : ℂ) + (a : ℂ) * z ≠ 0 := mobiusAtom_denom_ne_zero ha (mem_closedBall_zero_iff.mp
      hz)
    exact (hnum.div hden hne).differentiableWithinAt
  refine ⟨hdiff_cl.mono ball_subset_closedBall, ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hdiff_cl.continuousOn

lemma evalPolyListQ_diffContOnCl {a : ℝ} (ha : |a| < 1) (c : List ℚ) :
    DiffContOnCl ℂ (mobiusPoly a c) (Metric.ball 0 1) := by
  unfold mobiusPoly
  induction c with
  | nil =>
    exact ⟨differentiableOn_const 0, continuousOn_const⟩
  | cons c0 cs ih =>
    have hw := mobiusAtom_diffContOnCl ha
    refine ⟨(differentiableOn_const _).add (hw.differentiableOn.mul ih.differentiableOn),
      continuousOn_const.add (hw.continuousOn.mul ih.continuousOn)⟩

lemma evalPolyListQ_polyAddQ (p q : List ℚ) (w : ℂ) :
    evalPolyListQ (polyAddQ p q) w = evalPolyListQ p w + evalPolyListQ q w := by
  induction p generalizing q with
  | nil => simp [polyAddQ, evalPolyListQ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddQ, evalPolyListQ]
    | cons b bs =>
      simp only [polyAddQ, evalPolyListQ, ih, Rat.cast_add]
      ring

lemma evalPolyListQ_map_mul (a : ℚ) (q : List ℚ) (w : ℂ) :
    evalPolyListQ (q.map (a * ·)) w = (a : ℂ) * evalPolyListQ q w := by
  induction q with
  | nil => simp [evalPolyListQ]
  | cons b bs ih =>
    simp only [List.map_cons, evalPolyListQ, ih, Rat.cast_mul]
    ring

lemma evalPolyListQ_polyMulQ (p q : List ℚ) (w : ℂ) :
    evalPolyListQ (polyMulQ p q) w = evalPolyListQ p w * evalPolyListQ q w := by
  induction p with
  | nil => simp [polyMulQ, evalPolyListQ]
  | cons a as ih =>
    simp only [polyMulQ, evalPolyListQ_polyAddQ, evalPolyListQ_map_mul, evalPolyListQ, ih,
      Rat.cast_zero, zero_add]
    ring

lemma evalPolyListQ_at_rat (a : ℚ) (c : List ℚ) :
    evalPolyListQ c (a : ℂ) = (polyEvalQ a c : ℂ) := by
  induction c with
  | nil => simp [evalPolyListQ, polyEvalQ]
  | cons c0 cs ih =>
    simp only [evalPolyListQ, polyEvalQ, ih, Rat.cast_add, Rat.cast_mul]

/-- Exact structural recurrence for `poissonQuadFormQ.go`. -/
lemma poissonQuadFormQ_go_eq (a : ℚ) (qs : List ℚ) (fwd acc : ℚ) :
    poissonQuadFormQ.go a qs fwd acc =
      acc + 2 * a * fwd * polyEvalQ a qs + poissonQuadFormQ.go a qs 0 0 := by
  induction qs generalizing fwd acc with
  | nil =>
    simp [poissonQuadFormQ.go, polyEvalQ]
  | cons q1 rest ih =>
    simp only [poissonQuadFormQ.go, polyEvalQ]
    rw [ih (q1 + a * fwd) (acc + q1 * (2 * (q1 + a * fwd) - q1)),
      ih (q1 + a * 0) (0 + q1 * (2 * (q1 + a * 0) - q1))]
    ring

lemma poissonQuadFormQ_cons (a q0 : ℚ) (qs : List ℚ) :
    poissonQuadFormQ a (q0 :: qs) =
      q0 ^ 2 + 2 * a * q0 * polyEvalQ a qs + poissonQuadFormQ a qs := by
  unfold poissonQuadFormQ
  simp only [poissonQuadFormQ.go]
  rw [poissonQuadFormQ_go_eq]
  ring

/-- **Exact Möbius–Poisson Parseval Equality:**
For every `a : ℚ` with `|a| < 1` and every polynomial `q : List ℚ`,
`(2π)⁻¹ ∫_0^{2π} ‖q(w_a(e^{iθ}))‖^2 dθ = poissonQuadFormQ a q`. -/
theorem circleAverage_mobiusPoly_norm_sq_eq_poissonQuadFormQ
    (a : ℚ) (ha : |(a : ℝ)| < 1) (q : List ℚ) :
    Real.circleAverage (fun z => ‖mobiusPoly (a : ℝ) q z‖ ^ 2) 0 1 =
      (poissonQuadFormQ a q : ℝ) := by
  induction q with
  | nil =>
    simp [mobiusPoly, evalPolyListQ, poissonQuadFormQ, poissonQuadFormQ.go,
      Real.circleAverage_const]
  | cons q0 qs ih =>
    have hw_dc := mobiusAtom_diffContOnCl ha
    have hqs_dc := evalPolyListQ_diffContOnCl ha qs
    have hprod_dc : DiffContOnCl ℂ (fun z => mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z)
        (Metric.ball 0 1) := ⟨hw_dc.differentiableOn.mul hqs_dc.differentiableOn,
          hw_dc.continuousOn.mul hqs_dc.continuousOn⟩
    have hw_cont : ContinuousOn (mobiusAtom (a : ℝ)) (Metric.sphere 0 1) :=
      hw_dc.continuousOn.mono (sphere_subset_closedBall.trans_eq (closure_ball 0 one_ne_zero).symm)
    have hqs_cont : ContinuousOn (mobiusPoly (a : ℝ) qs) (Metric.sphere 0 1) :=
      hqs_dc.continuousOn.mono (sphere_subset_closedBall.trans_eq (closure_ball 0 one_ne_zero).symm)
    -- On |z| = 1, ‖q0 + w_a(z) * Q(w_a(z))‖^2 = q0^2 + 2 * q0 * Re(w_a(z) * Q(w_a(z))) +
    -- ‖Q(w_a(z))‖^2
    have hcongr : Set.EqOn
        (fun z => ‖mobiusPoly (a : ℝ) (q0 :: qs) z‖ ^ 2)
        (fun z => ((q0 : ℝ) ^ 2 + 2 * (q0 : ℝ) * (mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs
          z).re)
          + ‖mobiusPoly (a : ℝ) qs z‖ ^ 2)
        (Metric.sphere 0 |(1 : ℝ)|) := by
      intro z hz
      dsimp only
      rw [abs_one, mem_sphere_iff_norm, sub_zero] at hz
      have hwn : ‖mobiusAtom (a : ℝ) z‖ = 1 := norm_mobiusAtom_eq_one ha hz
      simp only [mobiusPoly, evalPolyListQ]
      set u : ℂ := mobiusAtom (a : ℝ) z * evalPolyListQ qs (mobiusAtom (a : ℝ) z)
      have hun : ‖u‖ ^ 2 = ‖evalPolyListQ qs (mobiusAtom (a : ℝ) z)‖ ^ 2 := by
        dsimp only [u]
        rw [Complex.norm_mul, hwn, one_mul]
      rw [← Complex.normSq_eq_norm_sq, ← hun, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ratCast_re,
        Complex.ratCast_im, zero_add]
      ring
    rw [Real.circleAverage_congr_sphere hcongr]
    have hint_c : CircleIntegrable (fun _ : ℂ => (q0 : ℝ) ^ 2) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one continuousOn_const
    have hint_re : CircleIntegrable
        (fun z => (mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z).re) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        (Complex.continuous_re.comp_continuousOn (hw_cont.mul hqs_cont))
    have hint_qs : CircleIntegrable (fun z => ‖mobiusPoly (a : ℝ) qs z‖ ^ 2) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one (hqs_cont.norm.pow 2)
    rw [Real.circleAverage_fun_add (circleIntegrable_add hint_c (circleIntegrable_const_mul (2 *
      (q0 : ℝ)) hint_re)) hint_qs,
      Real.circleAverage_fun_add hint_c (circleIntegrable_const_mul (2 * (q0 : ℝ)) hint_re),
      Real.circleAverage_const, ih]
    -- Evaluate circleAverage of Re(w_a(z) * Q(w_a(z))) via DiffContOnCl.circleAverage
    have hint_prod : CircleIntegrable (fun z => mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z) 0
      1 :=
      ContinuousOn.circleIntegrable zero_le_one (hw_cont.mul hqs_cont)
    have hmean_re : Real.circleAverage
        (fun z => (mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z).re) 0 1 =
          (a : ℝ) * (polyEvalQ a qs : ℝ) := by
      have hcomp : (Complex.reCLM ∘ fun z => mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z) =
          fun z => (mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z).re := rfl
      have hcomm := Complex.reCLM.circleAverage_comp_comm hint_prod
      rw [hcomp] at hcomm
      have havg : Real.circleAverage (fun z => mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z) 0 1 =
          mobiusAtom (a : ℝ) 0 * mobiusPoly (a : ℝ) qs 0 := by
        exact (by simpa only [abs_one] using hprod_dc :
          DiffContOnCl ℂ (fun z => mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z)
            (Metric.ball 0 |(1 : ℝ)|)).circleAverage
      rw [hcomm, havg, mobiusAtom_zero, mobiusPoly, mobiusAtom_zero]
      have hcast : ((a : ℝ) : ℂ) = (a : ℂ) := by simp
      rw [hcast, evalPolyListQ_at_rat]
      simp [Complex.reCLM_apply, Complex.mul_re]
    have hsm : (fun z => 2 * (q0 : ℝ) * (mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z).re) =
        (2 * (q0 : ℝ)) • (fun z => (mobiusAtom (a : ℝ) z * mobiusPoly (a : ℝ) qs z).re) := rfl
    rw [hsm, Real.circleAverage_smul, hmean_re, smul_eq_mul, poissonQuadFormQ_cons]
    push_cast
    ring

/-- **Exact $H^6(\mathbb{D})$ Norm Ratio for Explicit Holomorphic `mobiusPoly`:**
For any rational `a ∈ (-1, 1)` and nonempty `c : List ℚ`, `mobiusPoly a c ∈ H^6(𝔻)` and:
- `‖mobiusPoly a c‖_{H^6}^6 = poissonQuadFormQ a (c^3)`,
- `‖B (mobiusPoly a c)‖_{H^6}^6 = poissonQuadFormQ a (g^3)` where `g = (c_0 - f(0)) :: rest`,
- `‖B (mobiusPoly a c)‖_{H^6}^6 / ‖mobiusPoly a c‖_{H^6}^6 = h6PoissonRatioQ a c`. -/
theorem hardyNormPow_mobiusPoly_h6_ratio (a : ℚ) (ha : |(a : ℝ)| < 1) (c0 : ℚ) (rest : List ℚ) :
    let c := c0 :: rest
    let f0 := polyEvalQ a c
    let g := (c0 - f0) :: rest
    MemHardyP 6 (mobiusPoly (a : ℝ) c) ∧
    hardyNormPow 6 (mobiusPoly (a : ℝ) c) =
      (poissonQuadFormQ a (polyMulQ (polyMulQ c c) c) : ℝ) ∧
    hardyNormPow 6 (backwardShift (mobiusPoly (a : ℝ) c)) =
      (poissonQuadFormQ a (polyMulQ (polyMulQ g g) g) : ℝ) ∧
    hardyNormPow 6 (backwardShift (mobiusPoly (a : ℝ) c)) /
      hardyNormPow 6 (mobiusPoly (a : ℝ) c) = (h6PoissonRatioQ a c : ℝ) := by
  intro c f0 g
  have hc_dc := evalPolyListQ_diffContOnCl ha c
  have hg_dc := evalPolyListQ_diffContOnCl ha g
  have hc_h6 := hardyNormPow_even_eq_circleMeanPow_one 3 hc_dc
  have hg_h6 := hardyNormPow_even_eq_circleMeanPow_one 3 hg_dc
  have hf_sub : (fun z => mobiusPoly (a : ℝ) c z - mobiusPoly (a : ℝ) c 0) = mobiusPoly (a : ℝ)
    g := by
    ext z
    simp only [mobiusPoly, mobiusAtom_zero, c, g, f0]
    have hcast : ((a : ℝ) : ℂ) = (a : ℂ) := by simp
    rw [hcast, evalPolyListQ_at_rat]
    simp only [evalPolyListQ, Rat.cast_sub]
    ring
  have hnorm_c : hardyNormPow 6 (mobiusPoly (a : ℝ) c) =
      (poissonQuadFormQ a (polyMulQ (polyMulQ c c) c) : ℝ) := by
    rw [hc_h6.2]
    unfold circleMeanPow
    have hcube : (fun z => ‖mobiusPoly (a : ℝ) c z‖ ^ 6) =
        fun z => ‖mobiusPoly (a : ℝ) (polyMulQ (polyMulQ c c) c) z‖ ^ 2 := by
      ext z
      simp only [mobiusPoly, evalPolyListQ_polyMulQ, Complex.norm_mul]
      ring
    rw [hcube]
    exact circleAverage_mobiusPoly_norm_sq_eq_poissonQuadFormQ a ha (polyMulQ (polyMulQ c c) c)
  have hnorm_B : hardyNormPow 6 (backwardShift (mobiusPoly (a : ℝ) c)) =
      (poissonQuadFormQ a (polyMulQ (polyMulQ g g) g) : ℝ) := by
    have hB := memHardyP_and_hardyNormPow_backwardShift_eq (m := 3) (by omega) hc_h6.1
    rw [hB.2.2, hf_sub, hg_h6.2]
    unfold circleMeanPow
    have hcube : (fun z => ‖mobiusPoly (a : ℝ) g z‖ ^ 6) =
        fun z => ‖mobiusPoly (a : ℝ) (polyMulQ (polyMulQ g g) g) z‖ ^ 2 := by
      ext z
      simp only [mobiusPoly, evalPolyListQ_polyMulQ, Complex.norm_mul]
      ring
    rw [hcube]
    exact circleAverage_mobiusPoly_norm_sq_eq_poissonQuadFormQ a ha (polyMulQ (polyMulQ g g) g)
  refine ⟨hc_h6.1, hnorm_c, hnorm_B, ?_⟩
  rw [hnorm_c, hnorm_B]
  unfold h6PoissonRatioQ
  dsimp only [c, f0, g]
  push_cast
  rfl

/-- **Certified Degree-3 Lower-Bound Witness on Genuine $H^6(\mathbb{D})$ (Table 1 Row 3):**
The explicit degree-3 Möbius polynomial `h6Deg3Witness ∈ H^6(𝔻)` at `a = 9/10` has strictly
positive `H^6` norm and satisfies:
- `‖B f₃‖_{H^6}^6 > 4.08720971 * ‖f₃‖_{H^6}^6`,
- `‖B f₃‖_{H^6} > 1.2644582 * ‖f₃‖_{H^6}`. -/
theorem h6_backwardShift_deg3_lower_bound :
    MemHardyP 6 h6Deg3Witness ∧
    0 < hardyNormPow 6 h6Deg3Witness ∧
    ((408720971 : ℝ) / 100000000) * hardyNormPow 6 h6Deg3Witness <
      hardyNormPow 6 (backwardShift h6Deg3Witness) ∧
    ((12644582 : ℝ) / 10000000) * hardyNorm 6 h6Deg3Witness <
      hardyNorm 6 (backwardShift h6Deg3Witness) := by
  have ha : |((9 / 10 : ℚ) : ℝ)| < 1 := by norm_num
  have hrat := hardyNormPow_mobiusPoly_h6_ratio (9 / 10) ha (-8 / 25) [1, -1 / 10, 1 / 20]
  dsimp only at hrat
  have hfw_eq : mobiusPoly ((9 / 10 : ℚ) : ℝ) h6Deg3WitnessCoeffs = h6Deg3Witness := by
    ext z; unfold h6Deg3Witness h6Deg3WitnessCoeffs; norm_num
  have hmem : MemHardyP 6 h6Deg3Witness := by rw [← hfw_eq]; exact hrat.1
  have hbr := h6_poisson_deg8_lower_bound_and_bracket
  dsimp only at hbr
  have hratio_gt : ((408720971 : ℝ) / 100000000) <
      (h6PoissonRatioQ (9 / 10) h6Deg3WitnessCoeffs : ℝ) := by
    have hq : (((408720971 / 100000000 : ℚ) : ℝ)) <
        (h6PoissonRatioQ (9 / 10) h6Deg3WitnessCoeffs : ℝ) := by
      unfold h6Deg3WitnessCoeffs
      exact_mod_cast hbr.1
    simpa using hq
  have hden_pos : 0 < hardyNormPow 6 h6Deg3Witness := by
    have h0 : 0 < circleMeanPow h6Deg3Witness 6 0 := by
      unfold circleMeanPow h6Deg3Witness h6Deg3WitnessCoeffs mobiusPoly
      rw [Real.circleAverage_zero, mobiusAtom_zero]
      have hcast : ((9 / 10 : ℝ) : ℂ) = ((9 / 10 : ℚ) : ℂ) := by norm_num
      rw [hcast, evalPolyListQ_at_rat]
      have hval : polyEvalQ (9 / 10) [-8 / 25, 1, -1 / 10, 1 / 20] = 10709 / 20000 := by
        simp only [polyEvalQ]; norm_num
      rw [hval]
      have hne : ((10709 / 20000 : ℚ) : ℂ) ≠ 0 := by norm_num
      exact pow_pos (norm_pos_iff.mpr hne) 6
    exact lt_of_lt_of_le h0 (circleMeanPow_le_hardyNormPow hmem le_rfl zero_lt_one)
  have hratio_eq : hardyNormPow 6 (backwardShift h6Deg3Witness) / hardyNormPow 6 h6Deg3Witness =
      (h6PoissonRatioQ (9 / 10) h6Deg3WitnessCoeffs : ℝ) := by
    rw [← hfw_eq]; exact hrat.2.2.2
  have hpow_lt : ((408720971 : ℝ) / 100000000) * hardyNormPow 6 h6Deg3Witness <
      hardyNormPow 6 (backwardShift h6Deg3Witness) := by
    rw [← hratio_eq] at hratio_gt
    exact (lt_div_iff₀ hden_pos).mp hratio_gt
  have hlb6 : ((12644582 : ℝ) / 10000000) ^ (6 : ℕ) < ((408720971 : ℝ) / 100000000) :=
    table1_operator_norm_root_bounds.1
  have hstep : ((12644582 : ℝ) / 10000000) ^ (6 : ℕ) * hardyNormPow 6 h6Deg3Witness <
      hardyNormPow 6 (backwardShift h6Deg3Witness) :=
    lt_trans (mul_lt_mul_of_pos_right hlb6 hden_pos) hpow_lt
  have hroot : (((12644582 : ℝ) / 10000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) =
      (12644582 : ℝ) / 10000000 := by
    simpa using Real.pow_rpow_inv_natCast (x := (12644582 : ℝ) / 10000000)
      (n := 6) (by positivity) (by norm_num)
  have hnorm_lt : ((12644582 : ℝ) / 10000000) * hardyNorm 6 h6Deg3Witness <
      hardyNorm 6 (backwardShift h6Deg3Witness) := by
    unfold hardyNorm
    calc ((12644582 : ℝ) / 10000000) * (hardyNormPow 6 h6Deg3Witness) ^ ((6 : ℝ)⁻¹)
        = (((12644582 : ℝ) / 10000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) *
            (hardyNormPow 6 h6Deg3Witness) ^ ((6 : ℝ)⁻¹) := by rw [hroot]
      _ = (((12644582 : ℝ) / 10000000) ^ (6 : ℕ) * hardyNormPow 6 h6Deg3Witness) ^ ((6 : ℝ)⁻¹) := by
          rw [← Real.mul_rpow (by positivity) hden_pos.le]
      _ < (hardyNormPow 6 (backwardShift h6Deg3Witness)) ^ ((6 : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (by positivity) hstep (by positivity)
  exact ⟨hmem, hden_pos, hpow_lt, hnorm_lt⟩

/-- **Main Lower-Bound & Bracket Theorem on Genuine $H^6(\mathbb{D})$:**
The explicit holomorphic function `h6Deg8Witness ∈ H^6(𝔻)` has strictly positive `H^6` norm and
satisfies:
- `‖B f₈‖_{H^6}^6 / ‖f₈‖_{H^6}^6 > 4087914116330 / 1000000000000`,
- `‖B f₈‖_{H^6} > (1264494546052 / 1000000000000) * ‖f₈‖_{H^6}`,
pinning the backward-shift operator norm on `H^6(𝔻)` inside `[1.264494546052, 1.264536656320]`
(relative width `< 0.00334%`). -/
theorem h6_backwardShift_deg8_lower_bound :
    MemHardyP 6 h6Deg8Witness ∧
    0 < hardyNormPow 6 h6Deg8Witness ∧
    ((4087914116330 : ℝ) / 1000000000000) * hardyNormPow 6 h6Deg8Witness <
      hardyNormPow 6 (backwardShift h6Deg8Witness) ∧
    ((1264494546052 : ℝ) / 1000000000000) * hardyNorm 6 h6Deg8Witness <
      hardyNorm 6 (backwardShift h6Deg8Witness) := by
  have ha : |((9 / 10 : ℚ) : ℝ)| < 1 := by norm_num
  have hrat := hardyNormPow_mobiusPoly_h6_ratio (9 / 10) ha (-1621 / 5000)
    [1, -1003 / 10000, 493 / 10000, 7 / 5000, 41 / 10000, 1 / 1000, 3 / 5000, 3 / 10000]
  dsimp only at hrat
  have hfw_eq : mobiusPoly ((9 / 10 : ℚ) : ℝ) h6Deg8WitnessCoeffs = h6Deg8Witness := by
    ext z; unfold h6Deg8Witness h6Deg8WitnessCoeffs; norm_num
  have hmem : MemHardyP 6 h6Deg8Witness := by rw [← hfw_eq]; exact hrat.1
  have hbr := h6_poisson_deg8_lower_bound_and_bracket
  dsimp only at hbr
  have hratio_gt : ((4087914116330 : ℝ) / 1000000000000) <
      (h6PoissonRatioQ (9 / 10) h6Deg8WitnessCoeffs : ℝ) := by
    have hq : (((4087914116330 / 1000000000000 : ℚ) : ℝ)) <
        (h6PoissonRatioQ (9 / 10) h6Deg8WitnessCoeffs : ℝ) := by
      unfold h6Deg8WitnessCoeffs
      exact_mod_cast hbr.2.1
    simpa using hq
  have hden_pos : 0 < hardyNormPow 6 h6Deg8Witness := by
    have h0 : 0 < circleMeanPow h6Deg8Witness 6 0 := by
      unfold circleMeanPow h6Deg8Witness h6Deg8WitnessCoeffs mobiusPoly
      rw [Real.circleAverage_zero, mobiusAtom_zero]
      have hcast : ((9 / 10 : ℝ) : ℂ) = ((9 / 10 : ℚ) : ℂ) := by norm_num
      rw [hcast, evalPolyListQ_at_rat]
      have hval : polyEvalQ (9 / 10) [-1621 / 5000, 1, -1003 / 10000, 493 / 10000, 7 / 5000,
          41 / 10000, 1 / 1000, 3 / 5000, 3 / 10000] = 534783808303 / 1000000000000 := by
        simp only [polyEvalQ]; norm_num
      rw [hval]
      have hne : ((534783808303 / 1000000000000 : ℚ) : ℂ) ≠ 0 := by norm_num
      exact pow_pos (norm_pos_iff.mpr hne) 6
    exact lt_of_lt_of_le h0 (circleMeanPow_le_hardyNormPow hmem le_rfl zero_lt_one)
  have hratio_eq : hardyNormPow 6 (backwardShift h6Deg8Witness) / hardyNormPow 6 h6Deg8Witness =
      (h6PoissonRatioQ (9 / 10) h6Deg8WitnessCoeffs : ℝ) := by
    rw [← hfw_eq]; exact hrat.2.2.2
  have hpow_lt : ((4087914116330 : ℝ) / 1000000000000) * hardyNormPow 6 h6Deg8Witness <
      hardyNormPow 6 (backwardShift h6Deg8Witness) := by
    rw [← hratio_eq] at hratio_gt
    exact (lt_div_iff₀ hden_pos).mp hratio_gt
  have hlb6 : ((1264494546052 : ℝ) / 1000000000000) ^ (6 : ℕ) <
      ((4087914116330 : ℝ) / 1000000000000) := by norm_num
  have hstep : ((1264494546052 : ℝ) / 1000000000000) ^ (6 : ℕ) * hardyNormPow 6 h6Deg8Witness <
      hardyNormPow 6 (backwardShift h6Deg8Witness) :=
    lt_trans (mul_lt_mul_of_pos_right hlb6 hden_pos) hpow_lt
  have hroot : (((1264494546052 : ℝ) / 1000000000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) =
      (1264494546052 : ℝ) / 1000000000000 := by
    simpa using Real.pow_rpow_inv_natCast (x := (1264494546052 : ℝ) / 1000000000000)
      (n := 6) (by positivity) (by norm_num)
  have hnorm_lt : ((1264494546052 : ℝ) / 1000000000000) * hardyNorm 6 h6Deg8Witness <
      hardyNorm 6 (backwardShift h6Deg8Witness) := by
    unfold hardyNorm
    calc ((1264494546052 : ℝ) / 1000000000000) * (hardyNormPow 6 h6Deg8Witness) ^ ((6 : ℝ)⁻¹)
        = (((1264494546052 : ℝ) / 1000000000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) *
            (hardyNormPow 6 h6Deg8Witness) ^ ((6 : ℝ)⁻¹) := by rw [hroot]
      _ = (((1264494546052 : ℝ) / 1000000000000) ^ (6 : ℕ) *
            hardyNormPow 6 h6Deg8Witness) ^ ((6 : ℝ)⁻¹) :=
          (Real.mul_rpow (by positivity) hden_pos.le).symm
      _ < (hardyNormPow 6 (backwardShift h6Deg8Witness)) ^ ((6 : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (by positivity) hstep (by positivity)
  exact ⟨hmem, hden_pos, hpow_lt, hnorm_lt⟩

/-- Helper: exact circle average of `‖mobiusAtom a z - c‖ ^ 4` for real `a ∈ (-1, 1)` and `c ∈ ℝ`.
-/
lemma circleAverage_mobiusAtom_sub_real_pow_four (a c : ℝ) (ha : |a| < 1) :
    Real.circleAverage (fun z => ‖mobiusAtom a z - (c : ℂ)‖ ^ 4) 0 1 =
      1 + 4 * c ^ 2 + c ^ 4 - 4 * a * c * (1 + c ^ 2) + 2 * a ^ 2 * c ^ 2 := by
  have hw_dc := mobiusAtom_diffContOnCl ha
  have hw_cont : ContinuousOn (mobiusAtom a) (Metric.sphere 0 1) :=
    hw_dc.continuousOn.mono (sphere_subset_closedBall.trans_eq (closure_ball 0 one_ne_zero).symm)
  -- On |z| = 1, |w_a(z)| = 1, so |w_a(z) - c|^4 = (1 + c^2 - 2 c Re(w_a(z)))^2
  -- = 1 + 4 c^2 + c^4 - 4 c (1 + c^2) Re(w_a(z)) + 2 c^2 Re(w_a(z)^2)
  have hcongr : Set.EqOn (fun z => ‖mobiusAtom a z - (c : ℂ)‖ ^ 4)
      (fun z => (1 + 4 * c ^ 2 + c ^ 4) + (-4 * c * (1 + c ^ 2)) * (mobiusAtom a z).re +
        (2 * c ^ 2) * (mobiusAtom a z ^ 2).re) (Metric.sphere 0 |(1 : ℝ)|) := by
    intro z hz
    dsimp only
    rw [abs_one, mem_sphere_iff_norm, sub_zero] at hz
    have hwn : ‖mobiusAtom a z‖ = 1 := norm_mobiusAtom_eq_one ha hz
    set w : ℂ := mobiusAtom a z
    have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [hwn, one_pow, Complex.normSq_apply] at this
      linarith
    have h4 : ‖w - (c : ℂ)‖ ^ 4 = ((w.re - c) ^ 2 + w.im ^ 2) ^ 2 := by
      simpa using complex_norm_pow_four (w - (c : ℂ))
    have hre2 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      simp [pow_two, Complex.mul_re]
    rw [h4, hre2]
    nlinarith
  rw [Real.circleAverage_congr_sphere hcongr]
  have hint_c : CircleIntegrable (fun _ : ℂ => 1 + 4 * c ^ 2 + c ^ 4) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one continuousOn_const
  have hint_w1 : CircleIntegrable (fun z => (mobiusAtom a z).re) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (Complex.continuous_re.comp_continuousOn hw_cont)
  have hint_w2 : CircleIntegrable (fun z => (mobiusAtom a z ^ 2).re) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      (Complex.continuous_re.comp_continuousOn (hw_cont.pow 2))
  rw [Real.circleAverage_fun_add (circleIntegrable_add hint_c (circleIntegrable_const_mul _
    hint_w1)) (circleIntegrable_const_mul _ hint_w2),
    Real.circleAverage_fun_add hint_c (circleIntegrable_const_mul _ hint_w1),
      Real.circleAverage_const]
  have hm1 : Real.circleAverage (fun z => (mobiusAtom a z).re) 0 1 = a := by
    have hint_c1 : CircleIntegrable (mobiusAtom a) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one hw_cont
    have hcomm := Complex.reCLM.circleAverage_comp_comm hint_c1
    have hcomp : (Complex.reCLM ∘ mobiusAtom a) = fun z => (mobiusAtom a z).re := rfl
    rw [hcomp] at hcomm
    have havg : Real.circleAverage (mobiusAtom a) 0 1 = mobiusAtom a 0 := by
      exact (by simpa only [abs_one] using hw_dc :
        DiffContOnCl ℂ (mobiusAtom a) (Metric.ball 0 |(1 : ℝ)|)).circleAverage
    rw [hcomm, havg, mobiusAtom_zero]
    simp
  have hm2 : Real.circleAverage (fun z => (mobiusAtom a z ^ 2).re) 0 1 = a ^ 2 := by
    have hint_c2 : CircleIntegrable (fun z => mobiusAtom a z ^ 2) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one (hw_cont.pow 2)
    have hcomm := Complex.reCLM.circleAverage_comp_comm hint_c2
    have hcomp : (Complex.reCLM ∘ fun z => mobiusAtom a z ^ 2) = fun z => (mobiusAtom a z ^
      2).re := rfl
    rw [hcomp] at hcomm
    have hw2_dc : DiffContOnCl ℂ (fun z => mobiusAtom a z ^ 2) (Metric.ball 0 1) :=
      ⟨hw_dc.differentiableOn.pow 2, hw_dc.continuousOn.pow 2⟩
    have havg : Real.circleAverage (fun z => mobiusAtom a z ^ 2) 0 1 = mobiusAtom a 0 ^ 2 := by
      exact (by simpa only [abs_one] using hw2_dc :
        DiffContOnCl ℂ (fun z => mobiusAtom a z ^ 2) (Metric.ball 0 |(1 : ℝ)|)).circleAverage
    rw [hcomm, havg, mobiusAtom_zero]
    simp [pow_two, Complex.mul_re]
  have hsm1 : (fun z => (-4 * c * (1 + c ^ 2)) * (mobiusAtom a z).re) =
      (-4 * c * (1 + c ^ 2)) • (fun z => (mobiusAtom a z).re) := rfl
  have hsm2 : (fun z => (2 * c ^ 2) * (mobiusAtom a z ^ 2).re) =
      (2 * c ^ 2) • (fun z => (mobiusAtom a z ^ 2).re) := rfl
  rw [hsm1, hsm2, Real.circleAverage_smul, Real.circleAverage_smul, hm1, hm2, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Matching $H^4(\mathbb{D})$ Sharpness Witness — Exact `‖B‖_{H^4}^4 = φ`:**
The concrete holomorphic function `f(z) = (z + √(φ/2))/(1 + √(φ/2) z) - 1/√(2φ)` belongs to
`H^4(𝔻)`,
has strictly positive `H^4` norm, and attains exact equality `‖B f‖_{H^4}^4 = φ * ‖f‖_{H^4}^4`. -/
theorem h4_backwardShift_golden_ratio_sharp :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let a : ℝ := Real.sqrt (φ / 2)
    let c : ℝ := (Real.sqrt (2 * φ))⁻¹
    let f : ℂ → ℂ := fun z => mobiusAtom a z - (c : ℂ)
    MemHardyP 4 f ∧
    0 < hardyNormPow 4 f ∧
    hardyNormPow 4 (backwardShift f) = φ * hardyNormPow 4 f := by
  intro φ a c f
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hφ_gt : 1 < φ := by dsimp only [φ]; linarith
  have hφ_lt : φ < 2 := by dsimp only [φ]; linarith
  have hφ_pos : 0 < φ := by linarith
  have hφ_eq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = φ / 2 := Real.sq_sqrt (by positivity)
  have ha_lt1 : |a| < 1 := by
    rw [abs_of_nonneg ha_nonneg]
    have h1 : a < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    simpa using h1
  have hc_sq : c ^ 2 = (2 * φ)⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hac : a * c = 1 / 2 := by
    dsimp only [a, c]
    have h2φ : Real.sqrt (2 * φ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    rw [mul_inv_eq_iff_eq_mul₀ h2φ]
    have hsq : (Real.sqrt (φ / 2)) ^ 2 = (1 / 2 * Real.sqrt (2 * φ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      ring
    nlinarith [Real.sqrt_nonneg (φ / 2), Real.sqrt_nonneg (2 * φ)]
  have hw_dc := mobiusAtom_diffContOnCl ha_lt1
  have hf_dc : DiffContOnCl ℂ f (Metric.ball 0 1) :=
    ⟨hw_dc.differentiableOn.sub (differentiableOn_const _),
      hw_dc.continuousOn.sub continuousOn_const⟩
  have hsub_dc : DiffContOnCl ℂ (fun z => mobiusAtom a z - (a : ℂ)) (Metric.ball 0 1) :=
    ⟨hw_dc.differentiableOn.sub (differentiableOn_const _),
      hw_dc.continuousOn.sub continuousOn_const⟩
  have hf_h4 := hardyNormPow_even_eq_circleMeanPow_one 2 hf_dc
  have hsub_h4 := hardyNormPow_even_eq_circleMeanPow_one 2 hsub_dc
  have hB := memHardyP_and_hardyNormPow_backwardShift_eq (m := 2) (by omega) hf_h4.1
  have hf_sub_eq : (fun z => f z - f 0) = fun z => mobiusAtom a z - (a : ℂ) := by
    ext z; simp [f, mobiusAtom_zero]
  have hnf : hardyNormPow 4 f =
      1 + 4 * c ^ 2 + c ^ 4 - 4 * a * c * (1 + c ^ 2) + 2 * a ^ 2 * c ^ 2 := by
    rw [hf_h4.2]
    exact circleAverage_mobiusAtom_sub_real_pow_four a c ha_lt1
  have hnB : hardyNormPow 4 (backwardShift f) = 1 - a ^ 4 := by
    rw [hB.2.2, hf_sub_eq, hsub_h4.2]
    have h0 := circleAverage_mobiusAtom_sub_real_pow_four a a ha_lt1
    unfold circleMeanPow
    rw [h0]
    ring
  have hnf_val : hardyNormPow 4 f = (3 - φ) / (4 * φ) := by
    rw [hnf]
    have h4 : c ^ 4 = (4 * φ ^ 2)⁻¹ := by
      calc c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ = ((2 * φ)⁻¹) ^ 2 := by rw [hc_sq]
        _ = (4 * φ ^ 2)⁻¹ := by field_simp; ring
    have ha2c2 : a ^ 2 * c ^ 2 = 1 / 4 := by
      calc a ^ 2 * c ^ 2 = (a * c) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [hac]
        _ = 1 / 4 := by norm_num
    rw [show 2 * a ^ 2 * c ^ 2 = 2 * (a ^ 2 * c ^ 2) by ring, h4, ha2c2]
    have h4ac : 4 * a * c * (1 + c ^ 2) = 2 * (1 + (2 * φ)⁻¹) := by
      rw [show 4 * a * c = 4 * (a * c) by ring, hac, hc_sq]; ring
    rw [h4ac, hc_sq]
    have hφne : φ ≠ 0 := hφ_pos.ne'
    field_simp
    nlinarith [hφ_eq]
  have hnB_val : hardyNormPow 4 (backwardShift f) = (3 - φ) / 4 := by
    rw [hnB]
    have ha4 : a ^ 4 = φ ^ 2 / 4 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = (φ / 2) ^ 2 := by rw [ha_sq]
        _ = φ ^ 2 / 4 := by ring
    rw [ha4]
    linarith [hφ_eq]
  refine ⟨hf_h4.1, ?_, ?_⟩
  · rw [hnf_val]; exact div_pos (by linarith) (by positivity)
  · rw [hnB_val, hnf_val]
    have hφne : φ ≠ 0 := hφ_pos.ne'
    field_simp

/-! ## Concrete Non-Vacuity `example` Witnesses -/

/-- Non-vacuity witness 1: `h6Deg8Witness ∈ H⁶(𝔻)` satisfies both the upper and lower `H⁶` bounds.
-/
example :
    ((1264494546052 : ℝ) / 1000000000000) * hardyNorm 6 h6Deg8Witness <
      hardyNorm 6 (backwardShift h6Deg8Witness) ∧
    hardyNorm 6 (backwardShift h6Deg8Witness) ≤
      ((1264536656320 : ℝ) / 1000000000000) * hardyNorm 6 h6Deg8Witness :=
  ⟨h6_backwardShift_deg8_lower_bound.2.2.2,
    h6_backwardShift_norm_le h6_backwardShift_deg8_lower_bound.1⟩

/-- Non-vacuity witness 2: `H⁴` golden-ratio attainment witness satisfies both `≤ φ` and `= φ`. -/
example :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let f : ℂ → ℂ := fun z => mobiusAtom (Real.sqrt (φ / 2)) z - (((Real.sqrt (2 * φ))⁻¹ : ℝ) : ℂ)
    hardyNormPow 4 (backwardShift f) = φ * hardyNormPow 4 f :=
  h4_backwardShift_golden_ratio_sharp.2.2

end MobiusPoissonAndSharpness

end HardyH6Shift
