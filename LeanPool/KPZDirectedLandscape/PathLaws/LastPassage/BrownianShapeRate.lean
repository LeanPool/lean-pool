/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Characteristic rates and the Brownian shape exponent

The deterministic upper-tail calculation in `cor:BDPLyapunov` and the
rate-function remark used in `thm:BDPRTRF`. Positive parameters are part of
the domain of each rate and of the cumulant. No probability law is used here.
-/

@[expose] public section

namespace PathLaws.LastPassage

open MeasureTheory Set

noncomputable section

/-- The smaller characteristic rate in the calculation of `cor:BDPLyapunov`. -/
def brownianLowerRate (n T : ℝ) (_hn : 0 < n) (_hT : 0 < T) (θ : ℝ) : ℝ :=
  (Real.sqrt (θ ^ 2 + 4 * n / T) - θ) / 2

/-- The larger characteristic rate in the calculation of `cor:BDPLyapunov`. -/
def brownianUpperRate (n T : ℝ) (_hn : 0 < n) (_hT : 0 < T) (θ : ℝ) : ℝ :=
  (Real.sqrt (θ ^ 2 + 4 * n / T) + θ) / 2

/-- The mixed-boundary cumulant at the characteristic rates in `cor:BDPLyapunov`.
The formula is meaningful for every real tilt. -/
def brownianShapeCumulant (n T : ℝ) (hn : 0 < n) (hT : 0 < T) (θ : ℝ) : ℝ :=
  T / 2 * (brownianUpperRate n T hn hT θ ^ 2 - brownianLowerRate n T hn hT θ ^ 2) +
    n * Real.log (brownianUpperRate n T hn hT θ / brownianLowerRate n T hn hT θ)

variable {n T : ℝ} (hn : 0 < n) (hT : 0 < T)

private theorem radicand_pos (hn : 0 < n) (hT : 0 < T) (θ : ℝ) :
    0 < θ ^ 2 + 4 * n / T :=
  add_pos_of_nonneg_of_pos (sq_nonneg θ) (by positivity)

/-- Both characteristic rates are positive in the calculation of `cor:BDPLyapunov`. -/
theorem brownian_rates_pos (θ : ℝ) :
    0 < brownianLowerRate n T hn hT θ ∧ 0 < brownianUpperRate n T hn hT θ := by
  -- The discriminant strictly exceeds the square of the tilt.
  have hs := Real.sq_sqrt (radicand_pos hn hT θ).le
  have hp := Real.sqrt_nonneg (θ ^ 2 + 4 * n / T)
  have hq : 0 < 4 * n / T := by positivity
  constructor <;> dsimp [brownianLowerRate, brownianUpperRate] <;> nlinarith

/-- The characteristic rates in `cor:BDPLyapunov` differ by the tilt. -/
theorem brownian_upperRate_sub_lowerRate (θ : ℝ) :
    brownianUpperRate n T hn hT θ - brownianLowerRate n T hn hT θ = θ := by
  dsimp [brownianUpperRate, brownianLowerRate]
  ring

/-- The characteristic-rate product is `n/T` in `cor:BDPLyapunov`. -/
theorem brownian_lowerRate_mul_upperRate (θ : ℝ) :
    brownianLowerRate n T hn hT θ * brownianUpperRate n T hn hT θ = n / T := by
  have hs := Real.sq_sqrt (radicand_pos hn hT θ).le
  dsimp [brownianLowerRate, brownianUpperRate]
  calc
    _ = ((Real.sqrt (θ ^ 2 + 4 * n / T)) ^ 2 - θ ^ 2) / 4 := by ring
    _ = n / T := by rw [hs]; ring

/-- At zero tilt the characteristic cumulant of `cor:BDPLyapunov` vanishes. -/
theorem brownianShapeCumulant_zero : brownianShapeCumulant n T hn hT 0 = 0 := by
  have hp := (brownian_rates_pos hn hT 0).1.ne'
  have he : brownianUpperRate n T hn hT 0 = brownianLowerRate n T hn hT 0 := by
    dsimp [brownianUpperRate, brownianLowerRate]
    ring
  simp only [brownianShapeCumulant, he, sub_self, mul_zero, div_self hp,
    Real.log_one, add_zero]

private theorem hasDerivAt_rates (θ : ℝ) :
    HasDerivAt (brownianLowerRate n T hn hT)
      ((θ / Real.sqrt (θ ^ 2 + 4 * n / T) - 1) / 2) θ ∧
    HasDerivAt (brownianUpperRate n T hn hT)
      ((θ / Real.sqrt (θ ^ 2 + 4 * n / T) + 1) / 2) θ := by
  have hs := (((hasDerivAt_id θ).pow 2).add_const (4 * n / T)).sqrt
    (radicand_pos hn hT θ).ne'
  change HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + 4 * n / T))
    (2 * θ ^ (2 - 1) * 1 / (2 * Real.sqrt (θ ^ 2 + 4 * n / T))) θ at hs
  constructor
  · convert (hs.sub (hasDerivAt_id θ)).div_const 2 using 1
    · rfl
    · ring
  · convert (hs.add (hasDerivAt_id θ)).div_const 2 using 1
    · rfl
    · ring

/-- The characteristic cumulant has derivative `T(a+b)` in the calculation
of `cor:BDPLyapunov`. -/
theorem hasDerivAt_brownianShapeCumulant_rates (θ : ℝ) :
    HasDerivAt (brownianShapeCumulant n T hn hT)
      (T * (brownianLowerRate n T hn hT θ + brownianUpperRate n T hn hT θ)) θ := by
  -- Differentiate the two rates and the logarithmic ratio.
  obtain ⟨ha, hb⟩ := brownian_rates_pos hn hT θ
  obtain ⟨hda, hdb⟩ := hasDerivAt_rates hn hT θ
  have he : brownianShapeCumulant n T hn hT = fun u =>
      T / 2 * (brownianUpperRate n T hn hT u ^ 2 - brownianLowerRate n T hn hT u ^ 2) +
        n * (Real.log (brownianUpperRate n T hn hT u) -
          Real.log (brownianLowerRate n T hn hT u)) := by
    funext u
    dsimp [brownianShapeCumulant]
    rw [Real.log_div (brownian_rates_pos hn hT u).2.ne'
      (brownian_rates_pos hn hT u).1.ne']
  rw [he]
  convert (((hdb.pow 2).sub (hda.pow 2)).const_mul (T / 2)).add
    (((hdb.log hb.ne').sub (hda.log ha.ne')).const_mul n) using 1
  -- The product condition cancels the derivatives of the individual rates.
  have hab : n = T * brownianLowerRate n T hn hT θ * brownianUpperRate n T hn hT θ := by
    rw [mul_assoc, brownian_lowerRate_mul_upperRate hn hT, mul_div_cancel₀ _ hT.ne']
  generalize brownianLowerRate n T hn hT θ = a at *
  generalize brownianUpperRate n T hn hT θ = b at *
  generalize θ / Real.sqrt (θ ^ 2 + 4 * n / T) = r
  rw [hab]
  field_simp
  ring

/-- The derivative of the characteristic cumulant is the square-root shape
derivative in `cor:BDPLyapunov`. -/
theorem hasDerivAt_brownianShapeCumulant (θ : ℝ) :
    HasDerivAt (brownianShapeCumulant n T hn hT)
      (Real.sqrt (4 * n * T + T ^ 2 * θ ^ 2)) θ := by
  convert hasDerivAt_brownianShapeCumulant_rates hn hT θ using 1
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by
    exact mul_nonneg hT.le (add_nonneg (brownian_rates_pos hn hT θ).1.le
      (brownian_rates_pos hn hT θ).2.le))).2
  have hs := Real.sq_sqrt (radicand_pos hn hT θ).le
  dsimp [brownianLowerRate, brownianUpperRate]
  have hsum : (Real.sqrt (θ ^ 2 + 4 * n / T) - θ) / 2 +
      (Real.sqrt (θ ^ 2 + 4 * n / T) + θ) / 2 =
      Real.sqrt (θ ^ 2 + 4 * n / T) := by ring
  rw [hsum, mul_pow, hs]
  field_simp
  ring

/-- The integral form of the characteristic cumulant in `cor:BDPLyapunov`,
together with interval integrability. -/
theorem brownianShapeCumulant_eq_integral {θ : ℝ} (hθ : 0 ≤ θ) :
    IntervalIntegrable (fun u : ℝ => Real.sqrt (4 * n * T + T ^ 2 * u ^ 2)) volume 0 θ ∧
      brownianShapeCumulant n T hn hT θ =
        ∫ u in 0..θ, Real.sqrt (4 * n * T + T ^ 2 * u ^ 2) := by
  have hi : IntervalIntegrable
      (fun u : ℝ => Real.sqrt (4 * n * T + T ^ 2 * u ^ 2)) volume 0 θ := by
    apply ContinuousOn.intervalIntegrable_of_Icc hθ
    fun_prop
  refine ⟨hi, ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_brownianShapeCumulant hn hT u) hi
  rw [brownianShapeCumulant_zero hn hT, sub_zero] at he
  exact he.symm

/-- The proposed optimizer is nonnegative and solves the characteristic
derivative equation in Brownian proof route, step 2, including `x = 0`. -/
theorem brownian_optimizer_characteristic (hn : 0 < n) (hT : 0 < T)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T ∧
      Real.sqrt (4 * n * T + T ^ 2 *
        (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T) ^ 2) =
        2 * Real.sqrt (n * T) + x := by
  have hs := Real.sq_sqrt (mul_pos hn hT).le
  have hr : 0 ≤ x * (x + 4 * Real.sqrt (n * T)) := by positivity
  have hsq : T ^ 2 * (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T) ^ 2 =
      x * (x + 4 * Real.sqrt (n * T)) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hT.ne'), Real.sq_sqrt hr]
  refine ⟨by positivity, ?_⟩
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  rw [hsq]
  nlinarith only [hs]

/-- The upper-tail optimizing tilt is strictly positive at positive displacement
in Brownian proof route, step 2. -/
theorem brownian_optimizer_pos (hn : 0 < n) (hT : 0 < T) {x : ℝ} (hx : 0 < x) :
    0 < Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T := by
  have hs : 0 < Real.sqrt (n * T) := Real.sqrt_pos.2 (mul_pos hn hT)
  exact div_pos (Real.sqrt_pos.2 (mul_pos hx (by positivity))) hT

/-- The characteristic tilt maximizes the nonnegative-tilt objective in
Brownian proof route, step 2 (`cor:BDPLyapunov`). -/
theorem brownian_optimizer_maximizes {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) :
    θ * (2 * Real.sqrt (n * T) + x) - brownianShapeCumulant n T hn hT θ ≤
      Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T * (2 * Real.sqrt (n * T) + x) -
        brownianShapeCumulant n T hn hT
          (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T) := by
  let θstar := Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T
  have hs := brownian_optimizer_characteristic hn hT hx
  change 0 ≤ θstar ∧ Real.sqrt (4 * n * T + T ^ 2 * θstar ^ 2) =
    2 * Real.sqrt (n * T) + x at hs
  have hd (u : ℝ) : HasDerivAt
      (fun v => v * (2 * Real.sqrt (n * T) + x) - brownianShapeCumulant n T hn hT v)
      (2 * Real.sqrt (n * T) + x - Real.sqrt (4 * n * T + T ^ 2 * u ^ 2)) u := by
    convert ((hasDerivAt_id' u).mul_const (2 * Real.sqrt (n * T) + x)).sub
      (hasDerivAt_brownianShapeCumulant hn hT u) using 1
    ring
  have hc := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
  -- The objective increases up to the characteristic tilt.
  rcases le_total θ θstar with hle | hle
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) θstar)
      hc.continuousOn (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => by
        rw [(hd u).deriv]
        apply sub_nonneg.mpr
        rw [← hs.2]
        have hu' : u ∈ Icc 0 θstar := interior_subset hu
        exact Real.sqrt_le_sqrt (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'.1 hu'.2 2) (sq_nonneg T))))
    exact hm ⟨hθ, hle⟩ ⟨hs.1, le_rfl⟩ hle
  -- Above that tilt the objective decreases.
  · have hm := antitoneOn_of_deriv_nonpos (convex_Ici θstar)
      hc.continuousOn (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => by
        rw [(hd u).deriv]
        apply sub_nonpos.mpr
        rw [← hs.2]
        have hu' : θstar ≤ u := interior_subset hu
        exact Real.sqrt_le_sqrt (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hu' 2) (sq_nonneg T))))
    exact hm le_rfl hle hle

/-- The optimized exponent has derivative equal to the inverse characteristic
tilt on `x > 0` (the rate-function remark used in `thm:BDPRTRF`). -/
theorem hasDerivAt_brownian_optimized_exponent {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ =>
      Real.sqrt (u * (u + 4 * Real.sqrt (n * T))) / T * (2 * Real.sqrt (n * T) + u) -
        brownianShapeCumulant n T hn hT
          (Real.sqrt (u * (u + 4 * Real.sqrt (n * T))) / T))
      (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T) x := by
  -- The optimizer is differentiable away from zero.
  have hr : 0 < x * (x + 4 * Real.sqrt (n * T)) := by positivity
  have hd := (((hasDerivAt_id' x).mul
    ((hasDerivAt_id' x).add_const (4 * Real.sqrt (n * T)))).sqrt hr.ne').div_const T
  change HasDerivAt (fun u : ℝ => Real.sqrt (u * (u + 4 * Real.sqrt (n * T))) / T)
    ((1 * (x + 4 * Real.sqrt (n * T)) + x * 1) /
      (2 * Real.sqrt (x * (x + 4 * Real.sqrt (n * T)))) / T) x at hd
  -- The characteristic equation cancels the derivative of the optimizer.
  have hc := (hasDerivAt_brownianShapeCumulant hn hT
    (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T)).comp x hd
  rw [(brownian_optimizer_characteristic hn hT hx.le).2] at hc
  convert (hd.mul ((hasDerivAt_id' x).const_add (2 * Real.sqrt (n * T)))).sub hc using 1
  · rfl
  · ring

/-- The shape integrand is interval integrable on the upper-tail domain in the
rate-function remark used in `thm:BDPRTRF`. -/
theorem brownian_shape_intervalIntegrable (n T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + 4 * Real.sqrt (n * T))))
      volume 0 x := by
  apply ContinuousOn.intervalIntegrable_of_Icc hx
  fun_prop

/-- The exact optimizer identity of the rate-function remark used in
`thm:BDPRTRF`, with integrability for the consuming upper-tail estimate. -/
theorem brownian_optimizer_identity {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + 4 * Real.sqrt (n * T))))
      volume 0 x ∧
    Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T * (2 * Real.sqrt (n * T) + x) -
      brownianShapeCumulant n T hn hT
        (Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T) =
      (1 / T) * ∫ v in 0..x, Real.sqrt (v * (v + 4 * Real.sqrt (n * T))) := by
  have hi := brownian_shape_intervalIntegrable n T hx
  refine ⟨hi, ?_⟩
  -- Continuity supplies the zero endpoint, where the optimizer derivative
  -- itself need not exist.
  have hc : Continuous (brownianShapeCumulant n T hn hT) :=
    continuous_iff_continuousAt.mpr
      (fun θ => (hasDerivAt_brownianShapeCumulant hn hT θ).continuousAt)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (f := fun u : ℝ =>
      Real.sqrt (u * (u + 4 * Real.sqrt (n * T))) / T * (2 * Real.sqrt (n * T) + u) -
        brownianShapeCumulant n T hn hT
          (Real.sqrt (u * (u + 4 * Real.sqrt (n * T))) / T))
    (f' := fun v : ℝ => Real.sqrt (v * (v + 4 * Real.sqrt (n * T))) / T)
    (by fun_prop)
    (fun u hu => hasDerivAt_brownian_optimized_exponent hn hT hu.1)
    (hi.div_const T)
  -- Fundamental theorem of calculus and Ψ(0) = 0.
  simp only [zero_mul, Real.sqrt_zero, zero_div, zero_add,
    brownianShapeCumulant_zero hn hT, sub_zero] at he
  rw [intervalIntegral.integral_div] at he
  calc
    _ = (∫ v in 0..x, Real.sqrt (v * (v + 4 * Real.sqrt (n * T)))) / T := he.symm
    _ = _ := by ring

end

end PathLaws.LastPassage
