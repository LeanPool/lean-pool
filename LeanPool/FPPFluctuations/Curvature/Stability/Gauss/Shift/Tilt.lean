/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! Derivatives of Gaussian tilts with a square-integrable integrand. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private noncomputable def gaussShiftPolyWeight (p : Polynomial ℤ) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|

private theorem gaussShiftPolyWeight_nonneg (p : Polynomial ℤ) : 0 ≤ gaussShiftPolyWeight p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_aeval_le_exp (p : Polynomial ℤ) (x : ℝ) :
    |Polynomial.aeval x p| ≤ gaussShiftPolyWeight p * Real.exp (p.natDegree * |x|) := by
  rw [Polynomial.aeval_eq_sum_range, gaussShiftPolyWeight, Finset.sum_mul]
  simp only [zsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hx : |x| ≤ Real.exp |x| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    |x| ^ i ≤ Real.exp |x| ^ i := pow_le_pow_left₀ (abs_nonneg _) hx _
    _ = Real.exp (i * |x|) := (Real.exp_natCast_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (abs_nonneg _)

private theorem gaussShift_memLp_exp_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {s : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 s) μ) (A : ℝ) :
    MemLp (fun ω => Real.exp (A * |Z ω|)) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω => Real.exp (A * |Z ω|)) μ := by
    have := hZ.aemeasurable
    fun_prop
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  have hi (t : ℝ) : Integrable (fun ω => Real.exp (t * Z ω)) μ :=
    hZ.integrable_comp (integrable_exp_mul_gaussianReal t)
  refine ((hi (2 * A)).add (hi (-(2 * A)))).mono' (hm.pow 2) (Eventually.of_forall fun ω => ?_)
  change ‖Real.exp (A * |Z ω|) ^ 2‖ ≤
    Real.exp (2 * A * Z ω) + Real.exp (-(2 * A) * Z ω)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.exp_natCast_mul]
  push_cast
  by_cases h : 0 ≤ Z ω
  · rw [abs_of_nonneg h, ← mul_assoc]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos (le_of_not_ge h),
      show (2 : ℝ) * (A * -Z ω) = -(2 * A) * Z ω by ring]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- An evaluated Hermite polynomial has a finite Gaussian second moment. -/
theorem memLp_hermite_gaussianReal (s : ℝ≥0) (j : ℕ) :
    MemLp (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite j)) 2 (gaussianReal 0 s) := by
  let p := Polynomial.hermite j
  have h := gaussShift_memLp_exp_abs (Z := id) (μ := gaussianReal 0 s) ⟨by fun_prop, Measure.map_id⟩
    (p.natDegree : ℝ)
  refine (h.const_mul (gaussShiftPolyWeight p)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun x => abs_aeval_le_exp p x

private noncomputable def gaussTiltKernel (r : ℝ) (j : ℕ) (b z : ℝ) : ℝ :=
  r ^ j * Polynomial.aeval (z / r - b * r) (Polynomial.hermite j) *
    Real.exp (b * z - b ^ 2 * r ^ 2 / 2)

private theorem hasDerivAt_gaussTiltKernel {r : ℝ} (hr : r ≠ 0) (j : ℕ) (b z : ℝ) :
    HasDerivAt (fun a => gaussTiltKernel r j a z) (gaussTiltKernel r (j + 1) b z) b := by
  let p := Polynomial.hermite j
  have hlin : HasDerivAt (fun a : ℝ => z / r - a * r) (-r) b := by
    simpa only [one_mul, zero_sub, id_eq] using (hasDerivAt_const b (z / r)).fun_sub
      ((hasDerivAt_id b).mul_const r)
  have hpoly := (p.hasDerivAt_aeval (z / r - b * r)).comp b hlin
  have hquad : HasDerivAt (fun a : ℝ => a * z - a ^ 2 * r ^ 2 / 2)
      (z - b * r ^ 2) b := by
    have h := ((hasDerivAt_id b).mul_const z).fun_sub
      (((hasDerivAt_pow 2 b).mul_const (r ^ 2)).div_const 2)
    convert h using 1
    · norm_num
    · ring
  have h := (hpoly.const_mul (r ^ j)).fun_mul hquad.exp
  convert h using 1
  · rfl
  change r ^ (j + 1) * Polynomial.aeval (z / r - b * r) (Polynomial.hermite (j + 1)) *
    Real.exp (b * z - b ^ 2 * r ^ 2 / 2) = _
  rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X, pow_succ]
  simp only [Function.comp_apply]
  have hlin' : r * (z / r - b * r) = z - b * r ^ 2 := by
    field_simp
  rw [show r ^ j * r *
      ((z / r - b * r) * Polynomial.aeval (z / r - b * r) p -
        Polynomial.aeval (z / r - b * r) p.derivative) =
      r ^ j * ((r * (z / r - b * r)) * Polynomial.aeval (z / r - b * r) p -
        r * Polynomial.aeval (z / r - b * r) p.derivative) by ring, hlin']
  ring

private theorem gaussTiltKernel_bound {r : ℝ} (hr : 0 < r) (j : ℕ) {B b : ℝ}
    (hb : |b| ≤ B) (z : ℝ) :
    ‖gaussTiltKernel r j b z‖ ≤
      (r ^ j * gaussShiftPolyWeight (Polynomial.hermite j) *
        Real.exp ((Polynomial.hermite j).natDegree * (B * r))) *
      Real.exp (((Polynomial.hermite j).natDegree / r + B) * |z|) := by
  let p := Polynomial.hermite j
  let n : ℝ := p.natDegree
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have harg : |z / r - b * r| ≤ |z| / r + B * r := by
    calc
      _ ≤ |z / r| + |b * r| := abs_sub _ _
      _ = |z| / r + |b| * r := by rw [abs_div, abs_mul, abs_of_pos hr]
      _ ≤ _ := by gcongr
  have hexp : b * z - b ^ 2 * r ^ 2 / 2 ≤ B * |z| := by
    calc
      _ ≤ b * z := sub_le_self _ (by positivity)
      _ ≤ |b * z| := le_abs_self _
      _ = |b| * |z| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  change ‖gaussTiltKernel r j b z‖ ≤ (r ^ j * gaussShiftPolyWeight p *
    Real.exp (n * (B * r))) * Real.exp ((n / r + B) * |z|)
  rw [gaussTiltKernel, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hr _),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ r ^ j * (gaussShiftPolyWeight p * Real.exp (n * (|z| / r + B * r))) *
        Real.exp (B * |z|) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left ((abs_aeval_le_exp p _).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg hn))
            (gaussShiftPolyWeight_nonneg p))) (pow_nonneg hr.le _)
      · exact Real.exp_le_exp.mpr hexp
      · exact Real.exp_nonneg _
      · exact mul_nonneg (pow_nonneg hr.le _)
          (mul_nonneg (gaussShiftPolyWeight_nonneg _) (Real.exp_nonneg _))
    _ = _ := by
      have he : n * (|z| / r + B * r) + B * |z| =
          n * (B * r) + (n / r + B) * |z| := by ring
      simp only [mul_assoc, ← Real.exp_add, he]

private theorem gaussTiltKernel_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hm : AEMeasurable Z μ) (r : ℝ) (j : ℕ) (b : ℝ) :
    AEStronglyMeasurable (fun ω => gaussTiltKernel r j b (Z ω)) μ := by
  unfold gaussTiltKernel
  fun_prop

private theorem hasDerivAt_integral_gaussTiltKernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {s : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 s) μ) {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {r : ℝ} (hr : 0 < r) (j : ℕ) (b : ℝ) :
    HasDerivAt (fun a => ∫ ω, f ω * gaussTiltKernel r j a (Z ω) ∂μ)
      (∫ ω, f ω * gaussTiltKernel r (j + 1) b (Z ω) ∂μ) b := by
  let B := |b| + 1
  let bound (k : ℕ) (z : ℝ) :=
    (r ^ k * gaussShiftPolyWeight (Polynomial.hermite k) *
      Real.exp ((Polynomial.hermite k).natDegree * (B * r))) *
    Real.exp (((Polynomial.hermite k).natDegree / r + B) * |z|)
  have hboundLp (k : ℕ) : MemLp (fun ω => bound k (Z ω)) 2 μ :=
    (gaussShift_memLp_exp_abs hZ _).const_mul _
  have hb : |b| ≤ B := le_add_of_nonneg_right zero_le_one
  have hmeas (k : ℕ) (a : ℝ) :
      AEStronglyMeasurable (fun ω => f ω * gaussTiltKernel r k a (Z ω)) μ :=
    hf.aestronglyMeasurable.mul (gaussTiltKernel_measurable hZ.aemeasurable r k a)
  have hkernel : MemLp (fun ω => gaussTiltKernel r j b (Z ω)) 2 μ :=
    (hboundLp j).mono' (gaussTiltKernel_measurable hZ.aemeasurable r j b)
      (Eventually.of_forall fun ω => gaussTiltKernel_bound hr j hb (Z ω))
  have hi : Integrable (fun ω => |f ω| * bound (j + 1) (Z ω)) μ :=
    hf.abs.integrable_mul (hboundLp (j + 1))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a ω => f ω * gaussTiltKernel r j a (Z ω))
    (F' := fun a ω => f ω * gaussTiltKernel r (j + 1) a (Z ω))
    (Metric.ball_mem_nhds b zero_lt_one)
    (Eventually.of_forall (hmeas j)) (hf.integrable_mul hkernel)
    (hmeas (j + 1) b) ?_ hi ?_).2
  · refine Eventually.of_forall fun ω a ha => ?_
    have hab : |a - b| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ha
    have haB : |a| ≤ B := calc
      |a| = |(a - b) + b| := by rw [sub_add_cancel]
      _ ≤ |a - b| + |b| := abs_add_le _ _
      _ ≤ B := by dsimp [B]; linarith
    rw [norm_mul, Real.norm_eq_abs (f ω)]
    exact mul_le_mul_of_nonneg_left (gaussTiltKernel_bound hr (j + 1) haB (Z ω)) (abs_nonneg _)
  · exact Eventually.of_forall fun ω a _ =>
      (hasDerivAt_gaussTiltKernel hr.ne' j a (Z ω)).const_mul (f ω)

private theorem iteratedDeriv_integral_gaussTiltKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ} {s : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 s) μ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    iteratedDeriv j (fun b => ∫ ω, f ω * Real.exp (b * Z ω - b ^ 2 * r ^ 2 / 2) ∂μ) =
      (fun b => ∫ ω, f ω * gaussTiltKernel r j b (Z ω) ∂μ) := by
  induction j with
  | zero => simp [gaussTiltKernel, Polynomial.hermite_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun b => (hasDerivAt_integral_gaussTiltKernel hZ hf hr j b).deriv

theorem contDiff_integral_mul_exp_gaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (s : ℝ≥0) (hs : s ≠ 0)
    (hZ : HasLaw Z (gaussianReal 0 s) μ) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun b => ∫ ω, f ω * Real.exp (b * Z ω - b ^ 2 * s / 2) ∂μ) := by
  have hr : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_of_ne_zero hs)
  have hsq := Real.sq_sqrt s.coe_nonneg
  suffices h : ContDiff ℝ (⊤ : ℕ∞) (fun b =>
      ∫ ω, f ω * Real.exp (b * Z ω - b ^ 2 * Real.sqrt (s : ℝ) ^ 2 / 2) ∂μ) by
    simpa only [hsq] using h
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [iteratedDeriv_integral_gaussTiltKernel hZ hf hr]
  intro b
  exact (hasDerivAt_integral_gaussTiltKernel hZ hf hr j b).differentiableAt

theorem iteratedDeriv_integral_mul_exp_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ℝ) (s : ℝ≥0) (hs : s ≠ 0)
    (hZ : HasLaw Z (gaussianReal 0 s) μ) (f : Ω → ℝ) (hf : MemLp f 2 μ) (j : ℕ) :
    iteratedDeriv j (fun b => ∫ ω, f ω * Real.exp (b * Z ω - b ^ 2 * s / 2) ∂μ) 0 =
      ∫ ω, f ω * ((s : ℝ) ^ ((j : ℝ) / 2) *
        Polynomial.aeval (Z ω / Real.sqrt s) (Polynomial.hermite j)) ∂μ := by
  have hr : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_of_ne_zero hs)
  have hsq := Real.sq_sqrt s.coe_nonneg
  have hpow : Real.sqrt (s : ℝ) ^ j = (s : ℝ) ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast s.coe_nonneg]
    congr 1
    ring
  have h := congrFun (iteratedDeriv_integral_gaussTiltKernel hZ hf hr j) 0
  simpa [hsq, gaussTiltKernel, hpow] using h

end FPPCurvature
