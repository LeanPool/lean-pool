/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operator -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace C182TriadOp

/-- The space of square-integrable complex functions for the given measure. -/
abbrev H2 {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

/-- A continuous complex kernel with a uniform bound on its amplitude. -/
structure Kernel (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The complex amplitude at a source point and a target point. -/
  amp : X → Y → ℂ
  continuous : Continuous (Function.uncurry amp)
  /-- A uniform upper bound on the norm of the kernel amplitude. -/
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  norm_le : ∀ x y, ‖amp x y‖ ≤ cap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Exchange the source and target coordinates and conjugate the kernel amplitude. -/
def Kernel.flip (K : Kernel X Y) : Kernel Y X where
  amp y x := conj (K.amp x y)
  continuous := Complex.continuous_conj.comp (K.continuous.comp continuous_swap)
  cap := K.cap
  cap_nonneg := K.cap_nonneg
  norm_le y x := by simpa using K.norm_le x y

/-- Integrate the kernel times the input function at a fixed target point. -/
def Kernel.form (K : Kernel X Y) (f : H2 μ) (y : Y) : ℂ :=
  ∫ x, K.amp x y * f x ∂μ

omit [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_integral_of_L2 (f : H2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ * (μ.real univ) ^ ((1:ℝ)/2) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (Lp.aestronglyMeasurable f)
  have t : eLpNorm f 2 μ * μ univ ^ ((1:ℝ)/1 - 1/2) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  norm_num at h t
  have k := ENNReal.toReal_mono t h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f)] at k
  exact k

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
private theorem Kernel.row_cont (K : Kernel X Y) (y : Y) : Continuous (fun x => K.amp x y) :=
  K.continuous.comp (continuous_id.prodMk continuous_const)

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
private theorem Kernel.col_cont (K : Kernel X Y) (x : X) : Continuous (K.amp x) :=
  K.continuous.comp (continuous_const.prodMk continuous_id)

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.integrable_form (K : Kernel X Y) (f : H2 μ) (y : Y) :
    Integrable (fun x => K.amp x y * f x) μ := by
  have hf := (Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  exact (hf.norm.const_mul K.cap).mono'
    ((K.row_cont y).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      change ‖K.amp x y * f x‖ ≤ K.cap * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_le x y) (norm_nonneg _))

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] in
theorem Kernel.form_continuous (K : Kernel X Y) (f : H2 μ) : Continuous (K.form f) := by
  unfold Kernel.form
  have hf := (Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  apply continuous_of_dominated (bound := fun x => K.cap * ‖f x‖)
  · intro y
    exact (K.integrable_form f y).aestronglyMeasurable
  · intro y
    exact Eventually.of_forall fun x => by
      change ‖K.amp x y * f x‖ ≤ K.cap * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_le x y) (norm_nonneg _)
  · exact hf.norm.const_mul K.cap
  · exact Eventually.of_forall fun x => (K.col_cont x).mul continuous_const

omit [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.form_bound (K : Kernel X Y) (f : H2 μ) (y : Y) :
    ‖K.form f y‖ ≤ K.cap * ‖f‖ * (μ.real univ) ^ ((1:ℝ)/2) := by
  unfold Kernel.form
  calc
    _ ≤ ∫ x, ‖K.amp x y * f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K.cap * ‖f x‖ ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (((Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).norm.const_mul K.cap)
      exact Eventually.of_forall fun x => by
        change ‖K.amp x y * f x‖ ≤ K.cap * ‖f x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (K.norm_le x y) (norm_nonneg _)
    _ = K.cap * ∫ x, ‖f x‖ ∂μ := integral_const_mul ..
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_integral_of_L2 f) K.cap_nonneg

omit [SecondCountableTopology X] in
theorem Kernel.form_memLp (K : Kernel X Y) (f : H2 μ) : MemLp (K.form f) 2 ν :=
  MemLp.of_bound (K.form_continuous f).aestronglyMeasurable _ (Eventually.of_forall (K.form_bound
      f))

/-- The linear map taking inputs to the L² classes of their kernel integrals. -/
def Kernel.toLinear (K : Kernel X Y) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : H2 μ →ₗ[ℂ] H2 ν where
  toFun f := (K.form_memLp (ν := ν) f).toLp (K.form f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (K.form_memLp (ν := ν) (f+g)),
      MemLp.coeFn_toLp (K.form_memLp (ν := ν) f), MemLp.coeFn_toLp (K.form_memLp (ν := ν) g),
      Lp.coeFn_add ((K.form_memLp (ν := ν) f).toLp (K.form f))
        ((K.form_memLp (ν := ν) g).toLp (K.form g))] with y hab ha hb hadd
    change ((K.form_memLp (ν := ν) (f+g)).toLp (K.form (f+g))) y = _
    rw [hab,hadd,Pi.add_apply,ha,hb]
    calc
      K.form (f+g) y = ∫ x, K.amp x y * (f x + g x) ∂μ :=
        integral_congr_ae ((Lp.coeFn_add f g).mono fun x hx => congrArg (K.amp x y * ·) hx)
      _ = _ := by
        simp_rw [mul_add]; exact integral_add (K.integrable_form f y) (K.integrable_form g y)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (K.form_memLp (ν := ν) (c • f)),
      MemLp.coeFn_toLp (K.form_memLp (ν := ν) f),
      Lp.coeFn_smul c ((K.form_memLp (ν := ν) f).toLp (K.form f))] with y hab ha hs
    change ((K.form_memLp (ν := ν) (c • f)).toLp (K.form (c • f))) y =
      (c • ((K.form_memLp (ν := ν) f).toLp (K.form f))) y
    rw [hab,hs,Pi.smul_apply,ha]
    calc
      K.form (c • f) y = ∫ x, c * (K.amp x y * f x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := integral_const_mul ..

/-- The bounded kernel operator between the source and target L² spaces. -/
noncomputable def Kernel.operator (K : Kernel X Y) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    H2 μ →L[ℂ] H2 ν := (K.toLinear μ ν).mkContinuous
      (K.cap * (μ.real univ) ^ ((1:ℝ)/2) * (ν.real univ) ^ ((1:ℝ)/2)) (by
    intro f
    let C := K.cap * ‖f‖ * (μ.real univ) ^ ((1:ℝ)/2)
    change ‖(K.form_memLp (ν := ν) f).toLp (K.form f)‖ ≤ _
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have hb : lpNorm (K.form f) 2 ν ≤ lpNorm (fun _ : Y => C) 2 ν :=
      lpNorm_mono_real (memLp_const C) (fun y => K.form_bound f y)
    rw [lpNorm_const' (by norm_num) (by norm_num)] at hb
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg K.cap_nonneg (norm_nonneg _))
      (Real.rpow_nonneg (by exact ENNReal.toReal_nonneg) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hC] at hb
    norm_num at hb
    convert hb using 1; dsimp [C]; norm_num; ring)

omit [SecondCountableTopology X] in
theorem Kernel.operator_rep (K : Kernel X Y) (f : H2 μ) :
    ⇑(K.operator μ ν f) =ᵐ[ν] K.form f := MemLp.coeFn_toLp (K.form_memLp (ν := ν) f)

end C182TriadOp
