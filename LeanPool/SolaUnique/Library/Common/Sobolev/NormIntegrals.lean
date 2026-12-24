/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Norms and integrals in product and coordinate `Lᵖ` spaces
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open Set Metric ContinuousLinearMap
open scoped ENNReal
variable {n : ℕ}

/-- The Euclidean norm is at most the sum of the coordinate norms. -/
theorem euclidean_norm_le_sum (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  rw [EuclideanSpace.norm_eq]
  have hS : 0 ≤ ∑ i, ‖x i‖ := by positivity
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((∑ i, ‖x i‖) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact Finset.single_le_sum (f := fun j => ‖x i‖ * ‖x j‖) (fun j _ => by positivity)
          (Finset.mem_univ i)
    _ = ∑ i, ‖x i‖ := Real.sqrt_sq hS

/-- The `Lᵖ` norm of a Euclidean-vector field is at most the sum of those of its components. -/
theorem eLpNorm_euclidean_le_sum {μ : Measure (Fin n → ℝ)} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {F : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (hF : AEStronglyMeasurable F μ) :
    eLpNorm F p μ ≤ ∑ i, eLpNorm (fun x => F x i) p μ := by
  have hFi : ∀ i, AEStronglyMeasurable (fun x => F x i) μ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hF
  calc eLpNorm F p μ ≤ eLpNorm (∑ i, fun x => ‖F x i‖) p μ :=
        eLpNorm_mono_real hF fun x => by
          rw [Finset.sum_apply]; exact euclidean_norm_le_sum (F x)
    _ ≤ ∑ i, eLpNorm (fun x => ‖F x i‖) p μ := eLpNorm_sum_le hp1
    _ = ∑ i, eLpNorm (fun x => F x i) p μ :=
        Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hFi i)

end

section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
variable {n : ℕ}

/-- The `q`-product norm of a pair is at most the sum of the norms of its components. -/
theorem withLp_norm_le_add {q : ℝ≥0∞} [Fact (1 ≤ q)] {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (x : WithLp q (α × β)) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ :=
  calc ‖x‖ = ‖WithLp.toLp q (x.fst, (0 : β)) + WithLp.toLp q ((0 : α), x.snd)‖ := by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
        rfl
    _ ≤ ‖WithLp.toLp q (x.fst, (0 : β))‖ + ‖WithLp.toLp q ((0 : α), x.snd)‖ := norm_add_le _ _
    _ = ‖x.fst‖ + ‖x.snd‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

end

section

open MeasureTheory Filter Topology

/-- `(a^p + b^p)^{1/p} ≤ a + b`: the `p`-product norm is at most the sum of the norms. -/
theorem withLp_ofReal_norm_le_add {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β]
    {p : ℝ} [Fact (1 ≤ p)] (f : WithLp (ENNReal.ofReal p) (α × β)) :
    ‖f‖ ≤ ‖f.fst‖ + ‖f.snd‖ :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 Fact.out⟩
  withLp_norm_le_add f

end

section

open MeasureTheory
open scoped ENNReal
open Filter Topology Metric

/-- `∫ |f|^p = ‖f‖_p^p` for `0 < p < ∞`. -/
theorem lintegral_ofReal_norm_rpow_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

end

section

open MeasureTheory Filter Topology
variable {n : ℕ}

/-- `‖f‖^p` is integrable for `f ∈ Lᵖ`. -/
theorem integrable_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] (f : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  simpa only [ENNReal.toReal_ofReal hp.le] using
    (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top

/-- `∫ ‖f‖^p = ‖f‖^p` for `f ∈ Lᵖ`. -/
theorem integral_Lp_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] (f : Lp E (ENNReal.ofReal p) μ) :
    ∫ x, ‖f x‖ ^ p ∂μ = ‖f‖ ^ p := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  have h := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_mul hI,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

end

section

open MeasureTheory
open scoped NNReal
open Set Filter Topology Metric
open scoped ENNReal

/-- The `s`-th power integral of an `Lˢ` class is the `s`-th power of its norm. -/
theorem lintegral_enorm_rpow_eq {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Fin m → ℝ)} {s : ℝ} (hs : 0 < s) (v : Lp E (ENNReal.ofReal s) μ) :
    ∫⁻ x, ‖v x‖ₑ ^ s ∂μ = ENNReal.ofReal ‖v‖ ^ s := by
  have hp0 : ENNReal.ofReal s ≠ 0 := by simpa using hs
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable v)
  rw [ENNReal.toReal_ofReal hs.le] at h
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v), h, ← ENNReal.rpow_mul,
    one_div_mul_cancel hs.ne', ENNReal.rpow_one]

end

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- For `f ∈ Lʳ`, `‖f‖ʳ = ∫ ‖f‖ʳ`, as extended reals. -/
theorem ofReal_Lp_norm_rpow {E : Type*} [NormedAddCommGroup E] {μ : Measure (Fin n → ℝ)}
    {r : ℝ} (hr : 1 ≤ r) (f : Lp E (ENNReal.ofReal r) μ) :
    ENNReal.ofReal (‖f‖ ^ r) = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  have h1 : ENNReal.ofReal r ≠ 0 := by simpa using hr0
  rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h1 ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f),
    ENNReal.toReal_ofReal hr0.le, one_div, ENNReal.rpow_inv_rpow hr0.ne']

end

section

open MeasureTheory Filter Topology

/-- `‖g‖^p = ∫ |g|^p` for a class `g ∈ Lᵖ(μ; ℝⁿ)`. -/
theorem Lp_norm_rpow_eq_integral_len {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ} (hp : 0 < p)
    (g : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ) :
    ‖g‖ ^ p = ∫ x, len (WithLp.ofLp (g x)) ^ p ∂μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable g), ENNReal.toReal_ofReal hp.le,
    Real.rpow_inv_rpow (integral_nonneg fun x => by positivity) hp.ne']
  simp only [← norm_ofLp_eq_len]

end

/-- The product Lᵖ norm is at most the sum of the two norms. -/
theorem norm_withLp_prod_le {p : ENNReal} [Fact (1 ≤ p)] {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (a : α) (b : β) : ‖WithLp.toLp p (a, b)‖ ≤ ‖a‖ + ‖b‖ :=
  calc ‖WithLp.toLp p (a, b)‖
      = ‖WithLp.toLp p (a, (0 : β)) + WithLp.toLp p ((0 : α), b)‖ := by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    _ ≤ ‖WithLp.toLp p (a, (0 : β))‖ + ‖WithLp.toLp p ((0 : α), b)‖ := norm_add_le _ _
    _ = ‖a‖ + ‖b‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

end PLaplace

end
