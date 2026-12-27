/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

/-!
# The Cauchy transform of bounded functions on the disk: product identity and variation of constants

This file and the following ones (`SlodB`, `SlodC`) prove Słodkowski's theorem on holomorphic
motions. They depend on Mathlib and Tau Ceti only.

`T b z = π⁻¹ ∫ b ζ / (z - ζ) dζ` is the Cauchy transform (`TauCeti.cauchyTransform`), which
inverts `∂Bar`. For bounded Borel functions `a`, `b` that vanish
outside the closed unit disk (`Den`) we prove, without any derivative,
* `prod_id`: `T a * T b = T (a * T b + b * T a)`;
* `exp_id`: `exp (T ψ) = 1 + T (ψ * exp (T ψ))`;
* `voc`: the solution of `φ = η + T (ψ * φ)` is `φ = η + exp (T ψ) * T (ψ * η * exp (-T ψ))`.
These are the facts behind the usual argument "`∂Bar (e^{-T ψ} φ) = 0`", for coefficients `ψ` that
are only bounded and measurable. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.Slod

/-- the Cauchy transform, `T b z = π⁻¹ ∫ b ζ / (z - ζ) dζ` -/
noncomputable def T (b : ℂ → ℂ) (z : ℂ) : ℂ := (π : ℂ)⁻¹ * ∫ ζ, (z - ζ)⁻¹ * b ζ

lemma T_eq (b : ℂ → ℂ) : T b = TauCeti.cauchyTransform b := by
  funext z; rw [TauCeti.cauchyTransform_apply]; simp [T]

/-- a Borel function, bounded by `C`, that vanishes outside the closed unit disk -/
structure Den (C : ℝ) (b : ℂ → ℂ) : Prop where
  meas : Measurable b
  bd : ∀ z, ‖b z‖ ≤ C
  supp : ∀ z, 1 < ‖z‖ → b z = 0

variable {C D L : ℝ} {a b ψ : ℂ → ℂ}

lemma Den.nonneg (h : Den C b) : 0 ≤ C := (norm_nonneg _).trans (h.bd 0)

lemma Den.mul (h : Den C b) {f : ℂ → ℂ} (hf : Measurable f) (hD : ∀ z, ‖f z‖ ≤ D) :
    Den (C * D) fun z => b z * f z :=
  ⟨h.meas.mul hf, fun z => by
    rw [norm_mul]
    exact mul_le_mul (h.bd z) (hD z) (norm_nonneg _) h.nonneg, fun z hz => by
    rw [h.supp z hz, zero_mul]⟩

lemma Den.add (h : Den C b) (h' : Den D a) : Den (C + D) fun z => b z + a z :=
  ⟨h.meas.add h'.meas, fun z => (norm_add_le _ _).trans (add_le_add (h.bd z) (h'.bd z)),
    fun z hz => by rw [h.supp z hz, h'.supp z hz, add_zero]⟩

lemma Den.neg (h : Den C b) : Den C fun z => -b z :=
  ⟨h.meas.neg, fun z => by rw [norm_neg]; exact h.bd z, fun z hz => by rw [h.supp z hz, neg_zero]⟩

/-! ## 1. The kernel -/

lemma kern_intOn (z : ℂ) : IntegrableOn (fun ζ => (z - ζ)⁻¹) (closedBall 0 1) :=
  (Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact (isCompact_closedBall 0 1)

lemma kern_le (z : ℂ) : ∫ ζ in closedBall (0 : ℂ) 1, ‖(z - ζ)⁻¹‖ ≤ 3 * π :=
  by
  have h := TauCeti.setLIntegral_enorm_sub_inv_le (closedBall (0 : ℂ) 1) z
  have h1 :
    ∫⁻ w in closedBall (0 : ℂ) 1, ‖(w - z)⁻¹‖ₑ =
      ∫⁻ w in closedBall (0 : ℂ) 1, ‖(z - w)⁻¹‖ₑ :=
    lintegral_congr fun w => by rw [← neg_sub, inv_neg, eNorm_neg]
  rw [h1, Complex.volume_closedBall, ←
    ofReal_integral_norm_eq_lintegral_eNorm (kern_intOn z)] at h
  have h2 :
    ENNReal.ofReal (2 * π) + ENNReal.ofReal 1 ^ 2 * (NNReal.pi : ENNReal) =
      ENNReal.ofReal (3 * π) :=
    by
    rw [ENNReal.ofReal_one, one_pow, one_mul,
      show (NNReal.pi : ENNReal) = ENNReal.ofReal π by
        rw [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]; rfl,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [h2] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

lemma Den.eq_ind (h : Den C b) (z : ℂ) :
    (fun ζ => (z - ζ)⁻¹ * b ζ) =
      (closedBall (0 : ℂ) 1).indicator fun ζ => (z - ζ)⁻¹ * b ζ :=
  by
  funext ζ
  by_cases hζ : ζ ∈ closedBall (0 : ℂ) 1
  · rw [indicator_of_mem hζ]
  · rw [indicator_of_notMem hζ, h.supp ζ (by simpa using hζ), mul_zero]

lemma Den.int (h : Den C b) (z : ℂ) : Integrable fun ζ => (z - ζ)⁻¹ * b ζ := by
  rw [h.eq_ind z, integrable_indicator_iff isClosed_closedBall.measurableSet]
  exact (kern_intOn z).mul_bdd (c := C) h.meas.aestronglyMeasurable (ae_of_all _ h.bd)

/-- the integral with absolute values -/
lemma Den.int_norm_le (h : Den C b) (z : ℂ) : ∫ ζ, ‖(z - ζ)⁻¹ * b ζ‖ ≤ 3 * π * C := by
  have h1 : ∫ ζ, ‖(z - ζ)⁻¹ * b ζ‖ = ∫ ζ in closedBall (0 : ℂ) 1, ‖(z - ζ)⁻¹ * b ζ‖ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ζ hζ
    rw [h.supp ζ (by simpa using hζ), mul_zero, norm_zero]
  rw [h1]
  calc _ ≤ ∫ ζ in closedBall (0 : ℂ) 1, ‖(z - ζ)⁻¹‖ * C := by
        refine setIntegral_mono (h.int z).norm.integrableOn ((kern_intOn z).norm.mul_const C)
            fun ζ => ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h.bd ζ) (norm_nonneg _)
    _ = (∫ ζ in closedBall (0 : ℂ) 1, ‖(z - ζ)⁻¹‖) * C := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (kern_le z) h.nonneg

lemma norm_pi_inv : ‖(π : ℂ)⁻¹‖ = π⁻¹ := by
  rw [norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-- `T` is bounded in the supremum norm -/
lemma Den.T_le (h : Den C b) (z : ℂ) : ‖T b z‖ ≤ 3 * C :=
  by
  rw [T, norm_mul, norm_pi_inv]
  calc
    _ ≤ π⁻¹ * (3 * π * C) :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (h.int_norm_le z))
        (by positivity)
    _ = 3 * C := by field_simp

lemma Den.T_cont (h : Den C b) : Continuous (T b) :=
  by
  rw [continuous_iff_continuousAt]
  intro w
  have h1 :=
    (TauCeti.tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall (tendsto_id (x := 𝓝 w)) 0
          1).const_mul
      (π⁻¹ * C)
  rw [mul_zero] at h1
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h1
  have hi : IntegrableOn (fun ζ => ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖) (closedBall 0 1) :=
    by
    have h0 : IntegrableOn (fun ζ => ‖(w - ζ)⁻¹ - (z - ζ)⁻¹‖) (closedBall 0 1) :=
      (Integrable.sub (kern_intOn w) (kern_intOn z)).norm
    refine h0.congr_fun (fun ζ _ => ?_) isClosed_closedBall.measurableSet
    change ‖(w - ζ)⁻¹ - (z - ζ)⁻¹‖ = ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖
    rw [← neg_sub ζ z, ← neg_sub ζ w, inv_neg, inv_neg]; congr 1; ring
  rw [T, T, ← mul_sub, ← integral_sub (h.int z) (h.int w), norm_mul, norm_pi_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 :
    ∫ ζ, ((z - ζ)⁻¹ * b ζ - (w - ζ)⁻¹ * b ζ) =
      ∫ ζ in closedBall (0 : ℂ) 1, ((z - ζ)⁻¹ * b ζ - (w - ζ)⁻¹ * b ζ) :=
    by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro ζ hζ
    rw [h.supp ζ (by simpa using hζ)]; ring
  rw [h2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun ζ => ?_)
  have h3 : (z - ζ)⁻¹ * b ζ - (w - ζ)⁻¹ * b ζ = -(((ζ - z)⁻¹ - (ζ - w)⁻¹) * b ζ) := by
    rw [← neg_sub ζ z, ← neg_sub ζ w, inv_neg, inv_neg]; ring
  rw [h3, norm_neg, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bd ζ) (norm_nonneg _)

lemma Den.T_meas (h : Den C b) : Measurable (T b) := h.T_cont.measurable

lemma Den.T_add (h : Den C b) (h' : Den D a) (z : ℂ) :
    T (fun ζ => b ζ + a ζ) z = T b z + T a z := by
  rw [T, T, T, ← mul_add, ← integral_add (h.int z) (h'.int z)]; simp only [mul_add]

lemma T_neg (b : ℂ → ℂ) (z : ℂ) : T (fun ζ => -b ζ) z = -T b z := by
  rw [T, T, ← mul_neg, ← integral_neg]; simp only [mul_neg]

lemma T_const_mul (b : ℂ → ℂ) (c z : ℂ) : T (fun ζ => c * b ζ) z = c * T b z := by
  have h : ∀ ζ, (z - ζ)⁻¹ * (c * b ζ) = c * ((z - ζ)⁻¹ * b ζ) := fun ζ => by ring
  rw [T, T]; simp only [h]; rw [integral_const_mul]; ring

/-! ## 2. The product identity -/

lemma prod_meas (ha : Measurable a) (hb : Measurable b) (z : ℂ) :
    Measurable (fun p : ℂ × ℂ => (z - p.1)⁻¹ * a p.1 * ((p.1 - p.2)⁻¹ * b p.2)) := by fun_prop

lemma norm_meas (hb : Measurable b) :
    AEStronglyMeasurable (fun ζ : ℂ => ∫ η, ‖(ζ - η)⁻¹ * b η‖) volume :=
  by
  have : Measurable fun p : ℂ × ℂ => ‖(p.1 - p.2)⁻¹ * b p.2‖ := by fun_prop
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable

lemma prod_int_aux (ha : Den C a) (hb : Den D b) (z : ℂ) :
    Integrable fun ζ => ‖(z - ζ)⁻¹ * a ζ‖ * ∫ η, ‖(ζ - η)⁻¹ * b η‖ := by
  refine (ha.int z).norm.mul_bdd (c := 3 * π * D) (norm_meas hb.meas) (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hb.int_norm_le ζ

lemma prod_int (ha : Den C a) (hb : Den D b) (z : ℂ) :
    Integrable (fun p : ℂ × ℂ => (z - p.1)⁻¹ * a p.1 * ((p.1 - p.2)⁻¹ * b p.2))
      (volume.prod volume) :=
  by
  have h1 : ∀ ζ, Integrable fun η => (z - ζ)⁻¹ * a ζ * ((ζ - η)⁻¹ * b η) := fun ζ =>
    (hb.int ζ).const_mul ((z - ζ)⁻¹ * a ζ)
  refine
    (integrable_prod_iff (prod_meas ha.meas hb.meas z).aestronglyMeasurable).2
      ⟨ae_of_all _ h1, ?_⟩
  refine (prod_int_aux ha hb z).congr (ae_of_all _ fun ζ => ?_)
  exact
    (integral_const_mul _ _).symm.trans
      (integral_congr_ae (ae_of_all _ fun η => (norm_mul _ _).symm))

/-- **The product identity** for the Cauchy transform. -/
theorem prod_id (ha : Den C a) (hb : Den D b) (z : ℂ) :
    T a z * T b z = T (fun ζ => a ζ * T b ζ + b ζ * T a ζ) z :=
  by
  have h1 := prod_int ha hb z
  have h2 :
    Integrable (fun p : ℂ × ℂ => (z - p.2)⁻¹ * b p.2 * ((p.2 - p.1)⁻¹ * a p.1))
      (volume.prod volume) :=
    (prod_int hb ha z).swap
  have hdiag : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.1 ≠ p.2 :=
    by
    rw [ae_iff]
    have : MeasurableSet {p : ℂ × ℂ | ¬p.1 ≠ p.2} := by
      simpa using measurableSet_eq_fun (measurable_fst (α := ℂ) (β := ℂ)) measurable_snd
    rw [Measure.measure_prod_null this]
    refine ae_of_all _ fun x => ?_
    have : Prod.mk x ⁻¹' {p : ℂ × ℂ | ¬p.1 ≠ p.2} = { x } := by ext y; simp [eq_comm]
    change volume (Prod.mk x ⁻¹' {p : ℂ × ℂ | ¬p.1 ≠ p.2}) = 0
    rw [this, measure_singleton]
  have hz1 : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.1 ≠ z :=
    Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 (measure_singleton z))
  have hz2 : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.2 ≠ z :=
    Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.2 (measure_singleton z))
  have h3 :
    (∫ ζ, (z - ζ)⁻¹ * a ζ) * ∫ η, (z - η)⁻¹ * b η =
      ∫ p : ℂ × ℂ,
        ((z - p.1)⁻¹ * a p.1 * ((p.1 - p.2)⁻¹ * b p.2) +
          (z - p.2)⁻¹ * b p.2 * ((p.2 - p.1)⁻¹ * a p.1)) ∂(volume.prod volume) :=
    by
    rw [← integral_prod_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdiag, hz1, hz2] with p h4 h5 h6
    have k1 : p.1 - p.2 ≠ 0 := sub_ne_zero.2 h4
    have k2 : z - p.1 ≠ 0 := sub_ne_zero.2 h5.symm
    have k3 : z - p.2 ≠ 0 := sub_ne_zero.2 h6.symm
    have k4 : p.2 - p.1 ≠ 0 := sub_ne_zero.2 h4.symm
    have k5 :
      (z - p.1)⁻¹ * (z - p.2)⁻¹ =
        (z - p.1)⁻¹ * (p.1 - p.2)⁻¹ + (z - p.2)⁻¹ * (p.2 - p.1)⁻¹ :=
      by rw [← neg_sub p.1 p.2, inv_neg]; field_simp; ring
    linear_combination (a p.1 * b p.2) * k5
  have h4 :
    ∫ p : ℂ × ℂ, (z - p.1)⁻¹ * a p.1 * ((p.1 - p.2)⁻¹ * b p.2) ∂(volume.prod volume) =
      π * ∫ ζ, (z - ζ)⁻¹ * (a ζ * T b ζ) :=
    by
    rw [integral_prod _ h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [T, integral_const_mul]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  have h5 :
    ∫ p : ℂ × ℂ, (z - p.2)⁻¹ * b p.2 * ((p.2 - p.1)⁻¹ * a p.1) ∂(volume.prod volume) =
      π * ∫ ζ, (z - ζ)⁻¹ * (b ζ * T a ζ) :=
    by
    rw [integral_prod_symm _ h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [T, integral_const_mul]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  rw [integral_add h1 h2, h4, h5] at h3
  rw [(ha.mul hb.T_meas hb.T_le).T_add (hb.mul ha.T_meas ha.T_le)]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  calc
    T a z * T b z =
        (π : ℂ)⁻¹ * (π : ℂ)⁻¹ * ((∫ ζ, (z - ζ)⁻¹ * a ζ) * ∫ η, (z - η)⁻¹ * b η) :=
      by rw [T, T]; ring
    _ = _ := by rw [h3, T, T]; field_simp

/-! ## 3. The exponential and variation of constants -/

lemma Den.pow (h : Den C ψ) (n : ℕ) : Den (C * (3 * C) ^ n) fun ζ => ψ ζ * T ψ ζ ^ n :=
  h.mul (h.T_meas.pow_const n) fun z => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.T_le z) n

/-- powers of `T ψ` are Cauchy transforms -/
lemma pow_id (h : Den C ψ) (n : ℕ) (z : ℂ) :
    T ψ z ^ (n + 1) = (n + 1) * T (fun ζ => ψ ζ * T ψ ζ ^ n) z := by
  induction n generalizing z with
  | zero => simp
  | succ n
    ih =>
    have h1 : ∀ ζ, T (fun ζ => ((n : ℂ) + 1) * (ψ ζ * T ψ ζ ^ n)) ζ = T ψ ζ ^ (n + 1) :=
      fun ζ => by rw [T_const_mul, ih]
    have h2 :
      Den (((n : ℝ) + 1) * (C * (3 * C) ^ n)) fun ζ => ((n : ℂ) + 1) * (ψ ζ * T ψ ζ ^ n) :=
      ⟨(h.pow n).meas.const_mul _, fun ζ =>
        by
        rw [norm_mul]
        refine mul_le_mul (le_of_eq ?_) ((h.pow n).bd ζ) (norm_nonneg _) (by positivity)
        rw [← Nat.cast_succ, norm_natCast, Nat.cast_succ], fun ζ hζ => by
        rw [(h.pow n).supp ζ hζ, mul_zero]⟩
    have h3 := prod_id h h2 z
    rw [h1, ← pow_succ'] at h3
    rw [h3, ← T_const_mul]
    congr 1; funext ζ
    rw [h1]; push_cast; ring

lemma norm_exp_le {w : ℂ} {B : ℝ} (h : ‖w‖ ≤ B) : ‖exp w‖ ≤ Real.exp B := by
  rw [norm_exp]; exact Real.exp_le_exp.2 ((re_le_norm w).trans h)

/-- **The exponential** of a Cauchy transform. -/
theorem exp_id (h : Den C ψ) (z : ℂ) : exp (T ψ z) = 1 + T (fun ζ => ψ ζ * exp (T ψ ζ)) z :=
  by
  have hC := h.nonneg
  have h1 :
    HasSum (fun n : ℕ => ∫ ζ, (z - ζ)⁻¹ * (ψ ζ * T ψ ζ ^ n) * ((n.factorial : ℂ)⁻¹))
      (∫ ζ, ∑' n : ℕ, (z - ζ)⁻¹ * (ψ ζ * T ψ ζ ^ n) * ((n.factorial : ℂ)⁻¹)) :=
    by
    refine
      hasSum_integral_of_summable_integral_norm (fun n => ((h.pow n).int z).mul_const _) ?_
    refine
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) ((Real.summable_pow_div_factorial (3 * C)).mul_left (3 * π * C))
    simp only [norm_mul _ ((_ : ℂ)⁻¹), integral_mul_const]
    calc
      _ ≤ 3 * π * (C * (3 * C) ^ n) * ‖((n.factorial : ℂ)⁻¹)‖ :=
        mul_le_mul_of_nonneg_right ((h.pow n).int_norm_le z) (norm_nonneg _)
      _ = _ := by rw [norm_inv, norm_natCast]; ring
  have h2 :
    ∀ ζ,
      ∑' n : ℕ, (z - ζ)⁻¹ * (ψ ζ * T ψ ζ ^ n) * ((n.factorial : ℂ)⁻¹) =
        (z - ζ)⁻¹ * (ψ ζ * exp (T ψ ζ)) :=
    fun ζ =>
    by
    have := (NormedSpace.expSeries_div_hasSum_exp (T ψ ζ)).mul_left ((z - ζ)⁻¹ * ψ ζ)
    rw [← Complex.exp_eq_exp_ℂ] at this
    rw [← mul_assoc, ← this.tsum_eq]
    congr 1; funext n; rw [div_eq_mul_inv]; ring
  simp only [h2] at h1
  have h3 := h1.mul_left (π : ℂ)⁻¹
  have h4 :
    ∀ n : ℕ,
      (π : ℂ)⁻¹ * ∫ ζ, (z - ζ)⁻¹ * (ψ ζ * T ψ ζ ^ n) * ((n.factorial : ℂ)⁻¹) =
        T ψ z ^ (n + 1) / ((n + 1).factorial : ℂ) :=
    fun n =>
    by
    rw [integral_mul_const, ← mul_assoc, pow_id h n z, Nat.factorial_succ, T]
    have h5 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h6 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast; field_simp
  simp only [h4] at h3
  have h5 :=
    (hasSum_nat_add_iff' (f := fun n : ℕ => T ψ z ^ n / (n.factorial : ℂ)) 1).2
      (by
        simpa only [← Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (T ψ z))
  have h6 := h3.unique h5
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at h6
  have h7 : T (fun ζ => ψ ζ * exp (T ψ ζ)) z = exp (T ψ z) - 1 := h6
  rw [h7]; ring

/-- **Variation of constants**: the solution of `φ = η + T (ψ φ)`. -/
theorem voc (h : Den L ψ) {φ η : ℂ → ℂ} {A B : ℝ} (hφ : Measurable φ) (hη : Measurable η)
    (hA : ∀ z, ‖φ z‖ ≤ A) (hB : ∀ z, ‖η z‖ ≤ B)
    (he : ∀ z, φ z = η z + T (fun ζ => ψ ζ * φ ζ) z) (z : ℂ) :
    φ z = η z + exp (T ψ z) * T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) z :=
  by
  have hEm : Measurable fun ζ => exp (-T ψ ζ) := measurable_exp.comp h.T_meas.neg
  have hEb : ∀ ζ, ‖exp (-T ψ ζ)‖ ≤ Real.exp (3 * L) := fun ζ =>
    norm_exp_le (by rw [norm_neg]; exact h.T_le ζ)
  have h1 := h.mul hφ hA
  have h2 := h.mul hEm hEb
  have h3 : ∀ ζ, T (fun ξ => ψ ξ * exp (-T ψ ξ)) ζ = 1 - exp (-T ψ ζ) := fun ζ =>
    by
    have := exp_id h.neg ζ
    simp only [T_neg, neg_mul] at this
    rw [this]; ring
  have h4 := prod_id h1 h2 z
  have h5 :
    T
          (fun ζ =>
            ψ ζ * φ ζ * T (fun ξ => ψ ξ * exp (-T ψ ξ)) ζ +
              ψ ζ * exp (-T ψ ζ) * T (fun ξ => ψ ξ * φ ξ) ζ)
          z +
        T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) z =
      T (fun ζ => ψ ζ * φ ζ) z :=
    by
    have h0 : Den (L * (B * Real.exp (3 * L))) fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ)) :=
      h.mul (f := fun ζ => η ζ * exp (-T ψ ζ)) (hη.mul hEm) fun ζ => by
        rw [norm_mul]
        exact mul_le_mul (hB ζ) (hEb ζ) (norm_nonneg _) ((norm_nonneg _).trans (hB ζ))
    rw [← ((h1.mul h2.T_meas h2.T_le).add (h2.mul h1.T_meas h1.T_le)).T_add h0]
    congr 1; funext ζ
    rw [h3, show T (fun ξ => ψ ξ * φ ξ) ζ = φ ζ - η ζ by rw [he ζ]; ring]; ring
  rw [← h4, h3] at h5
  have h6 : exp (T ψ z) * exp (-T ψ z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [he z]
  linear_combination (-exp (T ψ z)) * h5 + (-T (fun ζ => ψ ζ * φ ζ) z) * h6

/-- the case of a constant `η` -/
theorem voc_const (h : Den L ψ) {φ : ℂ → ℂ} {δ : ℂ} {A : ℝ} (hφ : Measurable φ)
    (hA : ∀ z, ‖φ z‖ ≤ A) (he : ∀ z, φ z = δ + T (fun ζ => ψ ζ * φ ζ) z) (z : ℂ) :
    φ z = δ * exp (T ψ z) :=
  by
  have h1 := voc h hφ measurable_const hA (fun _ => le_refl ‖δ‖) he z
  have h2 := exp_id h.neg z
  simp only [T_neg, neg_mul] at h2
  have h3 : T (fun ζ => ψ ζ * (δ * exp (-T ψ ζ))) z = δ * (1 - exp (-T ψ z)) := by
    rw [show (fun ζ => ψ ζ * (δ * exp (-T ψ ζ))) = fun ζ => δ * (ψ ζ * exp (-T ψ ζ)) by
        funext ζ; ring,
      T_const_mul, h2];
    ring
  have h6 : exp (T ψ z) * exp (-T ψ z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [h1, h3]; linear_combination (-δ) * h6

end MLC.Slod
