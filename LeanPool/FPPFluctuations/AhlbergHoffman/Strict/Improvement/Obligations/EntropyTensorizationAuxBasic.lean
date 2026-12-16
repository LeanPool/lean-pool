/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! # Bounded functions and the variational inequality for entropy -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.EntropyTensorization

/-- A measurable real function with a uniform bound. -/
def BM {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

namespace BM
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {f g : α → ℝ}

theorem const (c : ℝ) : BM (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem comp (hf : BM f) {k : β → α} (hk : Measurable k) : BM (f ∘ k) :=
  ⟨hf.1.comp hk, hf.2.imp fun _ h x => h (k x)⟩

theorem add (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C + D, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, |C| * |D|, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hC x).trans (le_abs_self _)) ((hD x).trans (le_abs_self _))
    (norm_nonneg _) (abs_nonneg _)

theorem integrable (hf : BM f) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩

theorem of_bounds (hf : Measurable f) {a b : ℝ} (h : ∀ x, a ≤ f x ∧ f x ≤ b) : BM f := by
  refine ⟨hf, max |a| |b|, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_abs_le a).trans (h x).1 |>.trans' (neg_le_neg (le_max_left _ _)),
    (h x).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩

theorem log (hf : BM f) {a : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) :
    BM (fun x => Real.log (f x)) := by
  obtain ⟨C, hC⟩ := hf.2
  apply of_bounds (Real.measurable_log.comp hf.1)
    (a := Real.log a) (b := Real.log (max a C))
  intro x
  have hx := ha.trans_le (hfa x)
  exact ⟨Real.log_le_log ha (hfa x), Real.log_le_log hx
    ((le_abs_self (f x)).trans ((hC x).trans (le_max_right _ _)))⟩

theorem integral_right {f : α × β → ℝ} (hf : BM f) (ν : Measure β)
    [IsProbabilityMeasure ν] : BM (fun x => ∫ y, f (x, y) ∂ν) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hf.1.stronglyMeasurable.integral_prod_right'.measurable, |C|, fun x => ?_⟩
  calc
    ‖∫ y, f (x, y) ∂ν‖ ≤ ∫ y, ‖f (x, y)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : β, |C| ∂ν := integral_mono
      ((hf.comp measurable_prodMk_left).integrable ν).norm (integrable_const _)
      (fun y => (hC (x, y)).trans (le_abs_self C))
    _ = |C| := by simp

end BM

/-- Entropy of a bounded function with respect to a probability measure. -/
noncomputable def ent {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem integral_bounds {f : α → ℝ} (hf : BM f) {a b : ℝ}
    (h : ∀ x, a ≤ f x ∧ f x ≤ b) : a ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ b := by
  constructor
  · simpa using integral_mono (integrable_const a) (hf.integrable μ) (fun x => (h x).1)
  · simpa using integral_mono (hf.integrable μ) (integrable_const b) (fun x => (h x).2)

/-- The supporting affine functional for entropy, evaluated at another positive function. -/
theorem ent_support {f g : α → ℝ} (hf : BM f) (hg : BM g) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hfa : ∀ x, a ≤ f x) (hgb : ∀ x, b ≤ g x) :
    (∫ x, f x * Real.log (g x) ∂μ) - (∫ x, f x ∂μ) * Real.log (∫ x, g x ∂μ) ≤
      ent μ f := by
  let m := ∫ x, f x ∂μ
  let n := ∫ x, g x ∂μ
  have hm : 0 < m := ha.trans_le (by
    simpa [m] using integral_mono (integrable_const a) (hf.integrable μ) hfa)
  have hn : 0 < n := hb.trans_le (by
    simpa [n] using integral_mono (integrable_const b) (hg.integrable μ) hgb)
  have hi := integral_mono
    (((hf.mul (hg.log hb hgb)).sub (hf.mul (BM.const (Real.log n)))).integrable μ)
    (((((hf.mul (hf.log ha hfa)).sub (hf.mul (BM.const (Real.log m)))).sub hf).add
      (hg.mul (BM.const (m / n)))).integrable μ)
    (fun x => show f x * Real.log (g x) - f x * Real.log n ≤
        f x * Real.log (f x) - f x * Real.log m - f x + g x * (m / n) from by
      have hx := ha.trans_le (hfa x)
      have hy := hb.trans_le (hgb x)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy hm) (mul_pos hx hn))
      rw [Real.log_div (ne_of_gt (mul_pos hy hm)) (ne_of_gt (mul_pos hx hn)),
        Real.log_mul hy.ne' hm.ne', Real.log_mul hx.ne' hn.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hx.le
      have heq : f x * (g x * m / (f x * n) - 1) = g x * (m / n) - f x := by
        field_simp
      rw [heq] at hmul
      linarith only [hmul])
  have hfLogf := (hf.mul (hf.log ha hfa)).integrable μ
  have hfLogg := (hf.mul (hg.log hb hgb)).integrable μ
  have hfLogm := (hf.mul (BM.const (Real.log m))).integrable μ
  have hfLogn := (hf.mul (BM.const (Real.log n))).integrable μ
  have hgRatio := (hg.mul (BM.const (m / n))).integrable μ
  have hsub : Integrable (fun x => f x * Real.log (f x) - f x * Real.log m) μ :=
    hfLogf.sub hfLogm
  have hsubf : Integrable (fun x => f x * Real.log (f x) - f x * Real.log m - f x) μ :=
    hsub.sub (hf.integrable μ)
  rw [integral_sub hfLogg hfLogn,
    integral_add hsubf hgRatio,
    integral_sub hsub (hf.integrable μ),
    integral_sub hfLogf hfLogm] at hi
  simp only [integral_mul_const, m, n] at hi
  have hcancel : (∫ x, g x ∂μ) * ((∫ x, f x ∂μ) / (∫ x, g x ∂μ)) = ∫ x, f x ∂μ :=
    mul_div_cancel₀ _ hn.ne'
  rw [hcancel] at hi
  dsimp [ent]
  linarith only [hi]

end AhlbergHoffman.Strict.Improvement.EntropyTensorization
