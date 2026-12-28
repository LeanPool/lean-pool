/-
Copyright (c) 2026 Carleson project contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carleson project contributors
-/
-- Adapted from the Carleson project via Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.Carleson.ToMathlib.Data.ENNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Extended norms and scalar multiplication -/

public section

-- Upstreaming status: can be upstreamed/being worked on
-- Many remaining declarations require PRing a new enorm class to mathlib first,
-- i.e. are not a good first target.

noncomputable section

open ENNReal NNReal Function Set

variable {α α' E E₁ E₂ : Type*}

@[simp] lemma enorm_toReal_le {x : ℝ≥0∞} : ‖x.toReal‖ₑ ≤ x := by simp [← ofReal_norm,
    ofReal_toReal_le]

@[simp] lemma enorm_NNReal {x : ℝ≥0} : ‖x‖ₑ = x := by rfl

-- TODO appropriate generality (ENormedDivisionSemiring?), for ℝ≥0 it is already there
-- @[simp] lemma enorm_inv'' {a : ℝ≥0} (ha : a ≠ 0): ‖a⁻¹‖ₑ = ‖a‖ₑ⁻¹ := by
--   simp_rw [enorm_NNReal, coe_inv ha]

/-- An enormed monoid is an additive monoid endowed with a continuous enorm.
Note: not sure if this is the "right" class to add to Mathlib. -/
class ENormedAddCommSubMonoid (E : Type*) [TopologicalSpace E] extends ENormedAddCommMonoid E,
    Sub E where
  sub_add_cancel_of_enorm_le : ∀ ⦃x y : E⦄, ‖y‖ₑ ≤ ‖x‖ₑ → x - y + y = x
  add_right_cancel_of_enorm_lt_top : ∀ ⦃x : E⦄, ‖x‖ₑ < ⊤ → ∀ {y z : E}, y + x = z + x → y = z
  esub_self : ∀ x : E, x - x = 0

/-- An enormed space is an additive monoid endowed with a continuous enorm.
Note: not sure if this is the "right" class to add to Mathlib. -/
class ENormedSpace (E : Type*) [TopologicalSpace E] extends ENormedAddCommMonoid E,
    Module ℝ≥0 E where
  enorm_smul_eq_smul : ∀ (c : ℝ≥0) (x : E), ‖c • x‖ₑ = c • ‖x‖ₑ

instance ENormedSpace.enormSMulClass [TopologicalSpace E] [ENormedSpace E] : ENormSMulClass ℝ≥0 E
    where
  eNorm_smul := ENormedSpace.enorm_smul_eq_smul

export ENormedAddCommSubMonoid
  (sub_add_cancel_of_enorm_le add_right_cancel_of_enorm_lt_top esub_self)
export ENormedSpace (enorm_smul_eq_smul)

-- mathlib has this (in the _root_ namespace), in a less general setting
attribute [simp] ENormedSpace.enorm_smul_eq_smul

instance : ENormedSpace ℝ≥0∞ where
  eNorm := id
  eNorm_zero := by simp
  eNorm_eq_zero := by simp
  -- enorm_neg := by simp
  eNorm_add_le := by simp
  add_comm := by simp [add_comm]
  continuous_eNorm := continuous_id
  enorm_smul_eq_smul := by simp
  add_smul := fun _ _ _ ↦ Module.add_smul ..
  zero_smul := by simp

instance : ENormedSpace ℝ≥0 where
  eNorm := ofNNReal
  eNorm_zero := by simp
  add_smul r s x := by
    simp only [smul_eq_mul]
    ring
  zero_smul := by simp
  eNorm_eq_zero := by simp
  eNorm_add_le := by simp
  add_comm := by simp [add_comm]
  continuous_eNorm := by fun_prop
  enorm_smul_eq_smul c x := by simp [ENNReal.smul_def]

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : ENormedSpace E where
  enorm_smul_eq_smul := by
    simp_rw [eNorm_eq_nnNorm, ENNReal.smul_def, NNReal.smul_def, nnNorm_smul]; simp

namespace MeasureTheory

lemma esub_zero [TopologicalSpace E] [ENormedAddCommSubMonoid E] {x : E} : x - 0 = x := by
  rw [← add_zero (x - 0)]
  apply sub_add_cancel_of_enorm_le
  simp_rw [eNorm_zero, zero_le]

section

-- TODO: find better place for this?
theorem _root_.ENNReal.toNNReal_smul {α : Type*} {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : α → ℝ≥0∞} :
    c.toNNReal • f = c • f := by
  ext x
  simp [ENNReal.smul_def, hc]

end

section ENormedSpace

variable {ε : Type*} [TopologicalSpace ε] [ENormedSpace ε]

-- TODO: this lemma and Mathlib's `enorm_smul` could be unified using a `ENormedDivisionSemiring`
-- typeclass (which includes ENNReal and normed fields like ℝ and ℂ),
-- i.e. assuming 𝕜 is a normed semifield.
-- Investigate if this is worthwhile when upstreaming this to mathlib.
-- Update: change this lemma to prove ENormSMulClass for ENormedSpace's.
lemma enorm_smul_eq_mul {c : ℝ≥0} (z : ε) : ‖c • z‖ₑ = ‖c‖ₑ * ‖z‖ₑ :=
  ENormedSpace.enorm_smul_eq_smul _ _

instance : ContinuousConstSMul ℝ≥0 ℝ≥0∞ where
  continuous_const_smul t := ENNReal.continuous_const_mul (by simp)

open MeasureTheory

-- TODO: put next to MeasureTheory.eLpNorm_const_smul_le (which perhaps can stay)
theorem eLpNorm_const_nnreal_smul_le {α : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞}
  {μ : Measure α} [ContinuousConstSMul ℝ≥0 ε] {c : ℝ≥0} {f : α → ε} :
    eLpNorm (c • f) p μ ≤ ‖c‖ₑ * eLpNorm f p μ :=
  eLpNorm_const_smul_nnreal.le

-- TODO: put next to eLpNorm_const_smul
theorem eLpNorm_const_smul' {α : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞}
  {μ : Measure α} [ContinuousConstSMul ℝ≥0 ε] {c : ℝ≥0} {f : α → ε} :
    eLpNorm (c • f) p μ = ‖c‖ₑ * eLpNorm f p μ :=
  eLpNorm_const_smul_nnreal
theorem eLpNorm_top_smul {α : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞}
  {μ : Measure α} {f : α → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) : eLpNorm (∞ • f) p μ =
      ⊤ * eLpNorm f p μ :=
  eLpNorm_const_mul_ennreal hf

-- TODO: put next to eLpNorm_const_smul
theorem eLpNorm_const_smul'' {α : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞}
  {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : α → ℝ≥0∞} :
    eLpNorm (c • f) p μ = c * eLpNorm f p μ := by
  rw [← ENNReal.toNNReal_smul hc, eLpNorm_const_smul']
  congr
  simp [hc]

-- TODO: put next to eLpNorm_const_smul
theorem eLpNorm_const_smul''' {α : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞}
  {μ : Measure α} {c : ℝ≥0∞} {f : α → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (c • f) p μ = c * eLpNorm f p μ := by
  by_cases hc : c = ⊤
  · simp only [hc]
    exact MeasureTheory.eLpNorm_top_smul hf
  exact eLpNorm_const_smul'' hc

-- TODO: put next to the unprimed version; perhaps both should stay
lemma eLpNormEssSup_const_nnreal_smul_le {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    {c : ℝ≥0} {f : α → ε} : eLpNormEssSup (c • f) μ ≤ ‖c‖ₑ * eLpNormEssSup f μ := by
  have (x : α) : ‖(c • f) x‖ₑ ≤ ↑c * ‖f x‖ₑ := by simp [ENNReal.smul_def]
  apply eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul'
  filter_upwards with x using this x

end ENormedSpace

end MeasureTheory
