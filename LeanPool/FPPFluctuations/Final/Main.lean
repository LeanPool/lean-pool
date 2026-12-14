/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Bridge.Growth
public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Shift.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Final.Contra
import LeanPool.FPPFluctuations.Final.Tailup
import LeanPool.FPPFluctuations.Flat.Confinement
import LeanPool.FPPFluctuations.Flat.Mean
import LeanPool.FPPFluctuations.Flat.Moment
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Normalization

/-! # The final fluctuation bound from the section estimates

The split on condition (S) yields the bound on the ψ₁ scale in
`paper/growth.tex`, lines 790–806. The normalized exponential moment and the
restoration of the time constant give the growth conclusion from that scale bound
(lines 808–812).
-/

public section

open FPPFluctuations.Array FPPFluctuations.Bridge FPPFluctuations.Record
open FPPFluctuations.Exp FPPFluctuations.Shift FPPFluctuations.Slab
open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The one-third power bound on `q` by splitting on (S) (lines 790–806). -/
theorem qScale_le_rpow_third_of_parts (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (_A : SquareArray X.toNoiseModel)
    (hsfail : ¬ CondS X M → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → envelope X t ≤ C * t ^ rhoExp)
    (hinc : CondS X M → ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ a b : ℝ,
      ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P ≤ C * (1 + |a - b|))
    (hslab : ∃ B₁ c₁ p₁ s₀ : ℝ, 0 < B₁ ∧ 0 < c₁ ∧ 0 < p₁ ∧ ∀ s : ℝ, s₀ ≤ s → IsRecord X s →
      ∃ E : Set X.Ω, MeasurableSet[X.info (rectE1 s (B₁ * wScale X s))] E ∧
        ENNReal.ofReal p₁ ≤ X.P E ∧
        ∀ᵐ ω ∂X.P, ω ∈ E →
          X.setTime M (rectE1 s (B₁ * wScale X s)) ω 0 (s • e₁) ≤ s - c₁ * envelope X s) :
    ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C * s ^ ((1 : ℝ) / 3) := by
  by_cases hS : CondS X M
  · exact qScale_le_rpow_of_flatinc_of_flat_of_slab m M X hnorm hm hX (hinc hS)
      (Flat.le_integral_flatRV m M X hnorm hm hX)
      (Flat.integral_flatRV_sub_pow_four_le m M X hnorm hm hX)
      (Flat.measure_flatEscape_le m M X hnorm hm hX) hslab
  · obtain ⟨C, hC⟩ := hsfail hS
    refine ⟨max C 1, fun s hs => ?_⟩
    have hrho : rhoExp ≤ (1 : ℝ) / 3 := by norm_num [rhoExp]
    calc
      qScale X s ≤ envelope X s := qScale_le_envelope X hs
      _ ≤ C * s ^ rhoExp := hC s hs
      _ ≤ max C 1 * s ^ rhoExp :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_le_one.trans hs) _)
      _ ≤ max C 1 * s ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs hrho)
          (zero_le_one.trans (le_max_right _ _))

/-- The exponential moment in a normalized setting given the one-third power bound on `q`. -/
theorem lintegral_exp_rpow_le_of_normalized_of_third (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (_A : SquareArray X.toNoiseModel)
    (hq : ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C * s ^ ((1 : ℝ) / 3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|X.TRV s ω - s| / (C * s ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2))) ∂X.P ≤ 2 := by
  obtain ⟨C₁, hC₁⟩ := hq
  obtain ⟨C, hC, hmoment⟩ := lintegral_exp_rpow_le_of_qScale_le.{u} m M C₁
  exact ⟨C, hC, hmoment X hnorm hm hX hC₁⟩

open IsotropicVariance.Infra.TimeConstant in
/-- Restore the time constant in the growth estimate (lines 62–68 and 812). -/
theorem growthOfSquareArray_of_third :
    (∀ (m M : ℝ) (X : Setting.{0} 1), X.IsNormalized → 0 < m →
      (∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) → SquareArray X.toNoiseModel →
      ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C * s ^ ((1 : ℝ) / 3)) →
    GrowthOfSquareArray := by
  intro hthird X A
  obtain ⟨μ, hμ, hlim, _⟩ := exists_timeConstant X
  obtain ⟨a, b, ha, hab⟩ := X.bounds
  let X' := rescale X μ hμ
  have hnorm : X'.IsNormalized := isNormalized_rescale X hμ hlim
  have hbound : ∀ ω x, a / μ ≤ X'.ρ ω x ∧ X'.ρ ω x ≤ b / μ := by
    intro ω x
    change a / μ ≤ X.ρ ω x / μ ∧ X.ρ ω x / μ ≤ b / μ
    exact ⟨div_le_div_of_nonneg_right (hab ω x).1 hμ.le,
      div_le_div_of_nonneg_right (hab ω x).2 hμ.le⟩
  have A' : SquareArray X'.toNoiseModel := A
  have ha' : 0 < a / μ := div_pos ha hμ
  obtain ⟨C, hC, hmoment⟩ := lintegral_exp_rpow_le_of_normalized_of_third
    (a / μ) (b / μ) X' hnorm ha' hbound A'
    (hthird (a / μ) (b / μ) X' hnorm ha' hbound A')
  refine ⟨μ, hlim, μ * C, mul_pos hμ hC, fun s hs => ⟨?_, ?_⟩⟩
  · exact (aestronglyMeasurable_passTime X 0 (s • e₁)).aemeasurable
  · have hdev (ω : X.Ω) :
        |X'.TRV s ω - s| / (C * s ^ ((1 : ℝ) / 3)) =
          |X.TRV s ω - μ * s| / ((μ * C) * s ^ ((1 : ℝ) / 3)) := by
      have hscale : X'.TRV s ω = X.TRV s ω / μ := rescale_TRV X hμ s ω
      have hsub : X.TRV s ω / μ - s = (X.TRV s ω - μ * s) / μ := by
        field_simp
      rw [hscale, hsub, abs_div, abs_of_pos hμ, div_div, mul_assoc]
    simp_rw [← hdev]
    exact hmoment s hs

end FPPFluctuations.Final
