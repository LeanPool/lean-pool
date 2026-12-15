/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40LambdaA
public import LeanPool.C149.C149.DRE43RateSupport

/-! # Physical rate integral at the fixed control slope

This module integrates the spectral-cut bound at the fixed slope λ = 3 / 4. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE40LambdaA
open C003B.BlockGap C149.DRE43ThresholdSupport C149.DRE43Completion
open C149.TwoEigenvalueGeometricWrapper

/-- Native DRE40 (40.20)-(40.21) at the fixed slope lambda=a=3/4,
for the SAME compatible physical generator/comparison pair. The actual
threshold frames may be partial complex frames, and the PSD comparison
blocks need not be block diagonal or commute with the helper or generators.
The early interval has length one and the late residual is exactly zero,
so the intercept is mu=108/2275. No profile equality or minimax exchange
is asserted. -/
theorem physical_rate_output_sub_a_input_le_mu
    (N : ℕ) (hN : 0 < N)
    (E₀ E₁ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)
    (gamma₀ gamma₁ : (Fin N ⊕ Fin N) → ℝ)
    (hgamma₀ : ∀ i, 0 ≤ gamma₀ i) (hgamma₁ : ∀ i, 0 ≤ gamma₁ i)
    (hcap₀ : ∀ i, gamma₀ i ≤ 2) (hcap₁ : ∀ i, gamma₁ i ≤ 1)
    (hcompat : rateMatrix E₀ gamma₀ * repeatedHelper N (4 / 5) (1 / 5) *
      rateMatrix E₁ gamma₁ = 0)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hCsum : C₀ + C₁ = repeatedHelper N (4 / 5) (1 / 5)) :
    physicalRateOutput C₀ C₁ (1/2) 2 E₀ E₁ gamma₀ gamma₁ -
      (3/4:ℝ)*rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) ≤
        108/2275 := by
  let g : ℝ → ℝ := fun t => comparisonMass C₀ C₁ (1/2)
    (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
  let k : ℝ → ℝ := fun t => mass C₀ (cutFrame E₀ (rateCut gamma₀ t))
  let l : ℝ → ℝ := fun t => mass C₁ (cutFrame E₁ (rateCut gamma₁ t))
  have hg : ∀ u v, IntervalIntegrable g volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁
      (fun S => comparisonMass C₀ C₁ (1/2) (cutFrame E₀ S.1) (cutFrame E₁ S.2)) u v
  have hk : ∀ u v, IntervalIntegrable k volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₀ (cutFrame E₀ S.1)) u v
  have hl : ∀ u v, IntervalIntegrable l volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₁ (cutFrame E₁ S.2)) u v
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      1*(g t-(3/4:ℝ)*(k t+l t))+(2-1)*((3/4:ℝ)-3/4)*k t ≤ 108/2275 := by
    have hcross := rate_cross_zero E₀ E₁ gamma₀ gamma₁
      (repeatedHelper N (4/5) (1/5)) hcompat t t ht.1.le ht.1.le
    have hb := repeatedHelper_comparisonMass_sub_a_mass_le_mu N hN C₀ C₁
      hC₀ hC₁ hCsum
      (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
      (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _) hcross
    simpa only [sub_self, mul_zero, zero_mul, add_zero, one_mul] using hb
  have hlate (t : ℝ) (ht : t ∈ Ioo (1:ℝ) 2) :
      l t=0 ∧ g t=(3/4:ℝ)*k t := by
    have hempty := rateCut_eq_empty gamma₁ 1 t hcap₁ ht.1.le
    have hi : IsEmpty ↥(rateCut gamma₁ t) := by rw [hempty]; infer_instance
    let := hi
    constructor
    · dsimp only [l]
      rw [cutFrame_mass,hempty]
      simp
    · have hh := comparisonMass_empty_right C₀ C₁ (1/2) (by norm_num) (by norm_num)
        (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
      norm_num only [show 1-(1/2:ℝ)^2=3/4 by norm_num] at hh
      exact hh
  have hnest : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (1:ℝ) 2, k t ≤ k s := by
    intro s hs t ht
    exact rate_mass_antitone gamma₀ E₀ C₀ hC₀ (le_of_lt (hs.2.trans ht.1))
  have hsupport := nested_threshold_integral 1 2 (3/4) (3/4) (108/2275)
    (by norm_num) (by norm_num) (by norm_num) g k l hg hk hl hpoint hlate hnest
  have hY : physicalRateOutput C₀ C₁ (1/2) 2 E₀ E₁ gamma₀ gamma₁ =
      ∫ t in 0..2, g t := by
    unfold physicalRateOutput
    apply intervalIntegral.integral_congr
    intro t _
    exact physical_mass_eq C₀ C₁ (1/2) (by norm_num) (by norm_num) _ _
      (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)
  have hX : (∫ t in 0..2, k t+l t) =
      rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) := by
    rw [intervalIntegral.integral_add (hk 0 2) (hl 0 2),rTr_add]
    rw [show (∫ t in 0..2,k t)=rTr (C₀*rateMatrix E₀ gamma₀) from
      rate_input_integral gamma₀ E₀ C₀ 2 hgamma₀ hcap₀]
    rw [show (∫ t in 0..2,l t)=rTr (C₁*rateMatrix E₁ gamma₁) from
      rate_input_integral gamma₁ E₁ C₁ 2 hgamma₁ (fun i => (hcap₁ i).trans (by norm_num))]
  rw [hY,←hX]
  exact hsupport

end C149.DRE40LambdaA
