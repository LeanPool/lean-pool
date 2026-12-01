/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40EarlyB
public import LeanPool.C149.C149.DRE43RateSupport

/-! The physical spectral-layer bound at the DRE40 early supporting slope. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE40EarlyB
open C003B.BlockGap C149.DRE43ThresholdSupport C149.DRE43Completion
open C149.TwoEigenvalueGeometricWrapper

/-- Source DRE40's physical spectral-layer integral at the fixed early
supporting slope b=75/91, for the SAME compatible generator and comparison
pair. The comparison blocks may be noncommuting and non-block-diagonal.
Both threshold labels are partial complex cut frames. The cap on gamma₁
makes that label empty on 1≤t<2; the fixed-b mass bound remains valid there.
This does not assert a full profile or an all-input minimax exchange. -/
theorem physical_rate_output_le_early_b_input
    (N : ℕ) (hN : 0 < N)
    (E₀ E₁ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)
    (gamma₀ gamma₁ : (Fin N ⊕ Fin N) → ℝ)
    (hgamma₀ : ∀ i, 0 ≤ gamma₀ i) (hgamma₁ : ∀ i, 0 ≤ gamma₁ i)
    (hcap₀ : ∀ i, gamma₀ i ≤ 2) (hcap₁ : ∀ i, gamma₁ i ≤ 1)
    (hcompat : rateMatrix E₀ gamma₀ * repeatedHelper N (4 / 5) (1 / 5) *
      rateMatrix E₁ gamma₁ = 0)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (_hCsum : C₀ + C₁ = repeatedHelper N (4 / 5) (1 / 5)) :
    physicalRateOutput C₀ C₁ (1/2) 2 E₀ E₁ gamma₀ gamma₁ ≤
      (75/91:ℝ)*rTr
        (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) := by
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
  have hLate (t : ℝ) (ht : t ∈ Ico (1:ℝ) 2) :
      l t = 0 ∧ g t = (1-(1/2:ℝ)^2)*k t := by
    have hempty := rateCut_eq_empty gamma₁ 1 t hcap₁ ht.1
    have hi : IsEmpty ↥(rateCut gamma₁ t) := by rw [hempty]; infer_instance
    let := hi
    constructor
    · dsimp only [l]
      rw [cutFrame_mass,hempty]
      simp
    · exact comparisonMass_empty_right C₀ C₁ (1/2) (by norm_num) (by norm_num) _ _
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) :
      g t ≤ (75/91:ℝ)*(k t+l t) := by
    by_cases hearly : t < 1
    · have hcross := rate_cross_zero E₀ E₁ gamma₀ gamma₁
        (repeatedHelper N (4/5) (1/5)) hcompat t t ht.1.le ht.1.le
      exact repeatedHelper_comparisonMass_le_early_b N hN C₀ C₁
        (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
        (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _) hcross hC₀ hC₁
    · obtain ⟨hlzero,hglate⟩ := hLate t ⟨le_of_not_gt hearly,ht.2⟩
      have hk0 : 0 ≤ k t := by
        dsimp [k,C149.DRE43Completion.mass]
        exact C003B.PositiveTrace.trace_mul_nonneg hC₀
          (Matrix.posSemidef_self_mul_conjTranspose _)
      rw [hlzero,hglate]
      nlinarith
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo (show (0:ℝ) ≤ 2 by norm_num)
    (hg 0 2) (((hk 0 2).add (hl 0 2)).const_mul (75/91:ℝ)) hpoint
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
  rw [intervalIntegral.integral_const_mul,hX] at hint
  rw [hY]
  exact hint

end C149.DRE40EarlyB
