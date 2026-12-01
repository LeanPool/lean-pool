/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149NativeEffectData
public import LeanPool.C149.C149FixedEffectValue

/-! Identification with the literal fixed-generator native comparison
optimization. The effect value is not a replacement abstract model: this file
proves equality of the full achievable sets for faithful arbitrary helpers. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateOperators
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The spectral outputs attained by PSD helper splits within the trace budget. -/
def nativeFixedValues (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) : Set ℝ :=
  {y | ∃ C : Matrix H H ℂ, 0≤C ∧ C≤tau ∧
    rTr (C*rateMatrix F0 g0)+rTr ((tau-C)*rateMatrix F1 g1)≤xi ∧
    y=physicalRateOutput C (tau-C) c beta F0 F1 g0 g1}

/-- The supremum of spectral outputs over helper splits satisfying the trace budget. -/
def nativeFixedValue (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) : ℝ :=
  sSup (nativeFixedValues tau c beta xi F0 F1 g0 g1)

theorem nativeFixedValues_eq_effectValues (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (htau : tau.PosDef) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) :
    nativeFixedValues tau c beta xi F0 F1 g0 g1 =
      (Y tau (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1)) ''
        feasibleEffects tau (rateMatrix F0 g0) (rateMatrix F1 g1) xi := by
  ext y
  constructor
  · rintro ⟨C,hC,hCt,hbudget,rfl⟩
    let E := pullback tau C
    have hE : Effect E := pullback_effect tau C htau hC hCt
    have hEC : sandwich tau E=C := sandwich_pullback tau C htau
    refine ⟨E,⟨hE,?_⟩,?_⟩
    · simpa only [X,hEC] using hbudget
    · rw [←native_output_eq_Y tau E c beta hc hc1 F0 F1 g0 g1,hEC]
  · rintro ⟨E,⟨hE,hbudget⟩,rfl⟩
    have hC := sandwich_comparison tau E htau.posSemidef.nonneg hE
    refine ⟨sandwich tau E,hC.1,hC.2,hbudget,?_⟩
    exact (native_output_eq_Y tau E c beta hc hc1 F0 F1 g0 g1).symm

theorem nativeFixedValue_eq_fixedValue (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (htau : tau.PosDef) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) :
    nativeFixedValue tau c beta xi F0 F1 g0 g1 =
      fixedValue tau (rateMatrix F0 g0) (rateMatrix F1 g1)
        (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi := by
  unfold nativeFixedValue fixedValue
  rw [nativeFixedValues_eq_effectValues tau c beta xi htau hc hc1 F0 F1 g0 g1]

/-- An actual original C0,C1 comparison attains the native fixed-rate value. -/
theorem nativeFixedValue_mem (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (htau : tau.PosDef) (hc : 0 ≤ c) (hc1 : c < 1) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcomp : rateMatrix F0 g0 * tau * rateMatrix F1 g1 = 0) :
    nativeFixedValue tau c beta xi F0 F1 g0 g1 ∈ nativeFixedValues tau c beta xi F0 F1 g0 g1 := by
  obtain ⟨E,hE,hXE,heq,_⟩ := exists_fixedValue_maximizer tau (rateMatrix F0 g0)
    (rateMatrix F1 g1) (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi
    htau.posSemidef.nonneg (rateMatrix_nonneg F0 g0 hg0) (rateMatrix_nonneg F1 g1 hg1) hcomp hxi
  rw [nativeFixedValues_eq_effectValues tau c beta xi htau hc hc1 F0 F1 g0 g1,
    nativeFixedValue_eq_fixedValue tau c beta xi htau hc hc1 F0 F1 g0 g1,heq]
  exact ⟨E,⟨hE,hXE⟩,rfl⟩

end C149.ComparisonEffects
