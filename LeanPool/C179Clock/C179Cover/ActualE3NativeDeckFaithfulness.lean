/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeDeckAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual E3 Native Deck Faithfulness. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

theorem c179_E3_original_deck_kernel (p : PGL(2, ℝ))
    (hp : actualDeckMatrix p = 1) : p = 1 := by
  obtain ⟨g,hg,hRead⟩ := A62U5.Deck.exists_normalized p
  have hNorm : normalizedLorentz g = 1 := by
    rw [← actual_deck_eq_of_normalized g hg, hRead, hp]
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  have h₀₀ : (a^2+c^2+b^2+d^2)/2 = 1 := by
    have h := congrArg (fun M : CoverMatrix => M 0 0) hNorm
    change (a^2+c^2+b^2+d^2)/2 = (1 : CoverMatrix) 0 0 at h
    simpa only [Matrix.one_apply_eq] using h
  have h₂₂ : (a^2-c^2-b^2+d^2)/2 = 1 := by
    have h := congrArg (fun M : CoverMatrix => M 2 2) hNorm
    change (a^2-c^2-b^2+d^2)/2 = (1 : CoverMatrix) 2 2 at h
    simpa only [Matrix.one_apply_eq] using h
  have h₁₁ : a*d+b*c = 1 := by
    have h := congrArg (fun M : CoverMatrix => M 1 1) hNorm
    change a*d+b*c = (1 : CoverMatrix) 1 1 at h
    simpa only [Matrix.one_apply_eq] using h
  have hbc : b^2+c^2 = 0 := by nlinarith only [h₀₀,h₂₂]
  have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith only [hbc,sq_nonneg c])
  have hc : c = 0 := sq_eq_zero_iff.mp (by nlinarith only [hbc,sq_nonneg b])
  have had : a*d = 1 := by simpa only [hb,zero_mul,add_zero] using h₁₁
  have hSum : a^2+d^2 = 2 := by nlinarith only [h₀₀,hbc]
  have hEq : a = d := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith only [had,hSum]))
  have ha : a ≠ 0 := by
    intro h
    rw [h,zero_mul] at had
    exact zero_ne_one had
  let u := Units.mk0 a ha
  have hG : g = Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change g i j = Matrix.scalar (Fin 2) a i j
    fin_cases i <;> fin_cases j
    · change a = Matrix.scalar (Fin 2) a 0 0
      simp [Matrix.scalar]
    · simpa [Matrix.scalar,Matrix.diagonal_apply] using hb
    · simpa [Matrix.scalar,Matrix.diagonal_apply] using hc
    · simpa [Matrix.scalar,Matrix.diagonal_apply] using hEq.symm
  rw [← hRead,hG,ProjGenLinGroup.mk_scalar]

theorem c179_E3_original_deck_injective : Function.Injective actualDeckMatrix := by
  intro p q h
  have hk : actualDeckMatrix (p*q⁻¹) = 1 := by
    rw [actual_deck_mul,h,← actual_deck_mul,mul_inv_cancel,actual_deck_one]
  exact mul_inv_eq_one.mp (c179_E3_original_deck_kernel (p*q⁻¹) hk)

end
end C179Cover
