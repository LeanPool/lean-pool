/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.X0SepEnum

/-! # Separation certificates for the normal-form contractions -/

@[expose] public section

namespace QED.GradedProof.X0

open QED.TwoLoop.Enumeration (stdList1)

theorem sepCheck_1_0 : SepCheckσ stdList1[0] := by decide +kernel

theorem sepCheck_1_1 : SepCheckσ stdList1[1] := by decide +kernel

theorem sepCheck_1_2 : SepCheckσ stdList1[2] := by decide +kernel

theorem sepCheck_1_3 : SepCheckσ stdList1[3] := by decide +kernel

theorem sepCheck_1_4 : SepCheckσ stdList1[4] := by decide +kernel

theorem sepCheck_1_5 : SepCheckσ stdList1[5] := by decide +kernel

theorem sepCheck_1_6 : SepCheckσ stdList1[6] := by decide +kernel

theorem sepCheck_1_7 : SepCheckσ stdList1[7] := by decide +kernel

theorem sepCheck₁ : SepCheck stdList1 := by
  intro σ hσ h0 hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
  have hl : stdList1.length = 8 := rfl
  rw [hl] at hi
  interval_cases i
  · exact sepCheck_1_0
  · exact sepCheck_1_1
  · exact sepCheck_1_2
  · exact sepCheck_1_3
  · exact sepCheck_1_4
  · exact sepCheck_1_5
  · exact sepCheck_1_6
  · exact sepCheck_1_7

end QED.GradedProof.X0

end
