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

open QED.TwoLoop.Enumeration (stdList0)

theorem sepCheck_0_1 : SepCheckσ stdList0[1] := by decide +kernel

theorem sepCheck_0_2 : SepCheckσ stdList0[2] := by decide +kernel

theorem sepCheck_0_3 : SepCheckσ stdList0[3] := by decide +kernel

theorem sepCheck_0_4 : SepCheckσ stdList0[4] := by decide +kernel

theorem sepCheck_0_5 : SepCheckσ stdList0[5] := by decide +kernel

theorem sepCheck_0_6 : SepCheckσ stdList0[6] := by decide +kernel

theorem sepCheck_0_7 : SepCheckσ stdList0[7] := by decide +kernel

theorem stdList0_zero_cycle : ∀ x, Equiv.Perm.SameCycle stdList0[0] x (.inl 0) := by
  decide +kernel

theorem sepCheck₀ : SepCheck stdList0 := by
  intro σ hσ h0 hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
  have hl : stdList0.length = 8 := rfl
  rw [hl] at hi
  interval_cases i
  · exact absurd stdList0_zero_cycle hc
  · exact sepCheck_0_1
  · exact sepCheck_0_2
  · exact sepCheck_0_3
  · exact sepCheck_0_4
  · exact sepCheck_0_5
  · exact sepCheck_0_6
  · exact sepCheck_0_7

end QED.GradedProof.X0

end
