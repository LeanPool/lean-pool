/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.Incoh.SourceRootMask
public import LeanPool.WaveTurbulence.Foundations.Incoh.LocalizedSourceIntegral

/-! # Exact insertion of the fixed smooth root mask in the actual source -/

public section
noncomputable section
open MeasureTheory

namespace WaveTurbulence.Incoh

/-- The source root mask is exactly one wherever the actual localized leaf product is nonzero. -/
theorem RootInputCoordinates.sourceRootMask_mul_localizedLeafWeight {d n m w : ℕ}
    {P : MomentumTreeData n m w} (C : RootInputCoordinates P)
    (f : Fin m → Mom d → ℂ) (c : Fin m → Fin d → ℤ) (k : Mom d)
    (x : Fin n → Fin 2 → Mom d) :
    sourceRootMask c k * P.localizedLeafWeight f c k x = P.localizedLeafWeight f c k x := by
  by_cases hz : P.inputCellWeight c k x = 0
  · simp only [P.localizedLeafWeight_eq, hz, mul_zero]
  · rw [C.sourceRootMask_eq_one c k x hz, one_mul]

/-- The smooth root mask changes none of the literal localized source operators. No analytic
assumption is needed for this identity; it follows from the finite integer root row. -/
theorem RootInputCoordinates.sourceRootMask_mul_localizedSourceIntegral {d n m w : ℕ}
    {P : MomentumTreeData n m w} (C : RootInputCoordinates P)
    (ζ : Circle) (L γ δ : ℝ) (Q : Fin n → LayerLink d) (I : Set (Fin n → Fin 2 → ℝ))
    (f : Fin m → Mom d → ℂ) (c : Fin m → Fin d → ℤ)
    (z : (Fin n × Fin 2) → Fin d → ℤ) (k : Mom d) :
    sourceRootMask c k * P.localizedSourceIntegral ζ L γ δ Q I f c z k =
      P.localizedSourceIntegral ζ L γ δ Q I f c z k := by
  by_cases hm : sourceRootMask c k = 1
  · rw [hm, one_mul]
  · have hz (x : Fin n → Fin 2 → Mom d) : P.localizedLeafWeight f c k x = 0 := by
      have hc : P.inputCellWeight c k x = 0 := by
        by_contra hn
        exact hm (C.sourceRootMask_eq_one c k x hn)
      simp only [P.localizedLeafWeight_eq, hc, mul_zero]
    have hi : P.localizedSourceIntegral ζ L γ δ Q I f c z k = 0 := by
      simp only [MomentumTreeData.localizedSourceIntegral, hz, mul_zero, zero_mul, tsum_zero,
        integral_zero]
    rw [hi, mul_zero]

end WaveTurbulence.Incoh
