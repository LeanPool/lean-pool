/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.Phi43.BPHZ.SemigroupTestTreesI3Psi2N1
public import LeanPool.DynamicalPhi43.Phi43.BPHZ.TreeI3Psi2DiagramMultiN2
public import LeanPool.DynamicalPhi43.Phi43.BPHZ.SemigroupTestTreesDiffI3PsiDom

/-!
# Global pointwise domination of the weights of the difference diagrams of `I(Ψ³)Ψ²`

The difference diagrams use the global chain estimates from
`SemigroupTestTreesDiffI3PsiDom` and the following exponent loss on a ball.
-/

public section

open MeasureTheory

namespace RegularityStructures

/-- A centred power loses `δ` of its exponent on a ball of radius `D`. -/
theorem singularPow_loss_le_of_le {p δ D : ℝ} (hδ : 0 ≤ δ) {c w : SpaceTime}
    (h : 0 < torusParabolicSize (c - w)) (hD : torusParabolicSize (c - w) ≤ D) :
    singularPow p c w ≤ D ^ δ * singularPow (p + δ) c w := by
  have hpow : singularPow p c w = torusParabolicSize (c - w) ^ δ * singularPow (p + δ) c w := by
    unfold singularPow
    rw [← Real.rpow_add h]; congr 1; ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le hD hδ) (singularPow_nonneg _ _ _)

end RegularityStructures

end
