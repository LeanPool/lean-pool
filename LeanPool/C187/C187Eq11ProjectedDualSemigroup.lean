/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GraphDualHeatComposition

/-! Ground subtraction commutes with the shifted heat propagation after a
positive graph-dual smoothing time. -/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace C187.PassB

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Once the initial form-dual image has been taken, the exact projected
shifted heat can be propagated as an ordinary Hilbert state. -/
theorem graph_dual_heat_groundSubtracted_split
    (J : F →L[ℝ] H) (hJ : Function.Injective J)
    (Sa Sb Sab : H →L[ℝ] H) (La Lab : H →L[ℝ] F) (Da Dab : StrongDual ℝ F →L[ℝ] H)
    (hLa : J.comp La = Sa) (hLab : J.comp Lab = Sab) (hSum : Sab = Sa.comp Sb)
    (hSym : Sb.IsSymmetric)
    (hDa : ∀ f v, ⟪Da f, v⟫_ℝ = f (La v)) (hDab : ∀ f v, ⟪Dab f, v⟫_ℝ = f (Lab v))
    (a b E : ℝ) (z : F) (hMode : Sb (J z) = Real.exp (-(b * E)) • J z)
    (f : StrongDual ℝ F) :
    Real.exp ((a + b) * E) • Dab f - f z • J z =
      Real.exp (b * E) • Sb (Real.exp (a * E) • Da f - f z • J z) := by
  have hComp := graph_dual_heat_composition J hJ Sa Sb Sab La Lab Da Dab hLa hLab hSum hSym hDa
      hDab f
  have hExp : Real.exp ((a + b) * E) = Real.exp (b * E) * Real.exp (a * E) := by
    rw [add_mul, Real.exp_add, mul_comm]
  have hCancel : Real.exp (b * E) * (f z * Real.exp (-(b * E))) = f z := by
    calc
      _ = f z * (Real.exp (b * E) * Real.exp (-(b * E))) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  simp only [hComp, hExp, map_sub, map_smul, hMode, smul_sub, smul_smul, hCancel]

/-- The initial shifted graph-dual image with its ground component removed
can be supplied directly to the physical gap estimate. -/
theorem graph_dual_heat_shifted_groundSubtracted_orthogonal
    (J : F →L[ℝ] H) (hJ : Function.Injective J)
    (S : H →L[ℝ] H) (L : H →L[ℝ] F) (D : StrongDual ℝ F →L[ℝ] H)
    (hLift : J.comp L = S) (hPair : ∀ f v, ⟪D f, v⟫_ℝ = f (L v))
    (a E : ℝ) (z : F) (hMode : S (J z) = Real.exp (-(a * E)) • J z)
    (hNorm : ‖J z‖ = 1) (f : StrongDual ℝ F) :
    ⟪Real.exp (a * E) • D f - f z • J z, J z⟫_ℝ = 0 := by
  have hOr := graph_dual_heat_sub_ground_orthogonal J hJ S L D hLift hPair z
    (Real.exp (-(a * E))) hMode hNorm f
  have hCancel : Real.exp (a * E) * (Real.exp (-(a * E)) * f z) = f z := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hScale : Real.exp (a * E) • (D f - (Real.exp (-(a * E)) * f z) • J z) =
      Real.exp (a * E) • D f - f z • J z := by
    rw [smul_sub, smul_smul, hCancel]
  rw [← hScale, real_inner_smul_left, hOr, mul_zero]

end C187.PassB
