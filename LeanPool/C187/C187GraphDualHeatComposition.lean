/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ProjectedHeatModeIntegral

/-! The same heat factors propagate graph-dual data and preserve ground subtraction. -/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace C187.PassB

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- After an initial graph-dual heat time, the ordinary heat semigroup acts
on the resulting state by the exact time composition law. -/
theorem graph_dual_heat_composition (J : F →L[ℝ] H) (hJ : Function.Injective J)
    (S₀ S₁ S : H →L[ℝ] H) (L₀ L : H →L[ℝ] F) (D₀ D : StrongDual ℝ F →L[ℝ] H)
    (hL₀ : J.comp L₀ = S₀) (hL : J.comp L = S) (hSum : S = S₀.comp S₁)
    (hSym : S₁.IsSymmetric)
    (hD₀ : ∀ f v, ⟪D₀ f, v⟫_ℝ = f (L₀ v)) (hD : ∀ f v, ⟪D f, v⟫_ℝ = f (L v))
    (f : StrongDual ℝ F) : D f = S₁ (D₀ f) := by
  apply ext_inner_right ℝ
  intro v
  have hLv : L v = L₀ (S₁ v) := hJ <| calc
    _ = S v := congrArg (fun T : H →L[ℝ] H => T v) hL
    _ = S₀ (S₁ v) := congrArg (fun T : H →L[ℝ] H => T v) hSum
    _ = _ := (congrArg (fun T : H →L[ℝ] H => T (S₁ v)) hL₀).symm
  calc
    _ = f (L v) := hD f v
    _ = f (L₀ (S₁ v)) := congrArg f hLv
    _ = ⟪D₀ f, S₁ v⟫_ℝ := (hD₀ f (S₁ v)).symm
    _ = _ := (hSym (D₀ f) v).symm

/-- The ground term removed from the graph-dual heat is precisely its ground
coefficient. The remaining state lies in the orthogonal complement. -/
theorem graph_dual_heat_sub_ground_orthogonal (J : F →L[ℝ] H) (hJ : Function.Injective J)
    (S : H →L[ℝ] H) (L : H →L[ℝ] F) (D : StrongDual ℝ F →L[ℝ] H)
    (hLift : J.comp L = S) (hPair : ∀ f v, ⟪D f, v⟫_ℝ = f (L v))
    (z : F) (m : ℝ) (hMode : S (J z) = m • J z) (hNorm : ‖J z‖ = 1)
    (f : StrongDual ℝ F) : ⟪D f - (m * f z) • J z, J z⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hNorm, one_pow, mul_one]
  exact sub_eq_zero.mpr (graph_dual_heat_eigenmode_pair J hJ S L D hLift hPair hMode f)

end C187.PassB
