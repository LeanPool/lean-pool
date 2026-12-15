/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeHeightLog
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic.Ring

/-! # Native Fin13 Physical Initial Values

Support for the physical clock synchronization theorem. -/

open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace C179Analytic

/-- The native logarithm and its prescribed principal half-power at the
physical positive height exactly satisfy the input equations of the native
based zero-period theorem. The same initial root is also exp(log) minus
the native height cosh. No path or analytic-germ assertion is made here. -/
public theorem native_B1_fin13_physical_initial_values
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ)
    (_ha : ∀ j, v.re ≠ ((k j)⁻¹ • u).re) :
    let H : Fin 13 → ℂ := fun j => b1NativeHeightCosh v.re ((k j)⁻¹ • u) (v.im : ℂ)
    let s : Fin 13 → ℂ := fun j => (H j ^ 2 - 1) ^ (1/2 : ℂ)
    let ℓ : Fin 13 → ℂ := fun j => b1NativeHeightLog v.re ((k j)⁻¹ • u) (v.im : ℂ)
    (∀ j, s j ^ 2 = H j ^ 2 - 1) ∧
      (∀ j, Complex.exp (ℓ j) = H j + s j) ∧
      (∀ j, s j = Complex.exp (ℓ j) - H j) := by
  intro H s ℓ
  have hs (j : Fin 13) : s j ^ 2 = H j ^ 2 - 1 := by
    simpa only [s, one_div] using (Complex.cpow_ofNat_inv_pow (H j ^ 2 - 1) 2)
  have hℓ (j : Fin 13) : Complex.exp (ℓ j) = H j + s j := by
    have hprod : (H j + s j) * (H j - s j) = 1 := by
      calc
        _ = H j ^ 2 - s j ^ 2 := by ring
        _ = _ := by rw [hs j]; ring
    have hne : H j + s j ≠ 0 := by
      intro h
      rw [h, zero_mul] at hprod
      exact zero_ne_one hprod
    change Complex.exp (Complex.log (H j + s j)) = H j + s j
    exact Complex.exp_log hne
  refine ⟨hs, hℓ, ?_⟩
  intro j
  rw [hℓ j]
  ring

end C179Analytic
