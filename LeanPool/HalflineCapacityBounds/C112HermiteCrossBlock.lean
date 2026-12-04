/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.C112OrthonormalSynthesis
public import LeanPool.HalflineCapacityBounds.C112HermiteOrthonormal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual spatial-sign cross-block in C112 Appendix A.3. -/

@[expose] public section



noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace C112.Hermite

theorem even_orthonormal : Orthonormal ℂ (fun j : ℕ ↦ orbital (2 * j)) :=
  actualHermite_orthonormal.comp _ (by intro i j h; omega)

theorem odd_orthonormal : Orthonormal ℂ (fun j : ℕ ↦ orbital (2 * j + 1)) :=
  actualHermite_orthonormal.comp _ (by
    intro i j h
    change 2 * i + 1 = 2 * j + 1 at h
    omega)

/-- The isometric synthesis of even Hermite modes. -/
def evenSynthesis : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] Wave :=
  orthonormalSynthesis even_orthonormal

/-- The isometric synthesis of odd Hermite modes. -/
def oddSynthesis : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] Wave :=
  orthonormalSynthesis odd_orthonormal

theorem evenSynthesis_single (j : ℕ) :
    evenSynthesis (lp.single 2 j (1 : ℂ)) = orbital (2 * j) := by
  simp [evenSynthesis, orthonormalSynthesis_single]

theorem oddSynthesis_single (t : ℕ) :
    oddSynthesis (lp.single 2 t (1 : ℂ)) = orbital (2 * t + 1) := by
  simp [oddSynthesis, orthonormalSynthesis_single]

/-- The odd-to-even block of multiplication by the actual spatial sign. -/
def signCrossBlock : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  evenSynthesis.toContinuousLinearMap.adjoint ∘L
    spatialSign.toContinuousLinearMap ∘L oddSynthesis.toContinuousLinearMap

theorem norm_signCrossBlock_le_one : ‖signCrossBlock‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖evenSynthesis.toContinuousLinearMap.adjoint (spatialSign (oddSynthesis x))‖ ≤
    1 * ‖x‖
  calc
    _ ≤ ‖evenSynthesis.toContinuousLinearMap.adjoint‖ * ‖spatialSign (oddSynthesis x)‖ :=
      evenSynthesis.toContinuousLinearMap.adjoint.le_opNorm _
    _ ≤ _ := by
      rw [LinearIsometryEquiv.norm_map, spatialSign.norm_map, oddSynthesis.norm_map]
      exact mul_le_mul_of_nonneg_right evenSynthesis.norm_toContinuousLinearMap_le (norm_nonneg _)

/-- The exact (A.3) entries in the standard coefficient basis. -/
theorem signCrossBlock_entry (j t : ℕ) :
    ⟪lp.single 2 j (1 : ℂ), signCrossBlock (lp.single 2 t (1 : ℂ))⟫_ℂ =
      ((p j : ℂ) * (r t : ℂ)) / (2 * ((t : ℂ) - j + 1 / 2)) := by
  change ⟪lp.single 2 j (1 : ℂ),
    (orthonormalSynthesis even_orthonormal).toContinuousLinearMap.adjoint
      (spatialSign (oddSynthesis (lp.single 2 t (1 : ℂ))))⟫_ℂ = _
  rw [orthonormalSynthesis_adjoint_inner, oddSynthesis_single]
  have h := sign_inner_A3 j t
  push_cast at h
  exact h

end C112.Hermite

end
