/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.EuclideanGraphNorm

/-! # Scaled Basis Norm -/

@[expose] public section
namespace OAI

section

namespace Erdos3

theorem divided_basisFun_eq_smul {σ : Type*} [Finite σ]
    (T : σ → ℝ) (i : σ) :
    (fun j => (Pi.basisFun ℝ σ i) j / T j) = (1 / T i) • Pi.basisFun ℝ σ i := by
  classical
  let _ := Fintype.ofFinite σ
  funext j
  by_cases hij : i = j
  · subst j
    simp
  · simp [Pi.basisFun_apply, Ne.symm hij]

theorem linearMap_divided_basis_norm_le {E σ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite σ]
    (G : (σ → ℝ) →ₗ[ℝ] E) (T : σ → ℝ) (i : σ) (hTi : 0 < T i)
    (B : ℝ) (hB : ‖G (Pi.basisFun ℝ σ i)‖ ≤ B) :
    ‖G (fun j => (Pi.basisFun ℝ σ i) j / T j)‖ ≤ B / T i := by
  classical
  let _ := Fintype.ofFinite σ
  rw [divided_basisFun_eq_smul, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hTi)]
  calc
    _ ≤ (1 / T i) * B := mul_le_mul_of_nonneg_left hB (one_div_pos.mpr hTi).le
    _ = B / T i := by ring

end Erdos3

end

end OAI
