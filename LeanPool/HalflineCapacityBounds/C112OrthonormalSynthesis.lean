/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Hilbert synthesis using the actual entries of an orthonormal family. -/

@[expose] public section

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace C112

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {v : ι → E}

/-- Synthesis into the Hilbert space of the given orthonormal family. -/
def orthonormalSynthesis (hv : Orthonormal ℂ v) :
    lp (fun _ : ι ↦ ℂ) 2 →ₗᵢ[ℂ] E :=
  hv.orthogonalFamily.linearIsometry

theorem orthonormalSynthesis_single [DecidableEq ι] (hv : Orthonormal ℂ v) (i : ι) (z : ℂ) :
    orthonormalSynthesis hv (lp.single 2 i z) = z • v i := by
  rw [orthonormalSynthesis, hv.orthogonalFamily.linearIsometry_apply_single]
  exact LinearIsometry.toSpanSingleton_apply _ _

theorem orthonormalSynthesis_hasSum (hv : Orthonormal ℂ v) (x : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun i ↦ x i • v i) (orthonormalSynthesis hv x) := by
  simpa only [orthonormalSynthesis, LinearIsometry.toSpanSingleton_apply] using
    hv.orthogonalFamily.hasSum_linearIsometry x

theorem orthonormalSynthesis_adjoint_inner [DecidableEq ι]
    (hv : Orthonormal ℂ v) (i : ι) (x : E) :
    ⟪lp.single 2 i (1 : ℂ), (orthonormalSynthesis hv).toContinuousLinearMap.adjoint x⟫_ℂ =
      ⟪v i, x⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪orthonormalSynthesis hv (lp.single 2 i (1 : ℂ)), x⟫_ℂ = _
  rw [orthonormalSynthesis_single, one_smul]

end C112

end

end
