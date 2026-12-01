/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.TwoEigenvalueGeometricWrapper
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Existence of finite isometric frames and weighted complements. -/

@[expose] public section

noncomputable section
open Matrix

namespace C149.ComplementExist
open C149.TwoEigenvalueGeometricWrapper

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- Every finite complex Euclidean subspace has an isometric rectangular frame.
This includes zero-dimensional subspaces. -/
theorem exists_isometric_frame_for_subspace
    (K : Submodule ℂ (EuclideanSpace ℂ k)) :
    ∃ m : ℕ, ∃ F : Matrix k (Fin m) ℂ,
      Fᴴ * F = 1 ∧ LinearMap.range F.toEuclideanLin = K := by
  classical
  let m := Module.finrank ℂ K
  let b : OrthonormalBasis (Fin m) ℂ K := stdOrthonormalBasis ℂ K
  let f : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ k :=
    K.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let F : Matrix k (Fin m) ℂ := Matrix.toEuclideanLin.symm f.toLinearMap
  have hFmap : F.toEuclideanLin = f.toLinearMap := by simp [F]
  have hGram : Fᴴ * F = 1 := by
    apply Matrix.toEuclideanLin.injective
    calc
      (Fᴴ * F).toEuclideanLin = Fᴴ.toEuclideanLin ∘ₗ F.toEuclideanLin := by
        exact Matrix.toLpLin_mul_same 2 Fᴴ F
      _ = f.adjoint ∘ₗ f.toLinearMap := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hFmap]
      _ = LinearMap.id := f.adjoint_comp_self'
      _ = (1 : Matrix (Fin m) (Fin m) ℂ).toEuclideanLin := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hRange : LinearMap.range F.toEuclideanLin = K := by
    rw [hFmap]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (b.repr.symm y).property
    · intro hx
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      simp [f]
  exact ⟨m, F, hGram, hRange⟩

omit [DecidableEq k] in
/-- The source's full weighted complement can always be chosen as an
orthonormal frame of the actual orthogonal subspace, even for empty or full W. -/
theorem exists_full_weighted_complement
    {J : Type*} [Fintype J] [DecidableEq J]
    (tau : Matrix k k ℂ) (W : Matrix k J ℂ) :
    ∃ m : ℕ, ∃ F : Matrix k (Fin m) ℂ,
      Fᴴ * F = 1 ∧ FullWeightedComplement tau F W := by
  let K : Submodule ℂ (EuclideanSpace ℂ k) :=
    (LinearMap.range (tau * W).toEuclideanLin)ᗮ
  obtain ⟨m, F, hF, hRange⟩ := exists_isometric_frame_for_subspace K
  exact ⟨m, F, hF, hRange⟩

end C149.ComplementExist

end
