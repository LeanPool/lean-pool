/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CombinedKernel

/-! DRE20 BR12 §5: the positive-semidefinite Dirichlet kernel-sum step.
This algebraic lemma needs the two actual KMS Dirichlet matrices and their
positivity as explicit inputs; it does not assert either input has been
constructed or verified for the physical three-channel generator. -/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A sum of positive semidefinite Dirichlet matrices has precisely the
intersection of their nullspaces, without a pre-assumed kernel conclusion. -/
theorem posSemidef_sum_kernel_iff {DBase DBridge : Matrix ι ι ℂ}
    (hBase : DBase.PosSemidef) (hBridge : DBridge.PosSemidef) (v : ι → ℂ) :
    (DBase + DBridge) *ᵥ v = 0 ↔
      DBase *ᵥ v = 0 ∧ DBridge *ᵥ v = 0 := by
  constructor
  · intro hsum
    have hq : star v ⬝ᵥ (DBase *ᵥ v) +
        star v ⬝ᵥ (DBridge *ᵥ v) = 0 := by
      have h := congrArg (fun w : ι → ℂ ↦ star v ⬝ᵥ w) hsum
      simpa [Matrix.add_mulVec, dotProduct_add] using h
    obtain ⟨hzeroBase, hzeroBridge⟩ :=
      (add_eq_zero_iff_of_nonneg
        (hBase.dotProduct_mulVec_nonneg v)
        (hBridge.dotProduct_mulVec_nonneg v)).mp hq
    exact ⟨hBase.dotProduct_mulVec_zero_iff.mp hzeroBase,
      hBridge.dotProduct_mulVec_zero_iff.mp hzeroBridge⟩
  · rintro ⟨hbase, hbridge⟩
    simp [Matrix.add_mulVec, hbase, hbridge]


/-- Exact stationary carré-du-champ identity for the actual finite GKSL adjoint.
This is a GNS-weighted dissipation identity, not the KMS-metric positivity
needed for DRE20's sum-kernel conclusion. -/
theorem stationary_gns_carre {n k : Type*} [Fintype n]
    [Fintype k] {B ρ : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (hstat : generator B L ρ = 0)
    (X : Matrix n n ℂ) :
    Matrix.trace (ρ * ((generatorAdjoint B L X)ᴴ * X)) +
      Matrix.trace (ρ * (Xᴴ * generatorAdjoint B L X)) =
      -(∑ a, Matrix.trace (ρ *
        ((L a * X - X * L a)ᴴ * (L a * X - X * L a)))) := by
  have hc := generatorAdjoint_carre B L X
  rw [generatorAdjoint_conjTranspose hB] at hc
  have ht := congrArg (fun Z : Matrix n n ℂ ↦ Matrix.trace (ρ * Z)) hc
  have hleft : Matrix.trace (ρ *
      (generatorAdjoint B L (Xᴴ * X) - (generatorAdjoint B L X)ᴴ * X -
        Xᴴ * generatorAdjoint B L X)) =
      Matrix.trace (ρ * generatorAdjoint B L (Xᴴ * X)) -
        Matrix.trace (ρ * ((generatorAdjoint B L X)ᴴ * X)) -
        Matrix.trace (ρ * (Xᴴ * generatorAdjoint B L X)) := by
    simp only [mul_sub, Matrix.trace_sub]
  rw [hleft, stationary_trace_generatorAdjoint hB L hstat,
    Matrix.mul_sum, Matrix.trace_sum] at ht
  linear_combination -ht

end C113
