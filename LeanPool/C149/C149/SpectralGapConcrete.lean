/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SpectralGap
public import LeanPool.C149.C149.CQPullback

/-! The support projection of a finite complex Gram matrix. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.SpectralGapConcrete

/-- The support of the Gram matrix `B Bᴴ`, defined by its positive
eigenvalue subspace. The zero-eigenvalue cutoff makes this valid when `B=0`. -/
def gramSupportProjection {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) : Matrix n n ℂ :=
  1 - C149.SpectralGap.lowSpectralProjection
    (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian 0

theorem gramSupportProjection_hermitian
    {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) : (gramSupportProjection B).IsHermitian := by
  unfold gramSupportProjection C149.SpectralGap.lowSpectralProjection
  exact isHermitian_one.sub (C003B.BlockGap.spectralProjection_hermitian
    (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian _)

theorem gramSupportProjection_idempotent
    {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) : gramSupportProjection B * gramSupportProjection B =
      gramSupportProjection B := by
  let Q := C149.SpectralGap.lowSpectralProjection
    (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian 0
  have hQ2 : Q*Q=Q := C003B.BlockGap.spectralProjection_idempotent _ _
  change (1-Q)*(1-Q)=1-Q
  noncomm_ring [hQ2]

theorem gramSupportProjection_range
    {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) : (1 - gramSupportProjection B) * B = 0 := by
  let hG := Matrix.posSemidef_self_mul_conjTranspose B
  let Q := C149.SpectralGap.lowSpectralProjection hG.isHermitian 0
  let J : Finset n := Finset.univ.filter fun i => hG.isHermitian.eigenvalues i ≤ 0
  have hJ : ∀ i ∈ J, hG.isHermitian.eigenvalues i ≤ 0 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hQ0 : Q * (B*Bᴴ) * Q ≤ (0:ℝ) • Q :=
    C149.SpectralGap.spectralProjection_upper hG.isHermitian J 0 hJ
  have hQherm : Q.IsHermitian := C003B.BlockGap.spectralProjection_hermitian _ _
  have hQGQpsd : (Q*(B*Bᴴ)*Q).PosSemidef := by
    simpa only [hQherm.eq] using hG.conjTranspose_mul_mul_same Q
  have hQGQ : Q*(B*Bᴴ)*Q=0 := by
    apply le_antisymm
    · simpa using hQ0
    · exact hQGQpsd.nonneg
  have hQB : Q*B=0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    have heq : (Q*B)*(Q*B)ᴴ = Q*(B*Bᴴ)*Q := by
      rw [conjTranspose_mul, hQherm.eq]
      noncomm_ring
    rw [heq, hQGQ]
  change (1-(1-Q))*B=0
  simpa using hQB


end C149.SpectralGapConcrete
