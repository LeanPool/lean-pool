/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.HelperPlaneInvariance
public import LeanPool.C149.C149.DRE43RateGeometry

/-! Orthogonal projectors onto the actual frame ranges commute with the invariant planes. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.ActualPlaneProjectors
open C003B.BlockGap C149.DRE43ThresholdSupport
open C149.HelperPlaneRank C149.HelperPlaneInvariance
open C149.HelperPlaneWhitening C149.ProjectionPlaneInterface
open C149.TwoEigenvalueGeometricWrapper

variable {k I : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I]

/-- A Hermitian plane preserving an actual isometric frame range commutes with
the frame's orthogonal projector. -/
theorem frameProjection_commutes_of_invariant
    (E : Matrix k k ℂ) (V : Matrix k I ℂ)
    (hE : E.IsHermitian) (hV : Vᴴ * V = 1)
    (hinvariant : ∀ x, x ∈ matRange V → E.toEuclideanLin x ∈ matRange V) :
    E * (V * Vᴴ) = (V * Vᴴ) * E := by
  have hRange : LinearMap.range (E * V).toEuclideanLin ≤
      LinearMap.range V.toEuclideanLin := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    simpa only [matRange, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply] using
      hinvariant (V.toEuclideanLin y) (LinearMap.mem_range_self V.toEuclideanLin y)
  have hcontain := projection_eq_of_range V (E * V) hV hRange
  have hEV : E * V = V * (Vᴴ * E * V) := by
    calc
      E * V = V * Vᴴ * (E * V) := hcontain.symm
      _ = V * (Vᴴ * E * V) := by simp only [Matrix.mul_assoc]
  have hVE : Vᴴ * E = (Vᴴ * E * V) * Vᴴ := by
    have hh := congrArg Matrix.conjTranspose hEV
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hE.eq, Matrix.mul_assoc] using hh
  calc
    E * (V * Vᴴ) = (E * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * ((Vᴴ * E * V) * Vᴴ) := by rw [hEV]; simp only [Matrix.mul_assoc]
    _ = (V * Vᴴ) * E := by rw [← hVE]; simp only [Matrix.mul_assoc]

/-- The physical normal-form plane commutes with the actual W range
projector, for arbitrary complex isometric W. -/
theorem actual_W_plane_projector_commutes {N : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) :
    (planeProjection d i) * (W * Wᴴ) = (W * Wᴴ) * (planeProjection d i) := by
  exact frameProjection_commutes_of_invariant (planeProjection d i) W
    (planeProjection_hermitian d i) hW
    (actual_W_plane_invariance N hN p q hp hq W hW d i)

/-- The same physical plane commutes with the actual F projector where F is
the full weighted complement of W. -/
theorem actual_F_plane_projector_commutes {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) :
    (planeProjection d i) * (F * Fᴴ) = (F * Fᴴ) * (planeProjection d i) := by
  exact frameProjection_commutes_of_invariant (planeProjection d i) F
    (planeProjection_hermitian d i) hF
    (actual_F_plane_invariance N hN p q hp hq F W hW hComp d i)

end C149.ActualPlaneProjectors
