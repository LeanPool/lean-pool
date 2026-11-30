/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.HelperPlaneRank

/-!
# Invariance of the helper planes

The physical square root of the repeated helper commutes with the paired
plane projections, which preserve the frame and its weighted complement.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.HelperPlaneInvariance
open C149.HelperPlaneWhitening C149.HelperPlaneRank C149.ProjectionPlaneInterface
open C149.TwoEigenvalueGeometricWrapper C149.PhysicalHS

variable {N : ℕ} {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}

/-- The diagonal square root of the repeated two-band helper matrix. -/
def repeatedRoot (N : ℕ) (p q : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  diagonal (Sum.elim (fun _ => ((Real.sqrt (p / (N : ℝ))) : ℂ))
    (fun _ => ((Real.sqrt (q / (N : ℝ))) : ℂ)))

theorem repeatedRoot_posSemidef (N : ℕ) (p q : ℝ) :
    (repeatedRoot N p q).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  cases i <;> exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)

theorem repeatedRoot_square (N : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    repeatedRoot N p q * repeatedRoot N p q = repeatedHelper N p q := by
  simp only [repeatedRoot, repeatedHelper, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases i
  · simp only [Sum.elim_inl]
    change (Real.sqrt (p / (N : ℝ)) : ℂ) * (Real.sqrt (p / (N : ℝ)) : ℂ) =
      ((p / (N : ℝ) : ℝ) : ℂ)
    exact_mod_cast Real.mul_self_sqrt (div_nonneg hp (Nat.cast_nonneg N))
  · simp only [Sum.elim_inr]
    change (Real.sqrt (q / (N : ℝ)) : ℂ) * (Real.sqrt (q / (N : ℝ)) : ℂ) =
      ((q / (N : ℝ) : ℝ) : ℂ)
    exact_mod_cast Real.mul_self_sqrt (div_nonneg hq (Nat.cast_nonneg N))

theorem actualRoot_eq (N : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    fixedHelperRoot (repeatedHelper N p q) = repeatedRoot N p q := by
  exact CFC.sqrt_unique (repeatedRoot_square N p q hp hq)
    (repeatedRoot_posSemidef N p q).nonneg

theorem root_blocks (N : ℕ) (p q : ℝ) :
    repeatedRoot N p q =
      fromBlocks ((Real.sqrt (p / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℂ))
        0 0 ((Real.sqrt (q / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [repeatedRoot, Matrix.diagonal_apply, Matrix.one_apply]

theorem root_conjugation (d : PairedNormalForm P) (p q : ℝ) :
    (pairedUnitary d)ᴴ * repeatedRoot N p q * pairedUnitary d = repeatedRoot N p q := by
  simp only [pairedUnitary, root_blocks, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Unitary.coe_star_mul_self]
  simp

theorem root_commutes_coordinate (p q : ℝ) (i : Fin N) :
    repeatedRoot N p q * coordinatePlane i = coordinatePlane i * repeatedRoot N p q := by
  simp only [repeatedRoot, coordinatePlane_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  exact mul_comm _ _

theorem root_commutes_plane (d : PairedNormalForm P) (p q : ℝ) (i : Fin N) :
    repeatedRoot N p q * planeProjection d i = planeProjection d i * repeatedRoot N p q := by
  have h := root_commutes_coordinate (N := N) p q i
  rw [← root_conjugation d p q] at h
  have hh := congrArg (fun A => pairedUnitary d * A * (pairedUnitary d)ᴴ) h
  simp only [← Matrix.mul_assoc, pairedUnitary_mul_star, Matrix.one_mul] at hh
  simpa only [planeProjection, Matrix.mul_assoc, pairedUnitary_mul_star, Matrix.mul_one] using hh

theorem actualRoot_commutes_plane (d : PairedNormalForm P) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (i : Fin N) :
    fixedHelperRoot (repeatedHelper N p q) * planeProjection d i =
      planeProjection d i * fixedHelperRoot (repeatedHelper N p q) := by
  rw [actualRoot_eq N p q hp hq]
  exact root_commutes_plane d p q i

theorem inv_commutes {k : Type*} [Fintype k] [DecidableEq k]
    (B R : Matrix k k ℂ) (hB : IsUnit B) (hc : B * R = R * B) : B⁻¹ * R = R * B⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hB
  calc
    B⁻¹ * R = B⁻¹ * R * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hd, Matrix.mul_one]
    _ = B⁻¹ * (R * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (B * R) * B⁻¹ := by rw [hc]
    _ = R * B⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hd, Matrix.one_mul]

theorem preserves_matRange {k : Type*} [Fintype k] [DecidableEq k]
    (R A : Matrix k k ℂ) (hc : R * A = A * R) :
    ∀ x, x ∈ matRange A → R.toEuclideanLin x ∈ matRange A := by
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨R.toEuclideanLin y, ?_⟩
  have h := congrArg Matrix.toEuclideanLin hc
  have hh := congrArg (fun f => f y) h
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hh.symm

/-- The constructed planes preserve the actual unwhitened W subspace. -/
theorem actual_W_plane_invariance {J : Type*} [Fintype J] [DecidableEq J]
    (N : ℕ) (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W)) (i : Fin N) :
    ∀ x, x ∈ matRange W → (planeProjection d i).toEuclideanLin x ∈ matRange W := by
  have hTau := repeatedHelper_posDef N hN p q hp hq
  rw [actual_W_range _ W hTau hW]
  apply preserves_matRange
  have hB := inv_commutes _ (planeProjection d i) (fixedHelperRoot_posDef hTau).isUnit
    (actualRoot_commutes_plane d p q hp.le hq.le i)
  have hP := P_commutes_planeProjection d i
  calc
    _ = (fixedHelperRoot (repeatedHelper N p q))⁻¹ *
        (planeProjection d i * whitenedProjection (repeatedHelper N p q) W) := by
      rw [← Matrix.mul_assoc, ← hB, Matrix.mul_assoc]
    _ = _ := by
      rw [← hP]
      simp only [Matrix.mul_assoc]

/-- The same constructed planes preserve F = (tau W)^perp. No independent
choice of planes for F or restricted comparison state is introduced. -/
theorem actual_F_plane_invariance {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (N : ℕ) (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hW : Wᴴ * W = 1) (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W)) (i : Fin N) :
    ∀ x, x ∈ matRange F → (planeProjection d i).toEuclideanLin x ∈ matRange F := by
  have hTau := repeatedHelper_posDef N hN p q hp hq
  rw [actual_F_range _ F W hTau hW hComp]
  apply preserves_matRange
  have hB := inv_commutes _ (planeProjection d i) (fixedHelperRoot_posDef hTau).isUnit
    (actualRoot_commutes_plane d p q hp.le hq.le i)
  have hP := P_commutes_planeProjection d i
  have hPc : planeProjection d i * (1 - whitenedProjection (repeatedHelper N p q) W) =
      (1 - whitenedProjection (repeatedHelper N p q) W) * planeProjection d i := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP]
  calc
    _ = (fixedHelperRoot (repeatedHelper N p q))⁻¹ *
        (planeProjection d i * (1 - whitenedProjection (repeatedHelper N p q) W)) := by
      rw [← Matrix.mul_assoc, ← hB, Matrix.mul_assoc]
    _ = _ := by
      rw [hPc]
      simp only [Matrix.mul_assoc]

end C149.HelperPlaneInvariance
