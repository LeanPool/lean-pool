/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ThresholdMass
public import LeanPool.C149.C149.TwoEigenvalueGeometricWrapper

/-!
# Helper-plane whitening

Construct the projection of a whitened helper frame and recover the original
frame ranges and rank.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.HelperPlaneWhitening
open C149.ThresholdMass C149.PhysicalHS C149.TwoEigenvalueGeometricWrapper

variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]

/-- Range of the Euclidean linear map represented by the matrix. -/
def matRange (A : Matrix k I ℂ) := LinearMap.range A.toEuclideanLin

omit [Fintype k] [DecidableEq k] in
theorem range_mul_le (A : Matrix k I ℂ) (D : Matrix I J ℂ) :
    matRange (A * D) ≤ matRange A := by
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨D.toEuclideanLin y, ?_⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

omit [Fintype k] [DecidableEq k] in
theorem range_eq_of_factors (A : Matrix k I ℂ) (D : Matrix k J ℂ)
    (E : Matrix I J ℂ) (T : Matrix J I ℂ) (hD : A * E = D) (hA : D * T = A) :
    matRange A = matRange D := by
  apply le_antisymm
  · rw [← hA]; exact range_mul_le D T
  · rw [← hD]; exact range_mul_le A E

/-- Actual square-root whitening projection, with no projection supplied as a premise. -/
def whitenedProjection (tau : Matrix k k ℂ) (W : Matrix k J ℂ) : Matrix k k ℂ :=
  rangeProjection (fixedHelperRoot tau * W)

omit [Fintype J] in
theorem whitenedGram_posDef [Finite J] (tau : Matrix k k ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hW : Wᴴ * W = 1) :
    ((fixedHelperRoot tau * W)ᴴ * (fixedHelperRoot tau * W)).PosDef := by
  let := Fintype.ofFinite J
  have hi := frame_mulVec_injective W hW
  have hh := hTau.conjTranspose_mul_mul_same hi
  have he : (fixedHelperRoot tau * W)ᴴ * (fixedHelperRoot tau * W) = Wᴴ * tau * W := by
    calc
      _ = Wᴴ * ((fixedHelperRoot tau)ᴴ * fixedHelperRoot tau) * W := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [fixedHelperRoot_gram hTau]
  rw [he]
  exact hh

theorem whitenedProjection_orthogonal (tau : Matrix k k ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hW : Wᴴ * W = 1) :
    (whitenedProjection tau W).IsHermitian ∧
      whitenedProjection tau W * whitenedProjection tau W = whitenedProjection tau W :=
  ⟨rangeProjection_hermitian _,
    rangeProjection_idempotent _ (whitenedGram_posDef tau W hTau hW).isUnit⟩

theorem whitenedProjection_on_frame (tau : Matrix k k ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hW : Wᴴ * W = 1) :
    whitenedProjection tau W * (fixedHelperRoot tau * W) = fixedHelperRoot tau * W := by
  have h := rangeProjection_contains (fixedHelperRoot tau * W)
    (whitenedGram_posDef tau W hTau hW).isUnit
  change (1 - whitenedProjection tau W) * (fixedHelperRoot tau * W) = 0 at h
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  exact h.symm

/-- Genuine original-W range recovery, rather than equality of cardinalities. -/
theorem actual_W_range (tau : Matrix k k ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hW : Wᴴ * W = 1) :
    matRange W = matRange ((fixedHelperRoot tau)⁻¹ * whitenedProjection tau W) := by
  let B := fixedHelperRoot tau
  let A := B * W
  let G := Aᴴ * A
  have hB := (Matrix.isUnit_iff_isUnit_det _).mp (fixedHelperRoot_posDef hTau).isUnit
  have hBW : B⁻¹ * (B * W) = W := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
  apply range_eq_of_factors W (B⁻¹ * whitenedProjection tau W)
    (G⁻¹ * Aᴴ) A
  · dsimp only [whitenedProjection, rangeProjection]
    change W * (G⁻¹ * Aᴴ) = B⁻¹ * (A * G⁻¹ * Aᴴ)
    calc
      _ = (B⁻¹ * A) * (G⁻¹ * Aᴴ) := by rw [hBW]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, whitenedProjection_on_frame tau W hTau hW]
    exact hBW

theorem whitenedProjection_F_zero (tau : Matrix k k ℂ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hComp : FullWeightedComplement tau F W) :
    whitenedProjection tau W * (fixedHelperRoot tau * F) = 0 := by
  have hCross := weighted_orthogonality_of_complement tau F W hComp
  have hReverse : Wᴴ * tau * F = 0 := by
    have h := congrArg Matrix.conjTranspose hCross
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hTau.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using h
  have hinner : (fixedHelperRoot tau * W)ᴴ * (fixedHelperRoot tau * F) = 0 := by
    calc
      _ = Wᴴ * ((fixedHelperRoot tau)ᴴ * fixedHelperRoot tau) * F := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [fixedHelperRoot_gram hTau, hReverse]
  dsimp only [whitenedProjection, rangeProjection]
  rw [Matrix.mul_assoc, hinner, Matrix.mul_zero]

/-- Genuine full weighted-complement range recovery. Either frame may be empty. -/
theorem actual_F_range (tau : Matrix k k ℂ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement tau F W) :
    matRange F = matRange ((fixedHelperRoot tau)⁻¹ * (1 - whitenedProjection tau W)) := by
  let B := fixedHelperRoot tau
  let P := whitenedProjection tau W
  have hB := (Matrix.isUnit_iff_isUnit_det _).mp (fixedHelperRoot_posDef hTau).isUnit
  have hBleft : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have hBright : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hBherm : Bᴴ = B := (fixedHelperRoot_posDef hTau).isHermitian.eq
  have hPherm : Pᴴ = P := (whitenedProjection_orthogonal tau W hTau hW).1.eq
  have hBF : P * (B * F) = 0 := whitenedProjection_F_zero tau F W hTau hComp
  have hPF : B⁻¹ * (1 - P) * (B * F) = F := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hBF, sub_zero,
      ← Matrix.mul_assoc, hBleft, Matrix.one_mul]
  have hPA : (1 - P) * (B * W) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, whitenedProjection_on_frame tau W hTau hW, sub_self]
  have hstar : (B * W)ᴴ * (1 - P) = 0 := by
    have h := congrArg Matrix.conjTranspose hPA
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hPherm,
      Matrix.conjTranspose_zero] using h
  have horth : (tau * W)ᴴ * (B⁻¹ * (1 - P)) = 0 := by
    have hBB : B * B = tau := by
      simpa only [(fixedHelperRoot_posDef hTau).isHermitian.eq] using fixedHelperRoot_gram hTau
    calc
      _ = Wᴴ * B * (B * B⁻¹) * (1 - P) := by
        rw [← hBB]
        simp only [Matrix.conjTranspose_mul, hBherm, Matrix.mul_assoc]
      _ = 0 := by
        rw [hBright, Matrix.mul_one]
        simpa only [Matrix.conjTranspose_mul, hBherm, Matrix.mul_assoc] using hstar
  apply le_antisymm
  · rw [← hPF]; exact range_mul_le _ _
  · intro x hx
    change x ∈ LinearMap.range F.toEuclideanLin
    rw [hComp]
    rw [LinearMap.orthogonal_range]
    apply LinearMap.mem_ker.mpr
    obtain ⟨y, rfl⟩ := hx
    have hzero := congrArg Matrix.toEuclideanLin horth
    have hh := congrArg (fun f => f y) hzero
    simpa only [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      map_zero, LinearMap.zero_apply] using hh

omit [DecidableEq k] in
theorem frame_rank (W : Matrix k J ℂ) (hW : Wᴴ * W = 1) : W.rank = Fintype.card J := by
  apply Nat.le_antisymm W.rank_le_card_width
  have hh := Matrix.rank_mul_le_right Wᴴ W
  rwa [hW, Matrix.rank_one] at hh

/-- Actual whitened projection rank is exactly the original W rank. -/
theorem whitenedProjection_trace_rank (tau : Matrix k k ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hW : Wᴴ * W = 1) :
    C003B.BlockGap.rTr (whitenedProjection tau W) = (W.rank : ℝ) := by
  rw [frame_rank W hW]
  have hG := (Matrix.isUnit_iff_isUnit_det _).mp (whitenedGram_posDef tau W hTau hW).isUnit
  have h := rangeProjection_trace (fixedHelperRoot tau * W) (1 : Matrix k k ℂ)
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.nonsing_inv_mul,
    Matrix.mul_nonsing_inv _ hG, whitenedProjection, C003B.BlockGap.rTr, Matrix.trace_one,
    Complex.natCast_re] using h

end C149.HelperPlaneWhitening
