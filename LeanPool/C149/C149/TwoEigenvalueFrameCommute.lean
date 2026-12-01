/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order

/-!
# Commuting overlaps for full joined two-eigenvalue frames

Weighted completeness and the affine inverse of the helper give an
intertwining identity for the two actual overlap squares.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.TwoEigenvalueFrameCommute

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Ordinary Gram of a full joined pair of independently orthonormal frames. -/
def ordinaryGram (S : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks 1 S Sᴴ 1

/-- Weighted Gram of complementary tau-orthogonal frame ranges. -/
def weightedGram (H : Matrix I I ℂ) (L : Matrix J J ℂ) :
    Matrix (I ⊕ J) (I ⊕ J) ℂ := fromBlocks H 0 0 L

/-- The degree-two identity of an actual two-eigenvalue helper gives its
inverse as an affine polynomial. No spectral/commutation premise is used. -/
theorem inverse_affine_of_quadratic {k : Type*} [Fintype k] [DecidableEq k]
    (tau : Matrix k k ℂ) (s t : ℝ) (ht : t ≠ 0)
    (hpoly : tau * tau = s • tau - t • (1 : Matrix k k ℂ)) :
    tau⁻¹ = (s/t) • (1 : Matrix k k ℂ) - t⁻¹ • tau := by
  apply Matrix.inv_eq_right_inv
  calc
    tau * ((s/t) • (1 : Matrix k k ℂ) - t⁻¹ • tau) =
        (s/t) • tau - (t⁻¹*s) • tau + (t⁻¹*t) • (1 : Matrix k k ℂ) := by
      rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hpoly]
      simp only [smul_sub, smul_smul]
      abel
    _ = 1 := by simp [div_eq_mul_inv, ht, mul_comm]

/-- Units of the full weighted Gram give units of both actual diagonal
compressions, including zero-dimensional label blocks. -/
theorem weightedGram_units (H : Matrix I I ℂ) (L : Matrix J J ℂ)
    (h : IsUnit (weightedGram H L)) : IsUnit H ∧ IsUnit L := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hp : IsUnit (H.det * L.det) := by
    simpa [weightedGram, Matrix.det_fromBlocks_zero₂₁] using hd
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hp),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hp)⟩

/-- Exact inverse of the diagonal weighted Gram. -/
theorem weightedGram_inverse (H : Matrix I I ℂ) (L : Matrix J J ℂ)
    (hH : IsUnit H) (hL : IsUnit L) :
    (weightedGram H L)⁻¹ = weightedGram H⁻¹ L⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hHd := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hLd := (Matrix.isUnit_iff_isUnit_det _).mp hL
  simp [weightedGram, fromBlocks_multiply,
    Matrix.mul_nonsing_inv H hHd, Matrix.mul_nonsing_inv L hLd,
    Matrix.fromBlocks_one]

/-- Algebraic weighted completeness. `N` is the square joined frame after
ambient reindexing, and its unit hypothesis is the explicit full-complement
premise. This theorem does not infer fullness from partial orthogonality. -/
theorem weighted_inverse_completeness
    (tau N : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (H : Matrix I I ℂ) (L : Matrix J J ℂ)
    (hTau : IsUnit tau) (hN : IsUnit N)
    (hWeighted : Nᴴ * tau * N = weightedGram H L) :
    tau⁻¹ = N * weightedGram H⁻¹ L⁻¹ * Nᴴ := by
  have hNh : IsUnit Nᴴ := (Matrix.isUnit_conjTranspose N).mpr hN
  have hB : IsUnit (weightedGram H L) := hWeighted ▸ ((hNh.mul hTau).mul hN)
  obtain ⟨hH, hL⟩ := weightedGram_units H L hB
  have hNd := (Matrix.isUnit_iff_isUnit_det _).mp hN
  have hNhd := (Matrix.isUnit_iff_isUnit_det _).mp hNh
  symm
  calc
    N * weightedGram H⁻¹ L⁻¹ * Nᴴ = N * (Nᴴ * tau * N)⁻¹ * Nᴴ := by
      rw [hWeighted, weightedGram_inverse H L hH hL]
    _ = (N * N⁻¹) * tau⁻¹ * ((Nᴴ)⁻¹ * Nᴴ) := by
      simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
    _ = tau⁻¹ := by
      rw [Matrix.mul_nonsing_inv N hNd, Matrix.nonsing_inv_mul Nᴴ hNhd]
      simp

omit [DecidableEq I] [DecidableEq J] in
/-- The actual weighted compression blocks are Hermitian whenever tau is. -/
theorem weightedGram_hermitian
    (tau N : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (H : Matrix I I ℂ) (L : Matrix J J ℂ)
    (hTau : tau.IsHermitian)
    (hWeighted : Nᴴ * tau * N = weightedGram H L) :
    H.IsHermitian ∧ L.IsHermitian := by
  have hB : (weightedGram H L).IsHermitian := by
    rw [← hWeighted]
    exact Matrix.isHermitian_conjTranspose_mul_mul N hTau
  constructor
  · change Hᴴ = H
    have h := congrArg Matrix.toBlocks₁₁ hB.eq
    simpa [weightedGram, fromBlocks_conjTranspose] using h
  · change Lᴴ = L
    have h := congrArg Matrix.toBlocks₂₂ hB.eq
    simpa [weightedGram, fromBlocks_conjTranspose] using h

/-- Off-label inverse compression identity from a full joined frame.
This is the two-eigenvalue intertwining relation, not an assumed commutator. -/
theorem inverse_intertwining_of_joined_frame
    (tau N : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (H : Matrix I I ℂ) (L : Matrix J J ℂ) (S : Matrix I J ℂ)
    (s t : ℝ) (ht : t ≠ 0) (hTau : IsUnit tau) (hN : IsUnit N)
    (hOrdinary : Nᴴ * N = ordinaryGram S)
    (hWeighted : Nᴴ * tau * N = weightedGram H L)
    (hpoly : tau * tau = s • tau - t • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :
    H⁻¹ * S + S * L⁻¹ = (s/t) • S := by
  have hComplete := weighted_inverse_completeness tau N H L hTau hN hWeighted
  have hComp : Nᴴ * tau⁻¹ * N =
      ordinaryGram S * weightedGram H⁻¹ L⁻¹ * ordinaryGram S := by
    rw [hComplete]
    calc
      Nᴴ * (N * weightedGram H⁻¹ L⁻¹ * Nᴴ) * N =
          (Nᴴ * N) * weightedGram H⁻¹ L⁻¹ * (Nᴴ * N) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hOrdinary]
  have hAffine : Nᴴ * tau⁻¹ * N =
      (s/t) • ordinaryGram S - t⁻¹ • weightedGram H L := by
    rw [inverse_affine_of_quadratic tau s t ht hpoly]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    rw [hOrdinary, ← Matrix.mul_assoc, hWeighted]
  have hEq := hComp.symm.trans hAffine
  have hOff := congrArg Matrix.toBlocks₁₂ hEq
  ext i j
  have hi := congrFun (congrFun hOff i) j
  simpa [ordinaryGram, weightedGram, fromBlocks_multiply,
    Matrix.toBlocks₁₂, Matrix.submatrix, Complex.ofReal_div] using hi

/-- The Hermitian intertwining relation forces commutation with the actual
rectangular overlap square. No shared eigenbasis is an input. -/
theorem commute_overlap_of_inverse_intertwining
    (H : Matrix I I ℂ) (L : Matrix J J ℂ) (S : Matrix I J ℂ) (q : ℝ)
    (hH : H.IsHermitian) (hL : L.IsHermitian) (huH : IsUnit H)
    (hInt : H⁻¹ * S + S * L⁻¹ = q • S) :
    H * (S * Sᴴ) = (S * Sᴴ) * H := by
  let K : Matrix J J ℂ := q • (1 : Matrix J J ℂ) - L⁻¹
  have hK : K.IsHermitian := by
    dsimp [K]
    simp only [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_one, hL.inv.eq]
    simp
  have hRel : H⁻¹ * S = S * K := by
    dsimp [K]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    exact eq_sub_of_add_eq hInt
  have hAdj : Sᴴ * H⁻¹ = K * Sᴴ := by
    have h := congrArg Matrix.conjTranspose hRel
    simpa only [conjTranspose_mul, hH.inv.eq, hK.eq] using h
  have hComm : H⁻¹ * (S * Sᴴ) = (S * Sᴴ) * H⁻¹ := by
    calc
      H⁻¹ * (S * Sᴴ) = (H⁻¹ * S) * Sᴴ := by rw [Matrix.mul_assoc]
      _ = (S * K) * Sᴴ := by rw [hRel]
      _ = S * (K * Sᴴ) := by rw [Matrix.mul_assoc]
      _ = S * (Sᴴ * H⁻¹) := by rw [← hAdj]
      _ = (S * Sᴴ) * H⁻¹ := by rw [Matrix.mul_assoc]
  have hHd := (Matrix.isUnit_iff_isUnit_det _).mp huH
  calc
    H * (S * Sᴴ) = H * (S * Sᴴ) * (H⁻¹ * H) := by
      rw [Matrix.nonsing_inv_mul H hHd, Matrix.mul_one]
    _ = H * ((S * Sᴴ) * H⁻¹) * H := by simp only [Matrix.mul_assoc]
    _ = H * (H⁻¹ * (S * Sᴴ)) * H := by rw [hComm]
    _ = (H * H⁻¹) * (S * Sᴴ) * H := by simp only [Matrix.mul_assoc]
    _ = (S * Sᴴ) * H := by
      rw [Matrix.mul_nonsing_inv H hHd, Matrix.one_mul]

/-- Joined-frame version of the source's commuting-overlap step. The full
weighted-complement premise is precisely `IsUnit N`; positivity and geometric
complementarity must supply it in the source-level wrapper. Both label index
types may be empty. -/
theorem commuting_overlaps_of_joined_frame
    (tau N : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (H : Matrix I I ℂ) (L : Matrix J J ℂ) (S : Matrix I J ℂ)
    (s t : ℝ) (ht : t ≠ 0) (hTau : tau.IsHermitian)
    (huTau : IsUnit tau) (hN : IsUnit N)
    (hOrdinary : Nᴴ * N = ordinaryGram S)
    (hWeighted : Nᴴ * tau * N = weightedGram H L)
    (hpoly : tau * tau = s • tau - t • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :
    H * (S * Sᴴ) = (S * Sᴴ) * H ∧
      L * (Sᴴ * S) = (Sᴴ * S) * L := by
  have hInt := inverse_intertwining_of_joined_frame tau N H L S s t ht
    huTau hN hOrdinary hWeighted hpoly
  obtain ⟨hH, hL⟩ := weightedGram_hermitian tau N H L hTau hWeighted
  have hNh : IsUnit Nᴴ := (Matrix.isUnit_conjTranspose N).mpr hN
  have hB : IsUnit (weightedGram H L) := hWeighted ▸ ((hNh.mul huTau).mul hN)
  obtain ⟨huH, huL⟩ := weightedGram_units H L hB
  constructor
  · exact commute_overlap_of_inverse_intertwining H L S (s/t) hH hL huH hInt
  · have hAdj : L⁻¹ * Sᴴ + Sᴴ * H⁻¹ = (s/t) • Sᴴ := by
      have h := congrArg Matrix.conjTranspose hInt
      simpa [conjTranspose_add, conjTranspose_mul, hH.inv.eq, hL.inv.eq,
        add_comm] using h
    simpa only [conjTranspose_conjTranspose] using
      commute_overlap_of_inverse_intertwining L H Sᴴ (s/t) hL hH huL hAdj

/-- Positive two-eigenvalue specialization with the source parameters.
The actual geometric fullness bridge remains the explicit unit premise on N. -/
theorem commuting_overlaps_of_positive_two_eigenvalue_joined_frame
    (tau N : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (H : Matrix I I ℂ) (L : Matrix J J ℂ) (S : Matrix I J ℂ)
    (m M : ℝ) (hm : 0 < m) (hmM : m < M)
    (hTau : tau.PosDef) (hN : IsUnit N)
    (hOrdinary : Nᴴ * N = ordinaryGram S)
    (hWeighted : Nᴴ * tau * N = weightedGram H L)
    (hpoly : tau * tau = (M + m) • tau - (M * m) •
      (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :
    H * (S * Sᴴ) = (S * Sᴴ) * H ∧
      L * (Sᴴ * S) = (Sᴴ * S) * L := by
  exact commuting_overlaps_of_joined_frame tau N H L S (M + m) (M * m)
    (mul_ne_zero (ne_of_gt (lt_trans hm hmM)) (ne_of_gt hm))
    hTau.isHermitian hTau.isUnit hN hOrdinary hWeighted hpoly

end C149.TwoEigenvalueFrameCommute
