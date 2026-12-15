/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.TwoEigenvalueFrameCommute

/-!
# Geometric wrappers for two-eigenvalue helpers

A full weighted complement supplies the joined frame and commuting overlaps.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.TwoEigenvalueGeometricWrapper
open C149.TwoEigenvalueFrameCommute

variable {k I J l : Type*} [Fintype k] [Fintype I] [Fintype J] [Fintype l]
  [DecidableEq k] [DecidableEq I] [DecidableEq J] [DecidableEq l]

/-- The actual Euclidean source condition F=(tau W)perp, expressed using
ranges of the supplied orthonormal complex frames. -/
def FullWeightedComplement (tau : Matrix k k ℂ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ) : Prop :=
  LinearMap.range F.toEuclideanLin = (LinearMap.range (tau * W).toEuclideanLin)ᗮ

omit [DecidableEq k] in
/-- A left matrix inverse gives an injective Euclidean linear map. -/
theorem euclidean_injective_of_left_inverse
    (A : Matrix k I ℂ) (B : Matrix I k ℂ) (h : B * A = 1) :
    Function.Injective A.toEuclideanLin := by
  classical
  intro x y hxy
  have hh := congrArg B.toEuclideanLin hxy
  have hc : B.toEuclideanLin ∘ₗ A.toEuclideanLin = LinearMap.id := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      Matrix.toLpLin_one] using congrArg Matrix.toEuclideanLin h
  simpa only [← LinearMap.comp_apply, hc, LinearMap.id_apply] using hh

omit [DecidableEq k] in
/-- The actual full complement implies the frame dimension equality;
there is no assumed card/rank equality and no nonempty label premise. -/
theorem complement_cardinality
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement tau F W) :
    Fintype.card (I ⊕ J) = Fintype.card k := by
  classical
  have hFinj := euclidean_injective_of_left_inverse F Fᴴ hF
  have hWinj := euclidean_injective_of_left_inverse W Wᴴ hW
  have htd := (Matrix.isUnit_iff_isUnit_det _).mp hTau.isUnit
  have hTinj := euclidean_injective_of_left_inverse tau tau⁻¹
    (Matrix.nonsing_inv_mul tau htd)
  have hTWinj : Function.Injective (tau * W).toEuclideanLin := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.coe_comp, Function.comp_def] using hTinj.comp hWinj
  have hf : Module.finrank ℂ (LinearMap.range F.toEuclideanLin) = Fintype.card I := by
    simpa using LinearMap.finrank_range_of_inj hFinj
  have hw : Module.finrank ℂ (LinearMap.range (tau * W).toEuclideanLin) =
      Fintype.card J := by
    simpa using LinearMap.finrank_range_of_inj hTWinj
  have hdim := (LinearMap.range (tau * W).toEuclideanLin).finrank_add_finrank_orthogonal
  dsimp [FullWeightedComplement] at hComp
  rw [← hComp, hf, hw] at hdim
  simpa [Fintype.card_sum, add_comm] using hdim

omit [DecidableEq k] in
/-- The geometric complement gives the actual weighted off-label equation. -/
theorem weighted_orthogonality_of_complement
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hComp : FullWeightedComplement tau F W) : Fᴴ * tau * W = 0 := by
  classical
  have hzero : (tau * W)ᴴ * F = 0 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hx : F.toEuclideanLin x ∈ (LinearMap.range (tau * W).toEuclideanLin)ᗮ := by
      rw [← hComp]
      exact LinearMap.mem_range_self F.toEuclideanLin x
    rw [LinearMap.orthogonal_range] at hx
    have hx0 := LinearMap.mem_ker.mp hx
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.comp_apply, map_zero, LinearMap.zero_apply] using hx0
  have hh := congrArg Matrix.conjTranspose hzero
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_zero, Matrix.mul_assoc] using hh

/-- Concatenation of the actual frame columns; either label may be empty. -/
def joinedFrame (F : Matrix k I ℂ) (W : Matrix k J ℂ) : Matrix k (I ⊕ J) ℂ :=
  fun i => Sum.elim (F i) (W i)

omit [Fintype I] [Fintype J] [DecidableEq k] [DecidableEq I] [DecidableEq J] in
theorem joinedFrame_crossGram
    (F₀ F₁ : Matrix k I ℂ) (W₀ W₁ : Matrix k J ℂ) :
    (joinedFrame F₀ W₀)ᴴ * joinedFrame F₁ W₁ =
      fromBlocks (F₀ᴴ * F₁) (F₀ᴴ * W₁) (W₀ᴴ * F₁) (W₀ᴴ * W₁) := by
  ext i j
  cases i <;> cases j <;> simp [joinedFrame, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype I] [Fintype J] [DecidableEq k] [DecidableEq I] [DecidableEq J] in
theorem mul_joinedFrame (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ) :
    tau * joinedFrame F W = joinedFrame (tau * F) (tau * W) := by
  ext i j
  cases j <;> simp [joinedFrame, Matrix.mul_apply]

omit [DecidableEq k] in
theorem frame_mulVec_injective (F : Matrix k I ℂ) (hF : Fᴴ * F = 1) :
    Function.Injective F.mulVec := by
  intro x y h
  have hh := congrArg (fun v => Fᴴ *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, hF, Matrix.one_mulVec] using hh

omit [Fintype I] [Fintype J] [DecidableEq k] [DecidableEq I] [DecidableEq J] [DecidableEq l] in
theorem gram_reindex_rows (A : Matrix k I ℂ) (B : Matrix k J ℂ) (e : l ≃ k) :
    (A.submatrix e id)ᴴ * B.submatrix e id = Aᴴ * B := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

omit [Fintype I] [Fintype J] [DecidableEq k] [DecidableEq I] [DecidableEq J] [DecidableEq l] in
theorem weighted_gram_reindex_rows (tau : Matrix k k ℂ)
    (A : Matrix k I ℂ) (B : Matrix k J ℂ) (e : l ≃ k) :
    (A.submatrix e id)ᴴ * tau.submatrix e e * B.submatrix e id = Aᴴ * tau * B := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  rfl

omit [DecidableEq k] in
/-- The square joined frame is actually invertible. The equivalence e is
supplied by complement_cardinality; no commutator, completeness identity or
joined-frame invertibility is a premise. -/
theorem joinedFrame_isUnit_of_complement
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hTau : tau.PosDef) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement tau F W) (e : (I ⊕ J) ≃ k) :
    IsUnit (joinedFrame (F.submatrix e id) (W.submatrix e id)) := by
  let Fr := F.submatrix e id
  let Wr := W.submatrix e id
  let Tr := tau.submatrix e e
  let N := joinedFrame Fr Wr
  let H := Fᴴ * tau * F
  let L := Wᴴ * tau * W
  have hCross := weighted_orthogonality_of_complement tau F W hComp
  have hReverse : Wᴴ * tau * F = 0 := by
    have hh := congrArg Matrix.conjTranspose hCross
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose,
      hTau.isHermitian.eq, conjTranspose_zero, Matrix.mul_assoc] using hh
  have hWeight : Nᴴ * Tr * N = weightedGram H L := by
    calc
      Nᴴ * Tr * N =
          (joinedFrame Fr Wr)ᴴ * joinedFrame (Tr * Fr) (Tr * Wr) := by
        rw [Matrix.mul_assoc, mul_joinedFrame]
      _ = _ := by
        rw [joinedFrame_crossGram]
        simp only [Fr, Wr, Tr, ← Matrix.mul_assoc, weighted_gram_reindex_rows,
          hCross, hReverse, weightedGram, H, L]
  have hH : IsUnit H :=
    (hTau.conjTranspose_mul_mul_same (frame_mulVec_injective F hF)).isUnit
  have hL : IsUnit L :=
    (hTau.conjTranspose_mul_mul_same (frame_mulVec_injective W hW)).isUnit
  have hD : IsUnit (weightedGram H L) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have hh := ((Matrix.isUnit_iff_isUnit_det _).mp hH).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hL)
    simpa [weightedGram, Matrix.det_fromBlocks_zero₂₁] using hh
  have hFull : IsUnit (Nᴴ * Tr * N) := hWeight.symm ▸ hD
  exact isUnit_of_mul_isUnit_right hFull

/-- A two-eigenvalue polynomial survives the necessary ambient reindexing. -/
theorem quadratic_reindex (tau : Matrix k k ℂ) (s t : ℝ)
    (hpoly : tau * tau = s • tau - t • (1 : Matrix k k ℂ)) (e : l ≃ k) :
    tau.submatrix e e * tau.submatrix e e =
      s • tau.submatrix e e - t • (1 : Matrix l l ℂ) := by
  rw [Matrix.submatrix_mul_equiv, hpoly]
  ext i j
  simp [Matrix.submatrix, Matrix.one_apply]

/-- Source-level full-complement wrapper: an actual weighted complement
provides an equivalence, a unit joined frame, and both overlap commutators. -/
theorem commuting_overlaps_of_actual_complement
    (tau : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m M : ℝ) (hm : 0 < m) (hmM : m < M)
    (hTau : tau.PosDef) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement tau F W)
    (hpoly : tau * tau = (M + m) • tau - (M * m) • (1 : Matrix k k ℂ)) :
    ∃ e : (I ⊕ J) ≃ k,
      IsUnit (joinedFrame (F.submatrix e id) (W.submatrix e id)) ∧
      (Fᴴ*tau*F) * ((Fᴴ*W) * (Fᴴ*W)ᴴ) =
        ((Fᴴ*W) * (Fᴴ*W)ᴴ) * (Fᴴ*tau*F) ∧
      (Wᴴ*tau*W) * ((Fᴴ*W)ᴴ * (Fᴴ*W)) =
        ((Fᴴ*W)ᴴ * (Fᴴ*W)) * (Wᴴ*tau*W) := by
  let e : (I ⊕ J) ≃ k := Fintype.equivOfCardEq
    (complement_cardinality tau F W hTau hF hW hComp)
  have hN := joinedFrame_isUnit_of_complement tau F W hTau hF hW hComp e
  refine ⟨e, hN, ?_⟩
  let Fr := F.submatrix e id
  let Wr := W.submatrix e id
  let Tr := tau.submatrix e e
  let N := joinedFrame Fr Wr
  let H := Fᴴ * tau * F
  let L := Wᴴ * tau * W
  let S := Fᴴ * W
  have hOrd : Nᴴ * N = ordinaryGram S := by
    rw [joinedFrame_crossGram]
    simp only [Fr, Wr, gram_reindex_rows, hF, hW, ordinaryGram, S,
      Matrix.conjTranspose_mul, conjTranspose_conjTranspose]
  have hCross := weighted_orthogonality_of_complement tau F W hComp
  have hReverse : Wᴴ * tau * F = 0 := by
    have hh := congrArg Matrix.conjTranspose hCross
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose,
      hTau.isHermitian.eq, conjTranspose_zero, Matrix.mul_assoc] using hh
  have hWeight : Nᴴ * Tr * N = weightedGram H L := by
    calc
      Nᴴ * Tr * N =
          (joinedFrame Fr Wr)ᴴ * joinedFrame (Tr * Fr) (Tr * Wr) := by
        rw [Matrix.mul_assoc, mul_joinedFrame]
      _ = _ := by
        rw [joinedFrame_crossGram]
        simp only [Fr, Wr, Tr, ← Matrix.mul_assoc, weighted_gram_reindex_rows,
          hCross, hReverse, weightedGram, H, L]
  exact commuting_overlaps_of_positive_two_eigenvalue_joined_frame
    Tr N H L S m M hm hmM (hTau.submatrix e.injective) hN hOrd hWeight
    (quadratic_reindex tau (M + m) (M * m) hpoly e)

/-- The actual fixed repeated-spectrum helper: p/N on N high directions,
q/N on N low directions, with no additional flag or variable weight. -/
def repeatedHelper (N : ℕ) (p q : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  diagonal (Sum.elim (fun _ => ((p/(N:ℝ) : ℝ) : ℂ))
    (fun _ => ((q/(N:ℝ) : ℝ) : ℂ)))

/-- Direct diagonal calculation of the physical helper's exact polynomial. -/
theorem repeatedHelper_quadratic (N : ℕ) (p q : ℝ) :
    repeatedHelper N p q * repeatedHelper N p q =
      (p/(N:ℝ)+q/(N:ℝ)) • repeatedHelper N p q -
      ((p/(N:ℝ))*(q/(N:ℝ))) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    cases i <;> simp [repeatedHelper, Matrix.smul_apply, Complex.real_smul] <;> ring
  · simp [repeatedHelper, hij]

theorem repeatedHelper_posDef (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) : (repeatedHelper N p q).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  cases i
  · exact Complex.zero_lt_real.mpr (div_pos hp hNp)
  · exact Complex.zero_lt_real.mpr (div_pos hq hNp)

/-- Repeated-spectrum physical specialization. The full complement is actual;
no polynomial or joined-frame invertibility is left as a premise. -/
theorem repeatedHelper_commuting_overlaps
    (N : ℕ) (hN : 0 < N) (p q : ℝ) (hq : 0 < q) (hqp : q < p)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W) :
    ∃ e : (I ⊕ J) ≃ (Fin N ⊕ Fin N),
      IsUnit (joinedFrame (F.submatrix e id) (W.submatrix e id)) ∧
      (Fᴴ*repeatedHelper N p q*F) * ((Fᴴ*W) * (Fᴴ*W)ᴴ) =
        ((Fᴴ*W) * (Fᴴ*W)ᴴ) * (Fᴴ*repeatedHelper N p q*F) ∧
      (Wᴴ*repeatedHelper N p q*W) * ((Fᴴ*W)ᴴ * (Fᴴ*W)) =
        ((Fᴴ*W)ᴴ * (Fᴴ*W)) * (Wᴴ*repeatedHelper N p q*W) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  exact commuting_overlaps_of_actual_complement (repeatedHelper N p q) F W
    (q/(N:ℝ)) (p/(N:ℝ)) (div_pos hq hNp) ((div_lt_div_iff_of_pos_right hNp).mpr hqp)
    (repeatedHelper_posDef N hN p q (lt_trans hq hqp) hq) hF hW hComp
    (repeatedHelper_quadratic N p q)


end C149.TwoEigenvalueGeometricWrapper
