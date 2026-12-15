/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ModularHSAdjointJoinDraft
public import LeanPool.CyclicCompressionKMS.C126VecTwoSidedProbe
public import LeanPool.CyclicCompressionKMS.C126ModularHSSupermatrixPosDefDraft

/-!
C126 / 017a: literal rectangular modular representation join.

This module connects the actual coordinate matrices to the accepted
Hilbert--Schmidt pairing and faithful binary algebra. It contains no CFC log,
relative entropy, conditional mixing, SSA, AFW, or Eq. (22) conclusion.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Matrix Kronecker
open Matrix C126ModularHSCertificatesDraft
open C126ModularHSBinaryCertificateJoinDraft C126ModularHSAdjointJoinDraft

namespace C126ModularHSSupermatrixJoinDraft

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The row and column index type for a vectorized matrix. -/
abbrev Coord (N : Type*) := N × N
/-- The block label paired with a vectorized-matrix coordinate. -/
abbrev BlockCoord (N : Type*) := Fin 2 × Coord N

/-- The matrix representing multiplication on the left by `S` and on the right by `B`. -/
abbrev twoSided (S B : Matrix N N ℂ) : Matrix (Coord N) (Coord N) ℂ :=
  C126VecTwoSidedProbe.twoSided S B

/-- The matrix representing the relative modular action by `S` on the left and the inverse of `R` on
the right. -/
abbrev modular (S R : Matrix N N ℂ) : Matrix (Coord N) (Coord N) ℂ :=
  twoSided S R⁻¹

/-- The vector formed by stacking the vectorizations of the two blocks. -/
def stackedVec (U : Fin 2 → Matrix N N ℂ) : BlockCoord N → ℂ :=
  fun p => Matrix.vec (U p.1) p.2

/-- Literal rectangular coefficient for `T ↦ (w_i T F Pi_i)_i`.
Rows are `(i,(b,a))`; columns are `(d,c)`. -/
def mixMatrix (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ) :
    Matrix (BlockCoord N) (Coord N) ℂ :=
  fun p q => (w p.1 : ℂ) * (F * Pi p.1) q.1 p.2.1 *
    (if p.2.2 = q.2 then 1 else 0)

/-- Reuse the literal block matrix from the independent PosDef interface. -/
abbrev blockModularMatrix (Si Ri : Fin 2 → Matrix N N ℂ) :
    Matrix (BlockCoord N) (BlockCoord N) ℂ :=
  C126ModularHSSupermatrixPosDefDraft.blockModularMatrix Si Ri

/-- Each slice of the rectangular matrix is the corresponding right-action
Kronecker matrix, multiplied by its real weight. -/
theorem mixMatrix_slice_mulVec
    (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ) (x : Coord N → ℂ)
    (i : Fin 2) (p : Coord N) :
    (mixMatrix w F Pi *ᵥ x) (i, p) =
      (w i : ℂ) * (twoSided 1 (F * Pi i) *ᵥ x) p := by
  simp only [Matrix.mulVec, dotProduct, mixMatrix, twoSided,
    C126VecTwoSidedProbe.twoSided, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [mul_assoc]

/-- Exact action of the literal rectangular matrix on column vectorization. -/
theorem mixMatrix_mulVec
    (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ) (T : Matrix N N ℂ) :
    mixMatrix w F Pi *ᵥ Matrix.vec T = stackedVec (mixV w F Pi T) := by
  funext p
  rcases p with ⟨i, p⟩
  rw [mixMatrix_slice_mulVec]
  rw [C126VecTwoSidedProbe.vec_two_sided]
  simp only [Matrix.one_mul, stackedVec, mixV, Matrix.vec, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

/-- The literal conjugate transpose has right order `Pi_i * F`.
No commutation of the two Hermitian factors is assumed. -/
theorem mixMatrix_conjTranspose_coefficient
    (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ)
    (hF : Fᴴ = F) (hPi : ∀ i, (Pi i)ᴴ = Pi i)
    (i : Fin 2) (a b c d : N) :
    (mixMatrix w F Pi)ᴴ (d, c) (i, (b, a)) =
      (w i : ℂ) * (Pi i * F) b d * (if c = a then 1 else 0) := by
  have hmul : (F * Pi i)ᴴ = Pi i * F := by
    rw [Matrix.conjTranspose_mul, hPi i, hF]
  have hentry : star ((F * Pi i) d b) = (Pi i * F) b d :=
    congrFun (congrFun hmul b) d
  by_cases hac : a = c
  · subst c
    simp [Matrix.conjTranspose_apply, mixMatrix, hentry]
  · simp [Matrix.conjTranspose_apply, mixMatrix, hac, Ne.symm hac]

omit [DecidableEq N] in
/-- Vectorized block HS pairing is exactly the sum of matrix trace pairings. -/
theorem stackedVec_hs_pairing (T U : Fin 2 → Matrix N N ℂ) :
    star (stackedVec T) ⬝ᵥ stackedVec U =
      ∑ i, Matrix.trace ((T i)ᴴ * U i) := by
  change (∑ p : Fin 2 × Coord N,
    star (Matrix.vec (T p.1) p.2) * Matrix.vec (U p.1) p.2) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Matrix.star_vec_dotProduct_vec (T i) (U i)

omit [DecidableEq N] in
/-- Column vectorizations test every vector in these finite coordinates. -/
private theorem eq_of_vec_hs_pairing
    (x y : Coord N → ℂ)
    (h : ∀ T : Matrix N N ℂ,
      star (Matrix.vec T) ⬝ᵥ x = star (Matrix.vec T) ⬝ᵥ y) : x = y := by
  apply dotProduct_eq_iff.mp
  intro z
  obtain ⟨T, hT⟩ := Matrix.vec_bijective.surjective (star z)
  have hh := h T
  rw [hT, star_star] at hh
  simpa only [dotProduct_comm] using hh

/-- The actual matrix conjugate transpose realizes canonical72's accepted
HS-adjoint map. This uses the accepted pairing, not a new adjoint assumption. -/
theorem mixMatrix_conjTranspose_mulVec
    (w : Fin 2 → ℝ) (F : Matrix N N ℂ)
    (Pi : Fin 2 → Matrix N N ℂ)
    (hF : Fᴴ = F) (hPi : ∀ i, (Pi i)ᴴ = Pi i)
    (U : Fin 2 → Matrix N N ℂ) :
    (mixMatrix w F Pi)ᴴ *ᵥ stackedVec U =
      Matrix.vec (mixVstar w F Pi U) := by
  apply eq_of_vec_hs_pairing
  intro T
  calc
    star (Matrix.vec T) ⬝ᵥ ((mixMatrix w F Pi)ᴴ *ᵥ stackedVec U) =
        star (mixMatrix w F Pi *ᵥ Matrix.vec T) ⬝ᵥ stackedVec U := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    _ = ∑ i, Matrix.trace ((mixV w F Pi T i)ᴴ * U i) := by
      rw [mixMatrix_mulVec, stackedVec_hs_pairing]
    _ = Matrix.trace (Tᴴ * mixVstar w F Pi U) :=
      binary_mixVstar_hs_pairing w F Pi hF hPi T U
    _ = star (Matrix.vec T) ⬝ᵥ Matrix.vec (mixVstar w F Pi U) :=
      (Matrix.star_vec_dotProduct_vec T (mixVstar w F Pi U)).symm

/-- Exact action of the literal two-block modular matrix. -/
theorem blockModularMatrix_mulVec
    (Si Ri : Fin 2 → Matrix N N ℂ)
    (U : Fin 2 → Matrix N N ℂ) :
    blockModularMatrix Si Ri *ᵥ stackedVec U =
      stackedVec (blockModular Si Ri U) := by
  funext p
  rcases p with ⟨i, p⟩
  change (C126ModularHSSupermatrixPosDefDraft.twoBlock
    (fun j => twoSided (Si j) (Ri j)⁻¹) *ᵥ stackedVec U) (i, p) = _
  rw [C126ModularHSSupermatrixPosDefDraft.twoBlock_mulVec]
  change (twoSided (Si i) (Ri i)⁻¹ *ᵥ Matrix.vec (U i)) p = _
  rw [C126VecTwoSidedProbe.vec_two_sided]
  rfl

/-- Positive weights and strict positive-definite `Ri` discharge every
certificate needed for exact rectangular isometry and modular compression.
The family `Si` is arbitrary here, so no commutation premise is introduced. -/
theorem faithful_matrix_isometry_and_compression
    (q : Fin 2 → ℝ) (Ri Si : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i) (hRi : ∀ i, (Ri i).PosDef) :
    let V := mixMatrix (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri)
    Vᴴ * V = 1 ∧
      Vᴴ * blockModularMatrix Si Ri * V =
        modular (weighted q Si) (weighted q Ri) := by
  dsimp only
  obtain ⟨hPi, hF⟩ := faithful_roots_hermitian q Ri
  obtain ⟨hiso, _, hcomp⟩ := faithful_binary_right_algebra q Ri Si hq hRi
  constructor
  · apply Matrix.ext_iff_mulVec.mpr
    intro x
    obtain ⟨T, rfl⟩ := Matrix.vec_bijective.surjective x
    rw [← Matrix.mulVec_mulVec, mixMatrix_mulVec,
      mixMatrix_conjTranspose_mulVec _ _ _ hF hPi, hiso T, Matrix.one_mulVec]
  · apply Matrix.ext_iff_mulVec.mpr
    intro x
    obtain ⟨T, rfl⟩ := Matrix.vec_bijective.surjective x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      mixMatrix_mulVec, blockModularMatrix_mulVec,
      mixMatrix_conjTranspose_mulVec _ _ _ hF hPi, hcomp T]
    exact (C126VecTwoSidedProbe.vec_two_sided
      (weighted q Si) (weighted q Ri)⁻¹ T).symm

/-- On the mean-root vector the rectangular matrix produces the weighted
block-root vectors appearing in the intended modular argument. -/
theorem faithful_matrix_root_vector
    (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i) (hRi : ∀ i, (Ri i).PosDef) :
    mixMatrix (rootWeight q) (inverseRootMean q Ri) (rootBlock Ri) *ᵥ
        Matrix.vec (rootMean q Ri) =
      stackedVec (fun i => (rootWeight q i : ℂ) • rootBlock Ri i) := by
  rw [mixMatrix_mulVec]
  exact congrArg stackedVec (faithful_binary_right_algebra q Ri Ri hq hRi).2.1

end C126ModularHSSupermatrixJoinDraft
