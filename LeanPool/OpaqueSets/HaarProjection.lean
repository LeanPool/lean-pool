/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.HaarFrame
public import LeanPool.OpaqueSets.ConeBoundary

/-! Projection of a diagonal ellipsoid onto the orthogonal complement of a
sampled two-plane. The volume estimate includes singular complementary minors. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric
open scoped BigOperators Matrix

/-- Orthogonal matrices have complementary principal minors of equal absolute
value. Multiplying a block triangular completion by the transpose proves the
identity even when either principal block is singular. -/
theorem complementary_orthogonal_det {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (M : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (hM : M.transpose * M = 1) : |M.toBlocks₁₁.det| = |M.toBlocks₂₂.det| := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  have he : Matrix.fromBlocks A B C D = M := Matrix.fromBlocks_toBlocks _
  have hgram := hM
  rw [← he, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one (l := p) (m := q), Matrix.fromBlocks_inj] at hgram
  have hmult : M.transpose * Matrix.fromBlocks A 0 C (1 : Matrix q q ℝ) =
      Matrix.fromBlocks (1 : Matrix p p ℝ) C.transpose 0 D.transpose := by
    rw [← he, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, hgram.1, hgram.2.2.1]
  have hm : |M.det| = 1 := by
    have hd := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hd
    simpa [hd] using (Real.sqrt_sq_eq_abs M.det).symm
  have hd := congrArg (fun N : Matrix (p ⊕ q) (p ⊕ q) ℝ => |N.det|) hmult
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, one_mul, abs_mul, hm, A, D] using hd

/-- The leading square block of the orthogonal frame on the first coordinates. -/
noncomputable def haarLongBlock {m : ℕ} (Q : FrameOrthogonal (m + 2)) : Matrix (Fin m) (Fin m) ℝ :=
  Q.val.submatrix (Fin.castAdd 2) (Fin.castAdd 2)

theorem haarLongBlock_abs_det {m : ℕ} (Q : FrameOrthogonal (m + 2)) :
    |(haarLongBlock Q).det| = haarSliceMinor m Q := by
  let e : Fin m ⊕ Fin 2 ≃ Fin (m + 2) := finSumFinEquiv
  let M := Q.val.submatrix e e
  have ho : Q.val.transpose * Q.val = 1 := Q.property.1
  have hm : M.transpose * M = 1 := by
    change Q.val.transpose.submatrix e e * Q.val.submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, ho, Matrix.submatrix_one_equiv]
  have ha : M.toBlocks₁₁ = haarLongBlock Q := by
    ext i j
    change Q.val (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = _
    simp only [finSumFinEquiv_apply_left, haarLongBlock, Matrix.submatrix_apply]
  have hd := complementary_orthogonal_det M hm
  rw [ha, Matrix.det_fin_two] at hd
  have hfirst : Fin.natAdd m (0 : Fin 2) = ⟨m, by omega⟩ := by
    apply Fin.ext
    simp
  have hlast : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := by
    apply Fin.ext
    simp
  simpa only [haarSliceMinor, frameColumn, M, e, Matrix.toBlocks₂₂, Matrix.of_apply,
    Matrix.submatrix_apply, finSumFinEquiv_apply_right, hfirst, hlast, mul_comm] using hd

/-- Projection of the ellipsoid parametrization into the first m frame coordinates. -/
noncomputable def haarOffsetMap {m : ℕ} (Q : FrameOrthogonal (m + 2)) (a : Fin (m + 2) → ℝ) :
    Space (m + 2) →ₗ[ℝ] Space m :=
  (Matrix.of fun (i : Fin m) (j : Fin (m + 2)) => Q.val j (Fin.castAdd 2 i) * a j).toEuclideanLin

/-- The actual projected volume is at least the contribution from the first m
principal semiaxes, including when this contribution vanishes. -/
theorem haarOffset_volume {m : ℕ} (Q : FrameOrthogonal (m + 2)) (a : Fin (m + 2) → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    unitVolume m * longProduct a * haarSliceMinor m Q ≤
      volume.real (haarOffsetMap Q a '' closedBall (0 : Space (m + 2)) 1) := by
  let M := (haarLongBlock Q).transpose * Matrix.diagonal (fun i : Fin m => a (Fin.castAdd 2 i))
  let L := M.toEuclideanLin
  have hdet : |L.det| = haarSliceMinor m Q * longProduct a := by
    rw [show L.det = M.det from LinearMap.det_toLpLin 2 M]
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, abs_mul, haarLongBlock_abs_det,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => ha _)]; rfl
  have hin : L '' closedBall (0 : Space m) 1 ⊆ haarOffsetMap Q a '' closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    let z : Space (m + 2) := WithLp.toLp 2 (Fin.append (fun i => x i) (fun _ : Fin 2 => (0 : ℝ)))
    have hn : ‖z‖ = ‖x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
      simp [z, Fin.append_left, Fin.append_right]
    refine ⟨z, by simpa only [mem_closedBall, dist_zero_right, hn] using hx,?_⟩
    ext i
    change (∑ j, (Q.val j (Fin.castAdd 2 i) * a j) * z j) = ∑ j, M i j * x j
    rw [Fin.sum_univ_add]
    simp only [z, Fin.append_left, Fin.append_right, mul_zero,
      Finset.sum_const_zero, add_zero, M, Matrix.mul_diagonal, Matrix.transpose_apply,
      haarLongBlock, Matrix.submatrix_apply]
  have hfin := ((isCompact_closedBall (0 : Space (m + 2)) 1).image
    (haarOffsetMap Q a).continuous_of_finiteDimensional).measure_ne_top (μ := volume)
  have hreal := measureReal_mono (μ := volume) hin hfin
  have hbase : volume.real (L '' closedBall (0 : Space m) 1) =
      unitVolume m * longProduct a * haarSliceMinor m Q := by
    rw [Measure.real, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), hdet]
    change _ = (volume (closedBall (0 : Space m) 1)).toReal * _ * _
    ring
  rwa [← hbase]

end OpaqueSets
