/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LowSpectrumAngle

/-!
# Cross-Gram operator norms of low spectral subspaces

The low eigenvector columns give isometric coordinates for the spectral subspaces.
An overlap bound on their unit vectors controls the Euclidean cross-Gram operator norm.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace C149.CrossNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Eigenvector indices whose eigenvalues lie in the low spectral cutoff. -/
abbrev LowIndex {A : Matrix n n ℂ} (hA : A.IsHermitian) (ε : ℝ) :=
  {i : n // i ∈ C149.LowSpectrumAngle.lowEigenSet hA ε}

noncomputable instance lowIndexFintype {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ) : Fintype (LowIndex hA ε) := by
  unfold LowIndex
  infer_instance

instance lowIndexDecidableEq {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ) : DecidableEq (LowIndex hA ε) :=
  inferInstanceAs (DecidableEq (Subtype _))

/-- The actual low-eigenvector columns of a Hermitian block. -/
noncomputable def lowColumns {A : Matrix n n ℂ} (hA : A.IsHermitian) (ε : ℝ) :
    Matrix n (LowIndex hA ε) ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ).submatrix id Subtype.val

theorem lowColumns_isometry {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ) :
    (lowColumns hA ε)ᴴ * lowColumns hA ε = 1 := by
  unfold lowColumns
  rw [conjTranspose_submatrix,
    ← submatrix_mul _ _ Subtype.val id Subtype.val Function.bijective_id]
  have hu : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  rw [hu]
  ext i j
  change (if i.val = j.val then (1 : ℂ) else 0) =
    if i = j then (1 : ℂ) else 0
  by_cases hij : i = j
  · simp [hij]
  · have hval : i.val ≠ j.val := by
      intro h
      exact hij (Subtype.ext h)
    simp [hij, hval]

theorem lowColumns_projected {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ) :
    C003B.BlockGap.spectralProjection hA
      (C149.LowSpectrumAngle.lowEigenSet hA ε) * lowColumns hA ε =
      lowColumns hA ε := by
  let S := C149.LowSpectrumAngle.lowEigenSet hA ε
  let W : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (fun i => if i ∈ S then 1 else 0)
  let J : Matrix n (LowIndex hA ε) ℂ := (1 : Matrix n n ℂ).submatrix id Subtype.val
  have hUJ : lowColumns hA ε = W * J := by
    ext i j
    simp [lowColumns, W, J, Matrix.mul_apply, Matrix.one_apply]
  have hDJ : D * J = J := by
    ext i j
    rw [diagonal_mul]
    by_cases hij : i = j.val
    · subst i
      have hj : j.val ∈ S := j.property
      simp [J, hj]
    · simp [J, hij]
  have hP : C003B.BlockGap.spectralProjection hA S = W * D * Wᴴ := by
    simp [C003B.BlockGap.spectralProjection, W, D,
      Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hWW : Wᴴ * W = 1 := Unitary.coe_star_mul_self _
  rw [hUJ, hP]
  calc
    (W * D * Wᴴ) * (W * J) = W * D * (Wᴴ * W) * J := by simp only [Matrix.mul_assoc]
    _ = W * J := by rw [hWW, mul_one, Matrix.mul_assoc, hDJ]

/-- The low eigenvector columns have exactly the canonical spectral cutoff as
their orthogonal range projection, including the empty cutoff. -/
theorem lowColumns_range_projection {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ) :
    lowColumns hA ε * (lowColumns hA ε)ᴴ =
      C003B.BlockGap.spectralProjection hA
        (C149.LowSpectrumAngle.lowEigenSet hA ε) := by
  let S := C149.LowSpectrumAngle.lowEigenSet hA ε
  let W : Matrix n n ℂ := hA.eigenvectorUnitary
  let J : Matrix n (LowIndex hA ε) ℂ := (1 : Matrix n n ℂ).submatrix id Subtype.val
  have hJJ : J * Jᴴ = diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) := by
    ext i j
    simp only [Matrix.mul_apply, J, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases hi : i ∈ S
    · let ii : LowIndex hA ε := ⟨i, hi⟩
      rw [Finset.sum_eq_single ii]
      · by_cases hij : i = j
        · subst j; simp [ii, diagonal, hi]
        · simp [ii, diagonal, hij, Ne.symm hij]
      · intro q _ hq
        have hne : i ≠ q.val := by
          intro he
          apply hq
          exact Subtype.ext he.symm
        simp [hne]
      · simp
    · have hne : ∀ q : LowIndex hA ε, i ≠ q.val := by
        intro q he
        exact hi (he ▸ q.property)
      simp [hne, diagonal, hi]
  have hUJ : lowColumns hA ε = W * J := by
    ext i j
    simp [lowColumns, W, J, Matrix.mul_apply, Matrix.one_apply]
  rw [hUJ, conjTranspose_mul]
  calc
    (W * J) * (Jᴴ * Wᴴ) = W * (J * Jᴴ) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = C003B.BlockGap.spectralProjection hA S := by
      rw [hJJ]
      simp [C003B.BlockGap.spectralProjection, W,
        Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

variable {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
  [DecidableEq i] [DecidableEq j] [DecidableEq k]

/-- The continuous linear map represented by a rectangular matrix in Euclidean coordinates. -/
noncomputable def rectCLM (X : Matrix i j ℂ) :
    EuclideanSpace ℂ j →L[ℂ] EuclideanSpace ℂ i :=
  (Matrix.toEuclideanLin (m := i) (n := j) (𝕜 := ℂ)).trans
    LinearMap.toContinuousLinearMap X

omit [DecidableEq i] in
theorem rectCLM_mul (X : Matrix i j ℂ) (Y : Matrix j k ℂ) :
    rectCLM (X * Y) = (rectCLM X).comp (rectCLM Y) := by
  apply ContinuousLinearMap.ext
  intro x
  change (Matrix.toEuclideanLin (m := i) (n := k) (𝕜 := ℂ)) (X * Y) x =
    (Matrix.toEuclideanLin (m := i) (n := j) (𝕜 := ℂ)) X
      ((Matrix.toEuclideanLin (m := j) (n := k) (𝕜 := ℂ)) Y x)
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
    Matrix.toLin_mul_apply (EuclideanSpace.basisFun k ℂ).toBasis
      (EuclideanSpace.basisFun j ℂ).toBasis
      (EuclideanSpace.basisFun i ℂ).toBasis X Y x

theorem rectCLM_conjTranspose (X : Matrix i j ℂ) :
    rectCLM Xᴴ = (rectCLM X).adjoint := by
  change (Matrix.toEuclideanLin (m := j) (n := i) (𝕜 := ℂ) Xᴴ).toContinuousLinearMap =
    (Matrix.toEuclideanLin (m := i) (n := j) (𝕜 := ℂ) X).toContinuousLinearMap.adjoint
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact LinearMap.adjoint_toContinuousLinearMap _

omit [DecidableEq i] in
theorem rectCLM_isometry_of_gram (X : Matrix i j ℂ)
    (hX : Xᴴ * X = 1) (x : EuclideanSpace ℂ j) :
    ‖rectCLM X x‖ = ‖x‖ := by
  classical
  have hcomp : (rectCLM X).adjoint ∘L rectCLM X = 1 := by
    rw [← rectCLM_conjTranspose X, ← rectCLM_mul, hX]
    ext y
    simp [rectCLM]
  exact ((rectCLM X).norm_map_iff_adjoint_comp_self.mpr hcomp) x

omit [DecidableEq n] in
/-- If every pair of selected unit columns has overlap at most `q`, then the
rectangular cross-Gram has Euclidean operator norm at most `q`. -/
theorem cross_norm_le_of_unit_overlap
    (U : Matrix n i ℂ) (V : Matrix n j ℂ) (q : ℝ)
    (hq : 0 ≤ q)
    (hangle : ∀ x : EuclideanSpace ℂ j, ∀ y : EuclideanSpace ℂ i,
      ‖x‖ = 1 → ‖y‖ = 1 →
      ‖inner ℂ (rectCLM U y) (rectCLM V x)‖ ≤ q) :
    ‖Uᴴ * V‖ ≤ q := by
  classical
  change ‖rectCLM (Uᴴ * V)‖ ≤ q
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hq
  intro x y hx hy
  have hi : inner ℂ (rectCLM (Uᴴ * V) x) y =
      inner ℂ (rectCLM V x) (rectCLM U y) := by
    rw [rectCLM_mul, rectCLM_conjTranspose]
    exact ContinuousLinearMap.adjoint_inner_left (rectCLM U) y (rectCLM V x)
  calc
    (inner ℂ (rectCLM (Uᴴ * V) x) y).re
        ≤ ‖inner ℂ (rectCLM (Uᴴ * V) x) y‖ := Complex.re_le_norm _
    _ = ‖inner ℂ (rectCLM U y) (rectCLM V x)‖ := by
      rw [hi]
      exact norm_inner_symm _ _
    _ ≤ q := hangle x y hx hy

theorem lowColumns_mem_projection {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ)
    (x : EuclideanSpace ℂ (LowIndex hA ε)) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hA
        (C149.LowSpectrumAngle.lowEigenSet hA ε))
      (rectCLM (lowColumns hA ε) x) = rectCLM (lowColumns hA ε) x := by
  change rectCLM (C003B.BlockGap.spectralProjection hA
    (C149.LowSpectrumAngle.lowEigenSet hA ε))
      (rectCLM (lowColumns hA ε) x) = rectCLM (lowColumns hA ε) x
  calc
    _ = ((rectCLM (C003B.BlockGap.spectralProjection hA
          (C149.LowSpectrumAngle.lowEigenSet hA ε))).comp
          (rectCLM (lowColumns hA ε))) x := rfl
    _ = rectCLM (C003B.BlockGap.spectralProjection hA
          (C149.LowSpectrumAngle.lowEigenSet hA ε) * lowColumns hA ε) x := by
        rw [rectCLM_mul]
    _ = rectCLM (lowColumns hA ε) x := by rw [lowColumns_projected]

variable [Nonempty n]

/-- DRE24 (3.1) as a rectangular Euclidean operator-norm estimate on the
actual two low-eigenspace column bases. Empty cutoff index types are allowed. -/
theorem low_cross_norm_le
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (m M ε : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hε : 0 ≤ ε)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix n n ℂ)) :
    ‖(lowColumns hA.isHermitian ε)ᴴ * lowColumns hB.isHermitian ε‖ ≤
      (M - m) / (M + m) + 4 * ε / (M + m) := by
  let U := lowColumns hA.isHermitian ε
  let V := lowColumns hB.isHermitian ε
  let q : ℝ := (M - m) / (M + m) + 4 * ε / (M + m)
  have hq : 0 ≤ q := by
    have hsum : 0 < M + m := by linarith
    dsimp [q]
    positivity
  apply cross_norm_le_of_unit_overlap U V q hq
  intro x y hx hy
  exact C149.LowSpectrumAngle.approximate_angle_at_lowEigenSet
    A B hA hB (rectCLM U y) (rectCLM V x) m M ε
    hm hmM hε hlo hhi
    ((rectCLM_isometry_of_gram U (lowColumns_isometry hA.isHermitian ε) y).trans hy)
    ((rectCLM_isometry_of_gram V (lowColumns_isometry hB.isHermitian ε) x).trans hx)
    (lowColumns_mem_projection hA.isHermitian ε y)
    (lowColumns_mem_projection hB.isHermitian ε x)

/-- The common Euclidean norm bound supplies both rectangular Gram
orientations in the Loewner order, even when either index type is empty. -/
theorem cross_gram_order_of_norm_le
    (Q : Matrix i j ℂ) (q : ℝ) (hq : 0 ≤ q) (hQ : ‖Q‖ ≤ q) :
    Q * Qᴴ ≤ q^2 • (1 : Matrix i i ℂ) ∧
      Qᴴ * Q ≤ q^2 • (1 : Matrix j j ℂ) := by
  have hq2 : 0 ≤ q^2 := sq_nonneg q
  have hnorm0 : ‖Q * Qᴴ‖ ≤ q^2 := by
    calc
      ‖Q * Qᴴ‖ = ‖(Qᴴ)ᴴ * Qᴴ‖ := by rw [conjTranspose_conjTranspose]
      _ = ‖Qᴴ‖ * ‖Qᴴ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Qᴴ
      _ = ‖Q‖ * ‖Q‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ q^2 := by nlinarith [norm_nonneg Q]
  have hnorm1 : ‖Qᴴ * Q‖ ≤ q^2 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg Q]
  constructor
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap (Q * Qᴴ) hq2
      (posSemidef_self_mul_conjTranspose Q).nonneg).mp hnorm0
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap (Qᴴ * Q) hq2
      (posSemidef_conjTranspose_mul_self Q).nonneg).mp hnorm1

theorem low_cross_gram_order
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (m M ε : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hε : 0 ≤ ε)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix n n ℂ)) :
    let U := lowColumns hA.isHermitian ε
    let V := lowColumns hB.isHermitian ε
    let Q := Uᴴ * V
    let q := (M - m) / (M + m) + 4 * ε / (M + m)
    Q * Qᴴ ≤ q^2 • (1 : Matrix (LowIndex hA.isHermitian ε)
      (LowIndex hA.isHermitian ε) ℂ) ∧
      Qᴴ * Q ≤ q^2 • (1 : Matrix (LowIndex hB.isHermitian ε)
      (LowIndex hB.isHermitian ε) ℂ) := by
  dsimp
  have hq : 0 ≤ (M - m) / (M + m) + 4 * ε / (M + m) := by
    have hsum : 0 < M + m := by linarith
    positivity
  exact cross_gram_order_of_norm_le _ _ hq
    (low_cross_norm_le A B hA hB m M ε hm hmM hε hlo hhi)

theorem low_cross_norm_lt_one
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (m M ε : ℝ) (hm : 0 < m) (hmM : m ≤ M)
    (hε : 0 ≤ ε) (hεm : ε < m / 2)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix n n ℂ)) :
    ‖(lowColumns hA.isHermitian ε)ᴴ * lowColumns hB.isHermitian ε‖ < 1 := by
  exact (low_cross_norm_le A B hA hB m M ε hm hmM hε hlo hhi).trans_lt
    (C149.ApproxAngle.approximate_angle_lt_one m M ε hm hmM hε hεm)

theorem low_cross_denominator_pos
    (c m M ε : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (hε : 0 ≤ ε) (hεm : ε < m / 2) :
    0 < 1 - c^2 * ((M - m) / (M + m) + 4 * ε / (M + m))^2 := by
  let q : ℝ := (M - m) / (M + m) + 4 * ε / (M + m)
  have hq0 : 0 ≤ q := by
    have hsum : 0 < M + m := by linarith
    dsimp [q]
    positivity
  have hq1 : q < 1 :=
    C149.ApproxAngle.approximate_angle_lt_one m M ε hm hmM hε hεm
  have hc2 : c^2 ≤ 1 := by nlinarith
  have hq2 : q^2 < 1 := by nlinarith
  have hprod : c^2 * q^2 ≤ q^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg q)]
  dsimp [q] at *
  linarith


end C149.CrossNorm
