/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Tactic.NormNum.RealSqrt
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Analysis.HolomorphicIntegral
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.FrameNorm

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Definition of open-cell section, its domain, differentiability, norm and derivative
bounds. -/

@[expose] public section

namespace GRH

noncomputable section


open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape
variable {𝔰 : Shape} (x) (Z : 𝔰.FrameMat)

/-- For a complex n×n matrix Z, n = ϱ + 1 the length of the frame, the last diagonal entry ξ of
Z⁻¹. -/
def invCorner := Z⁻¹ 𝔰.top 𝔰.top

/-- The set Ω of invertible complex (ϱ+1)×(ϱ+1) matrices Z such that the last diagonal entry ξ
of Z⁻¹ satisfies |ξ| < 1. -/
def Shape.openCell := {Z : 𝔰.FrameMat | det Z ≠ 0 ∧ ‖invCorner Z‖ < 1}

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the real number 1 − |ξ|², ξ the last diagonal entry of
Z⁻¹. -/
def cornerDefect := 1 - ‖invCorner Z‖ ^ 2

/-- Z lies in Ω (`Shape.openCell`), and ‖Z‖, ‖Z⁻¹‖ (operator norms) and δ^{−1/2} are at most P,
where δ = 1 − |ξ|², ξ the last diagonal entry of Z⁻¹. -/
def IsBoundedInCell P := Z ∈ openCell ∧ ‖Z⁻¹‖ ≤ P ∧ ‖Z‖ ≤ P ∧ (√(cornerDefect Z))⁻¹ ≤ P

/-- For a complex number x, the (ϱ+1)×(ϱ+1) diagonal matrix diag(1, …, 1, x). -/
def diagLast : 𝔰.FrameMat := diagonal (snoc 1 x)

variable (W := Zᴴ) (s := (1 - invCorner Z * invCorner W).sqrt)

/-- For Z and W (by default Zᴴ), the matrix with last row (0, …, 0, −1) and other entries
−(W⁻¹)_{a,last}(Z⁻¹)_{last,b}, halved unless b is last. -/
def sectionCoeff := diagLast (𝔰 := 𝔰) 0 - 1 - diagLast (𝔰 :=
  𝔰) 0 * W⁻¹ * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * Z⁻¹ * diagLast (𝔰 := 𝔰) 2

/-- The matrix (F·Y + F'·diag(1, …, 1, s))·Z, with F the frame, F' = (e*₁, …, e*_ϱ, x_{k₀}), Y =
`sectionCoeff`; its columns are the images of the frame under γ_Z. -/
def sectionFrame := (𝔰.frameCols * sectionCoeff Z W + 𝔰.dualFrameCols * @diagLast 𝔰 s) * Z

/-- The matrix 1 − FFᴴ − F'F'ᴴ + SFᴴ + (FW⁻¹ − S·Y(W, Z))·diag(1, …, 1, s⁻¹)·F'ᴴ, with S =
`sectionFrame`, Y = `sectionCoeff`; by default W = Zᴴ, s = √δ. -/
def sectionMatrix := 1 + (sectionFrame Z W - 𝔰.frameCols) * 𝔰.frameColsᴴ + ((𝔰.frameCols * W⁻¹ -
  sectionFrame Z W * sectionCoeff W Z) * @diagLast 𝔰 s⁻¹ - 𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ

variable {Z} (h : Z ∈ 𝔰.openCell)
attribute [local simp] gramDiscReal frameDisc cornerDefect mul_conj' forall_fin_succ' diagLast
  l2_opNorm_conjTranspose openCell invCorner
  dist_eq_norm isUnit_iff_isUnit_det slitPlane_ne_zero mem_slitPlane_of_norm_lt_one Complex.sqrt
attribute [local simp ←] conjTranspose_nonsing_inv ofReal_pow

lemma gramDiscReal_eq (h : det Z ≠ 0) : gramDiscReal Z = ‖det Z‖ ^ 2 * cornerDefect Z := by
  simp [Z.inv_def, adjugate_fin_succ_eq_det_submatrix', field]; rfl

lemma mem_openCell_iff :
  Z ∈ openCell ↔ 0 < gramDiscReal Z := by by_cases Z.det = 0 <;> simp_all [↓gramDiscReal_eq]

@[fun_prop] lemma continuous_gramDiscReal :
  Continuous (@gramDiscReal 𝔰) := by fun_prop [gramDiscReal, frameDisc, leadingMinor]

/-- The open cell, the domain of the double coset section, is an open set. -/
lemma isOpen_openCell : IsOpen 𝔰.openCell := by
  rw [show 𝔰.openCell = gramDiscReal ⁻¹' Set.Ioi (0 : ℝ) from
    Set.ext fun Z ↦ mem_openCell_iff (Z := Z)]
  exact isOpen_Ioi.preimage continuous_gramDiscReal

include h

lemma differentiableAt_sectionMatrix_uncurry (o : W ∈ openCell) :
  DifferentiableAt ℂ (sectionMatrix · ·).uncurry (Z, W) := by
  have hZ : IsUnit Z := by simp [isUnit_iff_isUnit_det, h.1]
  have hW : IsUnit W := by simp [isUnit_iff_isUnit_det, o.1]
  have slit : 1 - invCorner Z * invCorner W ∈ slitPlane := by
    rw [sub_eq_add_neg]
    refine mem_slitPlane_of_norm_lt_one ?_
    grw [norm_neg, norm_mul, o.2.le, mul_one, h.2]
  have nonzero : (1 - invCorner Z * invCorner W).sqrt ≠ 0 := by
    change (1 - invCorner Z * invCorner W) ^ (2⁻¹ : ℂ) ≠ 0
    exact Complex.cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero slit))
  have differentiableDiagonal (i j : Fin (𝔰.ϱ + 1)) :
      Differentiable ℂ (@diagLast 𝔰 · i j) := by
    by_cases equal : i = j
    · subst j
      induction i using Fin.lastCases <;> simp [Matrix.diagonal, diagLast]
    · simp [Matrix.diagonal, diagLast, equal]
  refine differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 fun j ↦ ?_
  simp only [uncurry_def, sectionMatrix, sectionFrame, sectionCoeff, invCorner,
    nonsing_inv_eq_ringInverse, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply]
    at slit nonzero ⊢
  fun_prop (disch := assumption)

lemma cornerDefect_pos : 0 < cornerDefect Z := by aesop

@[simp] lemma sqrt_eq_sqrt_cornerDefect : (1 - invCorner Z * invCorner Zᴴ).sqrt = √(cornerDefect
  Z) := by simp_all [sqrt_eq_rpow, ofReal_cpow, le_of_lt]

/-- For Z in the open set Ω (Z invertible, with last diagonal entry of Z⁻¹ of absolute value
less than 1), the matrix-valued map `sectionMatrix`, as a function of its matrix argument,
is real-differentiable at Z. -/
lemma differentiableAt_sectionMatrix : DifferentiableAt ℝ sectionMatrix Z :=
  .comp Z (f := fun Z ↦ (Z, star Z))
  ((differentiableAt_sectionMatrix_uncurry Zᴴ h (by simpa)).restrictScalars ℝ) (by fun_prop)

omit h in
private lemma norm_complex_sqrt_eq_sqrt_norm (z : ℂ) : ‖z.sqrt‖ = √‖z‖ := by
  simp [norm_cpow_of_imp, sqrt_eq_rpow, Complex.sqrt]

omit h in
private lemma norm_diagLast_le (s : ℂ) : ‖diagLast (𝔰 := 𝔰) s‖ ≤ 1 + ‖s‖ := by
  simp [pi_norm_le_iff_of_nonempty, diagLast, forall_fin_succ']

omit h in
/-- If `‖Z⁻¹‖ ≤ P` and `‖W⁻¹‖ ≤ P` (operator norms), then `‖sectionCoeff Z W‖ ≤ 2 + 8 P²`. Here
`sectionCoeff Z W` is the matrix with last row `(0, …, 0, -1)` and other entries
`-(W⁻¹)_{a,last} (Z⁻¹)_{last,b}`, halved unless `b` is last. -/
private lemma norm_sectionCoeff_le {Z W : 𝔰.FrameMat} {P : ℝ} (hZ : ‖Z⁻¹‖ ≤ P) (hW : ‖W⁻¹‖ ≤ P) :
    ‖sectionCoeff Z W‖ ≤ 2 + 8 * P ^ 2 := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hZ
  have h_head : ‖(diagLast 0 - 1 : 𝔰.FrameMat)‖ ≤ 2 := by
    grw [norm_sub_le, norm_diagLast_le]
    norm_num
  have h_half : ‖(1 - diagLast 2⁻¹ : 𝔰.FrameMat)‖ ≤ 5 / 2 := by
    grw [norm_sub_le, norm_diagLast_le]
    norm_num
  calc _ ≤ 2 + (1 + ‖(0 : ℂ)‖) * P * (5 / 2) * P * (1 + ‖(2 : ℂ)‖) := by
        grw [sectionCoeff, norm_sub_le, h_head, norm_mul₃_le, norm_mul₃_le, hW, h_half, hZ,
          norm_diagLast_le, norm_diagLast_le]
    _ = 2 + 15 / 2 * P ^ 2 := by
        simp only [norm_zero, Complex.norm_ofNat]
        ring
    _ ≤ 2 + 8 * P ^ 2 := by linarith [sq_nonneg P]

omit h in
/-- For `Z`, `W` in Ω the root `s = (1 - ξ(Z) ξ(W)) ^ (1 / 2)` satisfies `|s| ≤ 2`.
Here `ξ` is `invCorner`, the last diagonal entry of the inverse. -/
private lemma norm_sqrt_one_sub_invCorner_mul_le {Z W : 𝔰.FrameMat} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) : ‖(1 - invCorner Z * invCorner W).sqrt‖ ≤ 2 := by
  rw [norm_complex_sqrt_eq_sqrt_norm, sqrt_le_left zero_le_two]
  grw [norm_sub_le, norm_mul, hZ.2, hW.2]
  norm_num

omit h in
/-- For `Z`, `W` in Ω, the root `s = (1 - ξ(Z) ξ(W)) ^ (1 / 2)` satisfies `|s⁻¹| ≤ 2 / ν(Z)`. -/
private lemma norm_inv_sqrt_one_sub_invCorner_mul_le {Z W : 𝔰.FrameMat} (hZ : Z ∈ 𝔰.openCell)
    (hW : W ∈ 𝔰.openCell) :
    ‖(1 - invCorner Z * invCorner W).sqrt⁻¹‖ ≤ 2 * (√(cornerDefect Z))⁻¹ := by
  have h_lower : cornerDefect Z / 2 ^ 2 ≤ ‖1 - invCorner Z * invCorner W‖ := by
    grw [← norm_sub_norm_le, norm_mul, hW.2, norm_one, cornerDefect]
    nlinarith [hZ.2]
  have defectPositive : 0 < cornerDefect Z := cornerDefect_pos hZ
  grw [norm_inv, norm_complex_sqrt_eq_sqrt_norm, ← h_lower]
  simp [div_eq_mul_inv]

omit h in
/-- Let `P ≥ 8`. Let Ω = `𝔰.openCell` be the matrices that are invertible and whose inverse has last
diagonal entry of absolute value below 1. Let `Z` lie in Ω with `‖Z⁻¹‖`, `‖Z‖` and `1 / ν(Z)` at
most `P` (`IsBoundedInCell`). Let `W` lie in Ω with `‖W⁻¹‖ ≤ P`. Then `sectionMatrix Z W` has
operator norm at most `P ^ 12`. -/
private lemma norm_sectionMatrix_le_pow {Z W : 𝔰.FrameMat} {P : ℝ} (hP : 8 ≤ P)
    (hZ : IsBoundedInCell Z P) (hW : W ∈ 𝔰.openCell) (hW_inv : ‖W⁻¹‖ ≤ P) :
    ‖sectionMatrix Z W‖ ≤ P ^ 12 := by
  have hF : ‖𝔰.frameCols‖ ≤ 1 := norm_inclMatrix_le_one (by simp [Injective, forall_fin_succ'])
  have hF' : ‖𝔰.dualFrameCols‖ ≤ 1 := norm_inclMatrix_le_one (by simp [Injective, forall_fin_succ'])
  set s : ℂ := (1 - invCorner Z * invCorner W).sqrt
  have hs : ‖s‖ ≤ 2 := norm_sqrt_one_sub_invCorner_mul_le hZ.1 hW
  have hs_inv : ‖s⁻¹‖ ≤ 2 * P := (norm_inv_sqrt_one_sub_invCorner_mul_le hZ.1 hW).trans
    (by grw [hZ.2.2.2])
  have h_frame : ‖sectionFrame Z W‖ ≤ (5 + 8 * P ^ 2) * P := by
    grw [sectionFrame, l2_opNorm_mul, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, hF, hF',
      norm_sectionCoeff_le hZ.2.1 hW_inv, norm_diagLast_le, hs, hZ.2.2.1]
    linarith
  have h_dual : ‖(𝔰.frameCols * W⁻¹ - sectionFrame Z W * sectionCoeff W Z) *
      diagLast (𝔰 := 𝔰) s⁻¹‖ ≤ (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
    grw [l2_opNorm_mul, norm_sub_le, l2_opNorm_mul, l2_opNorm_mul, h_frame, hF,
      norm_sectionCoeff_le hW_inv hZ.2.1, hW_inv, norm_diagLast_le, hs_inv, one_mul]
  calc _ ≤ 3 + (5 + 8 * P ^ 2) * P + (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
        grw [sectionMatrix, norm_add_le, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, norm_sub_le,
          norm_sub_le, h_dual, l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, h_frame, hF, hF,
          hF', hF', norm_one]
        linarith
    _ ≤ P ^ 12 := by
      -- In `t = P - 8 ≥ 0` the difference has nonnegative coefficients.
      obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ 8 + t = P := exists_nonneg_add_of_le hP
      rw [← sub_nonneg]
      ring_nf
      positivity


omit h in
/-- Let r > 0, P ≥ 8, and let every y within r of Z lie in Ω with ‖y⁻¹‖, ‖y‖, δ(y)^{−1/2} ≤ P.
Then the matrix of γ_Z has norm ≤ P¹², and its real derivative in Z has norm ≤ 2P¹²/r. -/
lemma norm_sectionMatrix_le (_ : Z ∈ 𝔰.openCell) {P r} (hr : 0 < r) (hP : 8 ≤ P)
  (H : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
  ‖sectionMatrix Z‖ ≤ P ^ 12 ∧ ‖fderiv ℝ sectionMatrix Z‖ ≤ 2 * P ^ 12 / r :=
  have b {x y} (hp : (x, y) ∈ ball (Z, Zᴴ) r) : _ ∧ ‖sectionMatrix x y‖ ≤ P ^ 12 := by
    have distances : dist x Z < r ∧ dist y Zᴴ < r := by
      simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hp
    have hx : x ∈ ball Z r := distances.1
    have hy : yᴴ ∈ ball Z r := by
      have distance := distances.2
      rw [dist_eq_norm, ← (y - Zᴴ).l2_opNorm_conjTranspose] at distance
      simpa [Metric.mem_ball, dist_eq_norm, conjTranspose_sub] using distance
    have hxBound := H x hx
    have hyBound : IsBoundedInCell y P := by simpa [IsBoundedInCell] using H yᴴ hy
    exact ⟨differentiableAt_sectionMatrix_uncurry _ hxBound.1 hyBound.1,
      norm_sectionMatrix_le_pow hP hxBound hyBound.1 hyBound.2.1⟩
  ⟨(b (by simpa)).2, norm_fderiv_le_of_lip' ℝ (by bound) (.mono (ball_mem_nhds Z hr) fun y ↦
    by simpa [two_mul, ← conjTranspose_sub] using
    norm_sub_le_of_holomorphic_bdd (Prod.rec @b) (y, yᴴ))⟩

end

end GRH
