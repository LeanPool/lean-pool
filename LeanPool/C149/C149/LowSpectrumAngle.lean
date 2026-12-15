/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ApproxAngle
public import LeanPool.C149.C003B.BlockGap

/-! Overlap estimates for normalized vectors in actual low spectral subspaces. -/

@[expose] public section



open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace C149.LowSpectrumAngle

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual eigenspace index set at threshold `ε`; no inhabitedness of
the selected eigenspace is assumed. -/
noncomputable def lowEigenSet {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ) : Finset n :=
  Finset.univ.filter (fun i => hA.eigenvalues i ≤ ε)

@[simp] theorem mem_lowEigenSet {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (ε : ℝ) (i : n) :
    i ∈ lowEigenSet hA ε ↔ hA.eigenvalues i ≤ ε := by
  simp [lowEigenSet]

/-- A spectral cutoff is a contraction for the parent operator at the cutoff
scale, even if the selected set is empty. -/
theorem norm_mul_spectralProjection_le
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (S : Finset n) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hlo : ∀ i ∈ S, 0 ≤ hA.eigenvalues i)
    (hhi : ∀ i ∈ S, hA.eigenvalues i ≤ ε) :
    ‖A * C003B.BlockGap.spectralProjection hA S‖ ≤ ε := by
  let U := hA.eigenvectorUnitary
  let d : n → ℂ := fun i => if i ∈ S then (hA.eigenvalues i : ℂ) else 0
  have heq : A * C003B.BlockGap.spectralProjection hA S =
      Unitary.conjStarAlgAut ℂ _ U (diagonal d) := by
    conv_lhs => arg 1; rw [hA.spectral_theorem]
    unfold C003B.BlockGap.spectralProjection
    rw [← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    simp [d, mul_ite]
  rw [heq, Unitary.conjStarAlgAut_apply]
  simp only [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hε).2
  intro i
  by_cases hi : i ∈ S
  · simpa [d, hi, Complex.norm_real, abs_of_nonneg (hlo i hi)] using hhi i hi
  · simp [d, hi, hε]

/-- Actual low-spectral projection membership implies the action norm bound. -/
theorem low_spectral_action_bound
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (S : Finset n) (ε : ℝ) (u : EuclideanSpace ℂ n)
    (hε : 0 ≤ ε)
    (hlo : ∀ i ∈ S, 0 ≤ hA.eigenvalues i)
    (hhi : ∀ i ∈ S, hA.eigenvalues i ≤ ε)
    (hu : ‖u‖ = 1)
    (hmem : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hA S) u = u) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A u‖ ≤ ε := by
  have hnorm := norm_mul_spectralProjection_le A hA S ε hε hlo hhi
  have heq : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A u =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
        (A * C003B.BlockGap.spectralProjection hA S) u := by
    calc
      _ = (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A
          ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
            (C003B.BlockGap.spectralProjection hA S) u) := by rw [hmem]
      _ = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
          (A * C003B.BlockGap.spectralProjection hA S)) u := by rw [map_mul]; rfl
  rw [heq]
  calc
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
        (A * C003B.BlockGap.spectralProjection hA S) u‖
        ≤ ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
            (A * C003B.BlockGap.spectralProjection hA S)‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε := by simpa [hu, Matrix.cstar_norm_def] using hnorm

/-- The source's two-epsilon overlap estimate, with the two low-spectrum
action bounds made explicit. -/
theorem low_action_overlap
    (A B : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) (ε : ℝ)
    (hA : A.IsHermitian) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hAu : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A u‖ ≤ ε)
    (hBv : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) B v‖ ≤ ε) :
    ‖inner ℂ u ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A + B) v)‖ ≤ 2 * ε := by
  let TA := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A
  let TB := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) B
  have hsym : inner ℂ u (TA v) = inner ℂ (TA u) v := by
    exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) u v).symm
  have hfirst : ‖inner ℂ u (TA v)‖ ≤ ε := by
    rw [hsym]
    calc
      ‖inner ℂ (TA u) v‖ ≤ ‖TA u‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ ε := by simpa [TA, hv] using hAu
  have hsecond : ‖inner ℂ u (TB v)‖ ≤ ε := by
    calc
      ‖inner ℂ u (TB v)‖ ≤ ‖u‖ * ‖TB v‖ := norm_inner_le_norm _ _
      _ ≤ ε := by simpa [TB, hu] using hBv
  calc
    ‖inner ℂ u ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A + B) v)‖
        = ‖inner ℂ u (TA v) + inner ℂ u (TB v)‖ := by simp [TA, TB, inner_add_right]
    _ ≤ ‖inner ℂ u (TA v)‖ + ‖inner ℂ u (TB v)‖ := norm_add_le _ _
    _ ≤ 2 * ε := by linarith

variable [Nonempty n]

/-- Source (3.1) once actual low-spectral action bounds have been discharged. -/
theorem approximate_angle_of_low_actions
    (A B : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) (m M ε : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hε : 0 ≤ ε)
    (hA : A.IsHermitian) (hτ : (A + B).IsHermitian)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix n n ℂ))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hAu : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A u‖ ≤ ε)
    (hBv : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) B v‖ ≤ ε) :
    ‖inner ℂ u v‖ ≤ (M - m) / (M + m) + 4 * ε / (M + m) := by
  exact C149.ApproxAngle.approximate_angle_of_helper_order
    (A + B) u v m M ε hm hmM hε hτ hlo hhi hu hv
    (low_action_overlap A B u v ε hA hu hv hAu hBv)

/-- The DRE24 approximate-angle estimate for unit vectors in actual finite
low-spectral subspaces of the two positive blocks. The `Finset` cutoffs may
be empty; the unit-vector hypotheses then make the statement vacuous. -/
theorem approximate_angle_of_low_spectral_subspaces
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (SA SB : Finset n) (u v : EuclideanSpace ℂ n) (m M ε : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hε : 0 ≤ ε)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix n n ℂ))
    (hAlow : ∀ i ∈ SA, 0 ≤ hA.eigenvalues i)
    (hAcut : ∀ i ∈ SA, hA.eigenvalues i ≤ ε)
    (hBlow : ∀ i ∈ SB, 0 ≤ hB.eigenvalues i)
    (hBcut : ∀ i ∈ SB, hB.eigenvalues i ≤ ε)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hAu : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hA SA) u = u)
    (hBv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hB SB) v = v) :
    ‖inner ℂ u v‖ ≤ (M - m) / (M + m) + 4 * ε / (M + m) := by
  exact approximate_angle_of_low_actions A B u v m M ε hm hmM hε hA
    (hA.add hB) hlo hhi hu hv
    (low_spectral_action_bound A hA SA ε u hε hAlow hAcut hu hAu)
    (low_spectral_action_bound B hB SB ε v hε hBlow hBcut hv hBv)

/-- Source (3.1) for positive blocks and their actual eigenvalue cutoffs.
Membership is stated via the spectral projection acting as the identity. -/
theorem approximate_angle_at_lowEigenSet
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (u v : EuclideanSpace ℂ n) (m M ε : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hε : 0 ≤ ε)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix n n ℂ))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hAu : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hA.isHermitian
        (lowEigenSet hA.isHermitian ε)) u = u)
    (hBv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hB.isHermitian
        (lowEigenSet hB.isHermitian ε)) v = v) :
    ‖inner ℂ u v‖ ≤ (M - m) / (M + m) + 4 * ε / (M + m) := by
  apply approximate_angle_of_low_spectral_subspaces A B hA.isHermitian hB.isHermitian
    (lowEigenSet hA.isHermitian ε) (lowEigenSet hB.isHermitian ε)
    u v m M ε hm hmM hε hlo hhi
  · intro i hi
    exact hA.eigenvalues_nonneg i
  · intro i hi
    exact (mem_lowEigenSet hA.isHermitian ε i).mp hi
  · intro i hi
    exact hB.eigenvalues_nonneg i
  · intro i hi
    exact (mem_lowEigenSet hB.isHermitian ε i).mp hi
  · exact hu
  · exact hv
  · exact hAu
  · exact hBv

/-- The complete local form of (3.1), including the strict threshold bound
needed by the later inverse-Gram argument. -/
theorem approximate_angle_at_lowEigenSet_lt_one
    (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (u v : EuclideanSpace ℂ n) (m M ε : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hε : 0 ≤ ε) (hεm : ε < m / 2)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix n n ℂ))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hAu : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hA.isHermitian
        (lowEigenSet hA.isHermitian ε)) u = u)
    (hBv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      (C003B.BlockGap.spectralProjection hB.isHermitian
        (lowEigenSet hB.isHermitian ε)) v = v) :
    ‖inner ℂ u v‖ ≤ (M - m) / (M + m) + 4 * ε / (M + m) ∧
      (M - m) / (M + m) + 4 * ε / (M + m) < 1 := by
  exact ⟨approximate_angle_at_lowEigenSet A B hA hB u v m M ε hm hmM hε
    hlo hhi hu hv hAu hBv,
    C149.ApproxAngle.approximate_angle_lt_one m M ε hm hmM hε hεm⟩


end C149.LowSpectrumAngle
