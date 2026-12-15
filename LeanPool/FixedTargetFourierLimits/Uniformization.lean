/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PhysicalSpectralBound
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Tactic

/-! Uniformization for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix Finset Polynomial
open C153.FiniteSampleCH C153.PhysicalSpectralBound

namespace C153.Uniformization

private def raw {q R : ℕ} (m : Model q R) (z : ℂ) (a b : Fin q) : ℂ :=
  ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (m.rates a b r : ℂ) * z ^ r

private def selfRate {q R : ℕ} (m : Model q R) (b : Fin q) : ℝ :=
  ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates b b r

/-- The sum of all transition rates leaving phase `b` for a different hidden phase. -/
def offRate {q R : ℕ} (m : Model q R) (b : Fin q) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin q)).erase b,
    ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r

theorem uniformized_diagonal_norm_le {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (Ω : ℝ) (hΩ : 0 < Ω)
    (b : Fin q) (hΩb : m.exitRate b ≤ Ω) :
    ‖(1 : ℂ) + (Ω⁻¹ : ℂ) * m.tilted z b b‖ ≤
      1 - Ω⁻¹ * offRate m b := by
  have hraw : ‖raw m z b b‖ ≤ selfRate m b := by
    unfold raw selfRate
    calc
      ‖∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (m.rates b b r : ℂ) * z ^ r‖ ≤
        ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ‖(m.rates b b r : ℂ) * z ^ r‖ := norm_sum_le _ _
      _ = ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates b b r := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [norm_mul, norm_zpow, hz, _root_.one_zpow, mul_one]
        simpa using (abs_of_nonneg (m.rates_nonneg b b r))
  have hsplit : m.exitRate b = selfRate m b + offRate m b := by
    simpa only [selfRate, offRate] using exit_split m b
  have hfirst : 0 ≤ 1 - Ω⁻¹ * m.exitRate b := by
    have hi : 0 ≤ Ω⁻¹ := inv_nonneg.mpr hΩ.le
    have hh : Ω⁻¹ * m.exitRate b ≤ 1 := by
      rw [← inv_mul_cancel₀ hΩ.ne']
      exact mul_le_mul_of_nonneg_left hΩb hi
    linarith
  have hdiag : m.tilted z b b = raw m z b b - (m.exitRate b : ℂ) := by
    simp [Model.tilted, raw]
  have heq :
      (1 : ℂ) + (Ω⁻¹ : ℂ) * m.tilted z b b =
        ((1 - Ω⁻¹ * m.exitRate b : ℝ) : ℂ) + (Ω⁻¹ : ℂ) * raw m z b b := by
    rw [hdiag]
    push_cast
    ring
  rw [heq]
  calc
    ‖((1 - Ω⁻¹ * m.exitRate b : ℝ) : ℂ) + (Ω⁻¹ : ℂ) * raw m z b b‖ ≤
        ‖((1 - Ω⁻¹ * m.exitRate b : ℝ) : ℂ)‖ + ‖(Ω⁻¹ : ℂ) * raw m z b b‖ :=
          norm_add_le _ _
    _ = 1 - Ω⁻¹ * m.exitRate b + Ω⁻¹ * ‖raw m z b b‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfirst, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ]
    _ ≤ 1 - Ω⁻¹ * offRate m b := by
      rw [hsplit]
      have hi : 0 ≤ Ω⁻¹ := inv_nonneg.mpr hΩ.le
      nlinarith [mul_le_mul_of_nonneg_left hraw hi]

/-- The Fourier-tilted uniformized transition matrix `1 + Ω⁻¹ • m.tilted z`. -/
def P {q R : ℕ} (m : Model q R) (z : ℂ) (Ω : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  1 + (Ω⁻¹ : ℂ) • m.tilted z

/-- The rate-uniformized physical matrix has no more than unit ℓ¹ mass in
each column, including arbitrary marked self-transitions. -/
theorem uniformized_column_norm_le {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (Ω : ℝ) (hΩ : 0 < Ω)
    (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) (b : Fin q) :
    (∑ a : Fin q, ‖P m z Ω a b‖) ≤ 1 := by
  have hi : 0 ≤ Ω⁻¹ := inv_nonneg.mpr hΩ.le
  have hoff :
      (∑ a ∈ (Finset.univ : Finset (Fin q)).erase b,
        ‖P m z Ω a b‖) ≤ Ω⁻¹ * offRate m b := by
    calc
      (∑ a ∈ (Finset.univ : Finset (Fin q)).erase b,
        ‖P m z Ω a b‖) ≤
          ∑ a ∈ (Finset.univ : Finset (Fin q)).erase b,
            Ω⁻¹ * (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r) := by
        apply Finset.sum_le_sum
        intro a ha
        have hab : a ≠ b := Finset.ne_of_mem_erase ha
        have hp : P m z Ω a b = (Ω⁻¹ : ℂ) * m.tilted z a b := by
          simp [P, Matrix.add_apply, Matrix.smul_apply, hab, smul_eq_mul]
        rw [hp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ]
        exact mul_le_mul_of_nonneg_left (offdiag_norm_le m z hz a b hab) hi
      _ = Ω⁻¹ * offRate m b := by
        simp only [offRate, Finset.mul_sum]
  have hdiag : ‖P m z Ω b b‖ ≤ 1 - Ω⁻¹ * offRate m b := by
    simpa [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using
      uniformized_diagonal_norm_le m z hz Ω hΩ b (hΩb b)
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin q))
    (fun a => ‖P m z Ω a b‖) (Finset.mem_univ b)]
  linarith

section RowNorm
open scoped Norms.Operator
/-- The local normed ring of finite complex matrices in the operator norm. -/
local instance complexMatrixNormedRing (q : ℕ) : NormedRing (Matrix (Fin q) (Fin q) ℂ) :=
  Matrix.linftyOpNormedRing
/-- The local operator-norm matrix algebra for real scalar multiplication. -/
local instance complexMatrixRealNormedAlgebra (q : ℕ) :
    NormedAlgebra ℝ (Matrix (Fin q) (Fin q) ℂ) :=
  Matrix.linftyOpNormedAlgebra
/-- The local operator-norm matrix algebra for complex scalar multiplication. -/
local instance complexMatrixNormedAlgebra (q : ℕ) :
    NormedAlgebra ℂ (Matrix (Fin q) (Fin q) ℂ) :=
  Matrix.linftyOpNormedAlgebra

private theorem norm_matrix_exp_le_exp_norm {q : ℕ} [NeZero q]
    (A : Matrix (Fin q) (Fin q) ℂ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ,
    NormedSpace.exp_eq_tsum ℝ]
  have hsA : Summable fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • A ^ n‖ :=
    NormedSpace.norm_expSeries_summable' A
  have hsR : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ‖A‖ ^ n :=
    NormedSpace.expSeries_summable' ‖A‖
  calc
    ‖∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • A ^ n‖ ≤
        ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹) • A ^ n‖ := norm_tsum_le_tsum_norm hsA
    _ ≤ ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • ‖A‖ ^ n := by
      apply hsA.tsum_le_tsum _ hsR
      intro n
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      simpa [smul_eq_mul] using
        (mul_le_mul_of_nonneg_left (norm_pow_le A n)
          (inv_nonneg.mpr (Nat.cast_nonneg (n.factorial))))

private theorem uniformized_transpose_norm_le {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (Ω : ℝ) (hΩ : 0 < Ω)
    (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) :
    ‖(P m z Ω)ᵀ‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  change (↑((Finset.univ : Finset (Fin q)).sup
    (fun b : Fin q => ∑ a : Fin q, ‖(P m z Ω)ᵀ b a‖₊)) : ℝ) ≤ 1
  norm_cast
  apply Finset.sup_le
  intro b hb
  change (∑ a : Fin q, ‖P m z Ω a b‖₊) ≤ (1 : NNReal)
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_sum, coe_nnNorm, NNReal.coe_one] using
    (uniformized_column_norm_le m z hz Ω hΩ hΩb b)

private theorem norm_exp_scalar_matrix {q : ℕ} [NeZero q] (Ω : ℝ) :
    ‖NormedSpace.exp ((-(Ω : ℂ)) • (1 : Matrix (Fin q) (Fin q) ℂ))‖ =
      Real.exp (-Ω) := by
  have heq :
      NormedSpace.exp ((-(Ω : ℂ)) • (1 : Matrix (Fin q) (Fin q) ℂ)) =
        Complex.exp (-(Ω : ℂ)) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal,
      Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rw [heq, norm_smul, norm_one, mul_one, Complex.norm_exp]
  simp

private theorem tilted_transpose_decomp {q R : ℕ} (m : Model q R)
    (z : ℂ) (Ω : ℝ) (hΩ : 0 < Ω) :
    (m.tilted z)ᵀ =
      (Ω : ℂ) • (P m z Ω)ᵀ + (-(Ω : ℂ)) •
        (1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext i j
  simp only [P, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp only
    have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
    field_simp
    ring
  · simp only [ite_eq_right hij]
    simp only [ite_eq_right (Ne.symm hij)]
    have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
    field_simp
    ring

theorem physical_semigroup_transpose_norm_le {q R : ℕ} [NeZero q] (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (Ω : ℝ) (hΩ : 0 < Ω)
    (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) :
    ‖NormedSpace.exp ((m.tilted z)ᵀ)‖ ≤ 1 := by
  let A : Matrix (Fin q) (Fin q) ℂ := (Ω : ℂ) • (P m z Ω)ᵀ
  let B : Matrix (Fin q) (Fin q) ℂ := (-(Ω : ℂ)) • 1
  have hcomm : Commute A B :=
    ((Commute.one_right ((P m z Ω)ᵀ)).smul_left (Ω : ℂ)).smul_right (-(Ω : ℂ))
  have hdecomp : (m.tilted z)ᵀ = A + B := tilted_transpose_decomp m z Ω hΩ
  have hexp : NormedSpace.exp ((m.tilted z)ᵀ) =
      NormedSpace.exp A * NormedSpace.exp B := by
    rw [hdecomp]
    exact Matrix.exp_add_of_commute A B hcomm
  have hAnorm : ‖A‖ ≤ Ω := by
    rw [show A = (Ω : ℂ) • (P m z Ω)ᵀ from rfl,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ]
    nlinarith [uniformized_transpose_norm_le m z hz Ω hΩ hΩb]
  have hAe : ‖NormedSpace.exp A‖ ≤ Real.exp Ω :=
    (norm_matrix_exp_le_exp_norm A).trans (Real.exp_le_exp.mpr hAnorm)
  have hBe : ‖NormedSpace.exp B‖ = Real.exp (-Ω) :=
    norm_exp_scalar_matrix Ω
  calc
    ‖NormedSpace.exp ((m.tilted z)ᵀ)‖ =
        ‖NormedSpace.exp A * NormedSpace.exp B‖ := congrArg norm hexp
    _ ≤ ‖NormedSpace.exp A‖ * ‖NormedSpace.exp B‖ := norm_mul_le _ _
    _ ≤ Real.exp Ω * Real.exp (-Ω) := by
      rw [hBe]
      exact mul_le_mul_of_nonneg_right hAe (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem physical_semigroup_root_norm_le {q R : ℕ} [NeZero q] (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (Ω : ℝ) (hΩ : 0 < Ω)
    (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (w : ℂ) (hw : w ∈ (NormedSpace.exp (m.tilted z)).charpoly.roots) :
    ‖w‖ ≤ 1 := by
  have hroot : (NormedSpace.exp (m.tilted z)).charpoly.IsRoot w :=
    (Polynomial.mem_roots (by exact (Matrix.charpoly_monic _).ne_zero)).mp hw
  have hrootT : (NormedSpace.exp ((m.tilted z)ᵀ)).charpoly.IsRoot w := by
    rw [Matrix.exp_transpose, Matrix.charpoly_transpose]
    exact hroot
  have hmem : w ∈ spectrum ℂ (NormedSpace.exp ((m.tilted z)ᵀ)) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootT
  have hball := spectrum.subset_closedBall_norm
    (NormedSpace.exp ((m.tilted z)ᵀ)) hmem
  have hnorm := physical_semigroup_transpose_norm_le m z hz Ω hΩ hΩb
  simpa only [Metric.mem_closedBall, dist_zero_right] using hball.trans hnorm

/-- No rate cap is required: for each finite physical model, an admissible
uniformization rate exists, and every time-one characteristic root lies in
the closed unit disk at every unit-circle Fourier parameter. -/
theorem physical_semigroup_roots_unit_disk {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∀ w ∈ (NormedSpace.exp (m.tilted z)).charpoly.roots, ‖w‖ ≤ 1 := by
  have hq : q ≠ 0 := by
    intro hzero
    subst q
    simpa using m.preparation_sum
  have : NeZero q := ⟨hq⟩
  have hexit_nonneg (b : Fin q) : 0 ≤ m.exitRate b := by
    unfold Model.exitRate
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro r hr
    exact m.rates_nonneg a b r
  let Ω : ℝ := 1 + ∑ b : Fin q, m.exitRate b
  have hΩ : 0 < Ω := by
    dsimp [Ω]
    have hsum : 0 ≤ ∑ b : Fin q, m.exitRate b :=
      Finset.sum_nonneg (fun b hb => hexit_nonneg b)
    linarith
  have hΩb (b : Fin q) : m.exitRate b ≤ Ω := by
    have hle : m.exitRate b ≤ ∑ a : Fin q, m.exitRate a :=
      Finset.single_le_sum (fun a ha => hexit_nonneg a) (Finset.mem_univ b)
    dsimp [Ω]
    linarith
  intro w hw
  exact physical_semigroup_root_norm_le m z hz Ω hΩ hΩb w hw
end RowNorm

/-- The physical marked generator supplies the exact binomial coefficient
bound used by the finite-sample residual estimate. -/
theorem physical_binomial_coeff_bound {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(NormedSpace.exp (m.tilted z)).charpoly.coeff n‖ ≤
      (q.choose n : ℝ) :=
  binomial_coeff_of_semigroup_roots m z
    (physical_semigroup_roots_unit_disk m z hz) n

end C153.Uniformization
