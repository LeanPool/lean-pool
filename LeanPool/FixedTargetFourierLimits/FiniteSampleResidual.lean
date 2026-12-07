/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleCH
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Matrix.Normed

/-! Finite Sample Residual for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix Polynomial Finset
open scoped Matrix.Norms.Operator BigOperators

namespace C153.FiniteSampleResidual
open C153.FiniteSampleCH

/-- The literal marked generator is conservative at z=1, including counted
self transitions, in the source's column convention. -/
theorem tilted_one_column_sum_zero {q R : ℕ} (m : Model q R) (b : Fin q) :
    ∑ a, m.tilted 1 a b = 0 := by
  simp only [Model.tilted, _root_.one_zpow, mul_one, Finset.sum_sub_distrib]
  simp [Model.exitRate]

private theorem choose_tail_sum (q : ℕ) :
    (∑ n ∈ Finset.range q, (q.choose (n + 1) : ℝ)) = (2 : ℝ) ^ q - 1 := by
  have hnat := Nat.sum_range_choose q
  rw [show q + 1 = 1 + q by omega, Finset.sum_range_add] at hnat
  simp only [Finset.sum_range_one] at hnat
  simp only [Nat.choose_zero_right] at hnat
  have hreal : (1 : ℝ) +
      (∑ n ∈ Finset.range q, (q.choose (1 + n) : ℝ)) = (2 : ℝ) ^ q := by
    exact_mod_cast hnat
  have hsum :
      (∑ n ∈ Finset.range q, (q.choose (n + 1) : ℝ)) =
      ∑ n ∈ Finset.range q, (q.choose (1 + n) : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.add_comm]
  rw [hsum]
  linarith

/-- The finite-sample determinant residual is an *exact* combination of
physical endpoint errors, with the genuine one-time preparation. This uses
the accepted Cayley-Hamilton theorem and no conditional contraction input. -/
theorem physical_sample_residual_identity {q R : ℕ}
    (m : Model q R) (z T : ℂ) :
    let M := NormedSpace.exp (m.tilted z)
    (Matrix.scalar (Fin q) T - M).det =
      ∑ n ∈ Finset.range (q + 1),
        M.charpoly.coeff n * (T ^ n - m.endpoint z n) := by
  intro M
  have hdeg : M.charpoly.natDegree < q + 1 := by simp
  have heval : M.charpoly.eval T =
      ∑ n ∈ Finset.range (q + 1), M.charpoly.coeff n * T ^ n := by
    exact Polynomial.eval_eq_sum_range' hdeg T
  have hCH := m.physical_sample_CH z
  dsimp only at hCH
  change (∑ n ∈ Finset.range (q + 1),
    M.charpoly.coeff n * m.endpoint z n) = 0 at hCH
  rw [← Matrix.eval_charpoly M T, heval]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hCH, sub_zero]

/-- An unconditional weighted determinant-error estimate for the genuine
projected endpoint samples. No spectral or contractivity estimate is hidden. -/
theorem physical_sample_residual_weighted {q R : ℕ}
    (m : Model q R) (z T : ℂ) :
    let M := NormedSpace.exp (m.tilted z)
    ‖(Matrix.scalar (Fin q) T - M).det‖ ≤
      ∑ n ∈ Finset.range (q + 1),
        ‖M.charpoly.coeff n‖ * ‖T ^ n - m.endpoint z n‖ := by
  intro M
  rw [physical_sample_residual_identity m z T]
  calc
    ‖∑ n ∈ Finset.range (q + 1),
        M.charpoly.coeff n * (T ^ n - m.endpoint z n)‖ ≤
      ∑ n ∈ Finset.range (q + 1),
        ‖M.charpoly.coeff n * (T ^ n - m.endpoint z n)‖ := by
          exact norm_sum_le _ _
    _ = ∑ n ∈ Finset.range (q + 1),
        ‖M.charpoly.coeff n‖ * ‖T ^ n - m.endpoint z n‖ := by
          simp only [norm_mul]

/-- The source's exact `(2^q-1)e` constant follows from genuine physical
sample errors and the separately stated binomial coefficient bound. The
binomial bound must later come from Fourier contraction; it is not smuggled
into the endpoint model. -/
theorem physical_sample_residual_of_coeff_bound {q R : ℕ}
    (m : Model q R) (z T : ℂ) (e : ℝ) (_he : 0 ≤ e)
    (hcoeff : ∀ n ∈ Finset.range (q + 1),
      ‖(NormedSpace.exp (m.tilted z)).charpoly.coeff n‖ ≤ (q.choose n : ℝ))
    (happrox : ∀ n ∈ Finset.range (q + 1), n ≠ 0 →
      ‖T ^ n - m.endpoint z n‖ ≤ e) :
    ‖(Matrix.scalar (Fin q) T - NormedSpace.exp (m.tilted z)).det‖ ≤
      ((2 : ℝ) ^ q - 1) * e := by
  let M := NormedSpace.exp (m.tilted z)
  have hzero : ‖M.charpoly.coeff 0‖ * ‖T ^ 0 - m.endpoint z 0‖ = 0 := by
    simp [m.endpoint_zero]
  have hsplit :
      (∑ n ∈ Finset.range (q + 1),
        ‖M.charpoly.coeff n‖ * ‖T ^ n - m.endpoint z n‖) =
      ∑ n ∈ Finset.range q,
        ‖M.charpoly.coeff (n + 1)‖ *
          ‖T ^ (n + 1) - m.endpoint z (n + 1)‖ := by
    rw [show q + 1 = 1 + q by omega, Finset.sum_range_add]
    simp only [Finset.sum_range_one, hzero, zero_add]
    congr 1
    funext n
    rw [Nat.add_comm]
  calc
    ‖(Matrix.scalar (Fin q) T - M).det‖ ≤
        ∑ n ∈ Finset.range (q + 1),
          ‖M.charpoly.coeff n‖ * ‖T ^ n - m.endpoint z n‖ :=
      physical_sample_residual_weighted m z T
    _ = ∑ n ∈ Finset.range q,
        ‖M.charpoly.coeff (n + 1)‖ *
          ‖T ^ (n + 1) - m.endpoint z (n + 1)‖ := hsplit
    _ ≤ ∑ n ∈ Finset.range q, (q.choose (n + 1) : ℝ) * e := by
      apply Finset.sum_le_sum
      intro n hn
      have hnlt : n < q := Finset.mem_range.mp hn
      have hmem : n + 1 ∈ Finset.range (q + 1) := by
        simp only [Finset.mem_range]
        omega
      calc
        ‖M.charpoly.coeff (n + 1)‖ *
            ‖T ^ (n + 1) - m.endpoint z (n + 1)‖ ≤
            (q.choose (n + 1) : ℝ) *
              ‖T ^ (n + 1) - m.endpoint z (n + 1)‖ :=
          mul_le_mul_of_nonneg_right (hcoeff (n + 1) hmem) (norm_nonneg _)
        _ ≤ (q.choose (n + 1) : ℝ) * e :=
          mul_le_mul_of_nonneg_left (happrox (n + 1) hmem (by omega))
            (Nat.cast_nonneg _)
    _ = ((2 : ℝ) ^ q - 1) * e := by
      rw [← Finset.sum_mul, choose_tail_sum]


end C153.FiniteSampleResidual
