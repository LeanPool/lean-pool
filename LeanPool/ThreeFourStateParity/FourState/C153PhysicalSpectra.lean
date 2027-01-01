/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153FourStateStationary

public import Mathlib.Analysis.Complex.SqrtDeriv
/-! # Exact scalar spectra of the physical C153 witness -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal Matrix.Norms.Operator

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

private theorem exp_mul_eigen {X P : M₂} {v : ℂ} (h : X * P = v • P) :
    NormedSpace.exp X * P = Complex.exp v • P := by
  have hp (n : ℕ) : X ^ n * P = v ^ n • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, h, smul_smul, ← pow_succ]
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).mul_right P
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) v).smul_const P
  rw [Complex.exp_eq_exp_ℂ]
  simp only [Algebra.smul_mul_assoc, hp, smul_smul] at h₁
  exact h₁.unique h₂

/-- For a literal centered two-state matrix, construct both spectral
projections and sum the two exponential contributions. -/
theorem observe_centered_exp {K : M₂} {w : ℂ} (hw : w ≠ 0)
    (hK : K * K = w ^ 2 • (1 : M₂)) (r c : ℂ) (p : ℝ) :
    observe p (NormedSpace.exp (r • (K - c • (1 : M₂)))) =
      (1 + observe p K / w) / 2 * Complex.exp (r * (w - c)) +
      (1 - observe p K / w) / 2 * Complex.exp (r * (-w - c)) := by
  let P : M₂ := (2 : ℂ)⁻¹ • ((1 : M₂) + w⁻¹ • K)
  let Q : M₂ := (2 : ℂ)⁻¹ • ((1 : M₂) - w⁻¹ • K)
  let X : M₂ := r • (K - c • (1 : M₂))
  have hww : w⁻¹ * w ^ 2 = w := by field_simp
  have hi : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hP : K * P = w • P := by
    simp only [P, Algebra.mul_smul_comm, mul_add, mul_one, hK, smul_smul, hww]
    rw [mul_comm w ((2 : ℂ)⁻¹), ← smul_smul]
    congr 1
    rw [smul_add, smul_smul, hi, one_smul, add_comm]
  have hQ : K * Q = (-w) • Q := by
    simp only [Q, Algebra.mul_smul_comm, mul_sub, mul_one, hK, smul_smul, hww]
    rw [mul_comm (-w) ((2 : ℂ)⁻¹), ← smul_smul]
    congr 1
    rw [smul_sub, smul_smul, neg_mul, hi, neg_one_smul, neg_smul]
    abel
  have hsum : P + Q = 1 := by
    dsimp [P, Q]
    rw [← smul_add]
    have h : (1 : M₂) + w⁻¹ • K + ((1 : M₂) - w⁻¹ • K) =
        (2 : ℂ) • (1 : M₂) := by rw [two_smul]; abel
    rw [h, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hXP : X * P = (r * (w - c)) • P := by
    simp only [X, Algebra.smul_mul_assoc, sub_mul, hP, one_mul]
    rw [← sub_smul, smul_smul]
  have hXQ : X * Q = (r * (-w - c)) • Q := by
    simp only [X, Algebra.smul_mul_assoc, sub_mul, hQ, one_mul]
    rw [← sub_smul, smul_smul]
  have hobs : observe p (1 : M₂) = 1 := by simp [observe, bitWeight]
  have ha : observe p P = (1 + observe p K / w) / 2 := by
    change observeCLM p P = _
    simp only [P, map_smul, map_add, observeCLM_apply, hobs, smul_eq_mul]
    ring
  have hb : observe p Q = (1 - observe p K / w) / 2 := by
    change observeCLM p Q = _
    simp only [Q, map_smul, map_sub, observeCLM_apply, hobs, smul_eq_mul]
    ring
  change observeCLM p (NormedSpace.exp X) = _
  conv_lhs =>
    rw [← mul_one (NormedSpace.exp X), ← hsum, mul_add,
      exp_mul_eigen hXP, exp_mul_eigen hXQ]
  simp only [map_add, map_smul, observeCLM_apply, ha, hb, smul_eq_mul]
  ring

/-- The actual fast root in (D.5), with the branch continuous at 1. -/
def fastRoot (p : ℝ) (z : ℂ) : ℂ := Complex.sqrt (1 + 4 * (p * (1 - p) : ℂ) * (z ^ 2 - 1))

/-- Literal D.5 coefficient, in terms of the corresponding exact root. -/
def fastEta (p : ℝ) (z w : ℂ) : ℂ := ((1 + 4 * (p * (1 - p) : ℂ) * (z - 1)) / w - 1) / 2

/-- The fast branch-normalized exponent for total attempt rate a. -/
def fastLead (a : ℝ) (w : ℂ) : ℂ := (a : ℂ) / 2 * (w - 1)

private def fastCentered (p : ℝ) (z : ℂ) : M₂ := (2 : ℂ) • resetMatrix p z - 1

private theorem fastCentered_square (p : ℝ) (z w : ℂ)
    (hw : w ^ 2 = 1 + 4 * (p * (1 - p) : ℂ) * (z ^ 2 - 1)) :
    fastCentered p z * fastCentered p z = w ^ 2 • (1 : M₂) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, fastCentered, resetMatrix, attemptMark,
      bitWeight, hw, Matrix.one_apply] <;> ring

private theorem observe_fastCentered (p : ℝ) (z : ℂ) :
    observe p (fastCentered p z) = 1 + 4 * (p * (1 - p) : ℂ) * (z - 1) := by
  simp [observe, fastCentered, resetMatrix, attemptMark, bitWeight,
    Matrix.one_apply]
  ring

/-- Exact D.5 scalar exponential formula for the actual fast law, derived
from the previously verified physical reset generator rather than assumed. -/
theorem fastLaw_physical_spectra {h M : ℝ≥0} (hh : 0 < h) (hM : 0 < M) (t : ℝ≥0)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : w ≠ 0)
    (hw₂ : w ^ 2 = 1 + 4 * (((h : ℝ) / ((h : ℝ) + M) : ℝ) : ℂ) *
      (1 - (((h : ℝ) / ((h : ℝ) + M) : ℝ) : ℂ)) * (z ^ 2 - 1)) :
    let p := (h : ℝ) / ((h : ℝ) + M)
    let a := (h : ℝ) + M
    massFourier z hz (fastLaw h M t) =
      (1 + fastEta p z w) * Complex.exp ((t : ℝ) * fastLead a w) -
      fastEta p z w * Complex.exp ((t : ℝ) * (fastLead a w - (a : ℂ) * w)) := by
  dsimp only
  let p := (h : ℝ) / ((h : ℝ) + M)
  let a := (h : ℝ) + M
  have ha : a ≠ 0 := ne_of_gt (add_pos (by exact_mod_cast hh) (by exact_mod_cast hM))
  have hw' : w ^ 2 = 1 + 4 * (p * (1 - p) : ℂ) * (z ^ 2 - 1) := by
    simpa [p, mul_assoc] using hw₂
  have hx : ((t : ℝ) : ℂ) • fastGenerator h M z =
      (((t : ℝ) : ℂ) * (a : ℂ) / 2) • (fastCentered p z - (1 : ℂ) • (1 : M₂)) := by
    rw [fastGenerator_eq_attempts ha]
    simp only [smul_smul, one_smul, fastCentered]
    dsimp only [a]
    module
  rw [fastLaw_fourier_eq_physical hh hM z hz, hx,
    observe_centered_exp hw (fastCentered_square p z w hw'), observe_fastCentered]
  unfold fastLead fastEta
  dsimp only [a]
  ring_nf

/-- Slow dominant exponent in Appendix D, on the branch of sqrt(z) at 1. -/
def slowLead (w : ℂ) : ℂ := (Real.pi : ℂ) * (w - 1)

/-- True slow observation amplitude minus one. -/
def slowEta (z w : ℂ) : ℂ := ((1 + z) / (2 * w) - 1) / 2

private theorem slowKernel_square (z : ℂ) : slowKernel z * slowKernel z = z • (1 : M₂) := by
  ext i j
  cases i <;> cases j <;> simp [slowKernel, Matrix.mul_apply]

private theorem observe_slowKernel (z : ℂ) : observe (1 / 2) (slowKernel z) = (1 + z) / 2 := by
  simp [observe, slowKernel, bitWeight]
  ring

/-- Exact D.3 scalar observation of the checked slow alternating generator. -/
theorem slowLaw_physical_spectra (t : ℝ≥0) {z w : ℂ} (hz : ‖z‖ = 1)
    (hw : w ≠ 0) (hw₂ : w ^ 2 = z) :
    massFourier z hz (slowLaw t) =
      (1 + slowEta z w) * Complex.exp ((t : ℝ) * slowLead w) -
      slowEta z w * Complex.exp ((t : ℝ) * (slowLead w - 2 * (Real.pi : ℂ) * w)) := by
  have hx : ((t : ℝ) : ℂ) • slowGenerator Real.pi z =
      (((t : ℝ) : ℂ) * (Real.pi : ℂ)) • (slowKernel z - (1 : ℂ) • (1 : M₂)) := by
    rw [slowGenerator_eq_attempts, smul_smul, one_smul]
  have hs : slowKernel z * slowKernel z = w ^ 2 • (1 : M₂) := by rw [slowKernel_square, hw₂]
  rw [slowLaw_fourier_eq_physical t hz, hx, observe_centered_exp hw hs, observe_slowKernel]
  unfold slowEta slowLead
  ring_nf

/-- The fast branch requires no numerical witness: at z = 1, its exact
square root and branch are both one. -/
@[simp] theorem fastRoot_one (p : ℝ) : fastRoot p 1 = 1 := by simp [fastRoot]

theorem fastRoot_sq (p : ℝ) (z : ℂ) :
    fastRoot p z ^ 2 = 1 + 4 * (p * (1 - p) : ℂ) * (z ^ 2 - 1) := by
  unfold fastRoot Complex.sqrt
  exact Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)

end C153.SharpWitness
