/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE32ScalarMatrix
public import LeanPool.C149.C003B.FiniteSpectralCoupling

/-!
# Tracial matrix scaling and block lifting

These lemmas compute entropy under scalar multiplication or block lifting and the matrix
logarithm of a scaled orthogonal projection.
-/

@[expose] public section

noncomputable section
open Matrix Unitary
open scoped MatrixOrder ComplexOrder Kronecker

namespace C149.DRE32TracialFunctional
open C003B.QuantumEntropy C003B.PositiveTrace C003B.UmegakiHessian
open C003B.SpectralBlockTrace C149.DRE32ScalarAnchor

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma spectralState_real_smul (U : unitary (Matrix n n ℂ)) (e : n → ℝ) (t : ℝ) :
    t • spectralState U e = spectralState U (fun i => t*e i) := by
  have hd : realDiagonal (fun i => t*e i) = t • realDiagonal e := by
    ext i j
    by_cases hij : i=j <;> simp [realDiagonal, hij, Complex.real_smul]
  rw [spectralState, spectralState, hd]
  let f := (conjStarAlgAut ℂ (Matrix n n ℂ) U).toAlgEquiv.toLinearMap
  exact ((f.restrictScalars ℝ).map_smul t (realDiagonal e)).symm

lemma traceEntropy_realDiagonal (e : n → ℝ) :
    traceEntropy (realDiagonal e) = ∑ i, e i*Real.log (e i) := by
  unfold traceEntropy matrixLog
  rw [cfc_realDiagonal]
  simp only [realDiagonal, diagonal_mul_diagonal, rTr, trace_diagonal,
    Complex.re_sum, Function.comp_apply, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Entropy scaling, with singular eigenvalues handled before applying log_mul.
This does not use the faithful-only matrixLog_real_smul API. -/
theorem traceEntropy_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (t : ℝ) (ht : 0 < t) :
    traceEntropy (t • A) = t*traceEntropy A + t*Real.log t*rTr A := by
  let U := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  have hs : A = spectralState U e := hA.spectral_theorem
  rw [hs, spectralState_real_smul, traceEntropy_spectralState,
    traceEntropy_spectralState, rTr_spectralState]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : e i=0
  · simp [hi]
  · rw [Real.log_mul ht.ne' hi]
    ring

theorem traceEntropy_blockLift (U : unitary (Matrix n n ℂ))
    (M : n → Matrix m m ℂ) (hM : ∀ i, (M i).IsHermitian) :
    traceEntropy (blockLift U M) = ∑ i, traceEntropy (M i) := by
  unfold traceEntropy
  rw [matrixLog_blockLift U M hM, blockLift_mul, rTr_blockLift]

/-- Exact supported log of a positive scalar times an orthogonal projection.
The kernel value is literally log 0=0; no invertibility premise is inserted. -/
theorem matrixLog_smul_projection {P : Matrix n n ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (t : ℝ) (ht : 0 < t) :
    matrixLog (t • P) = Real.log t • P := by
  let U := hP.eigenvectorUnitary
  let e := hP.eigenvalues
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hs : P = spectralState U e := hP.spectral_theorem
  have hd : realDiagonal e * realDiagonal e = realDiagonal e := by
    apply φ.injective
    rw [map_mul]
    change spectralState U e * spectralState U e = spectralState U e
    rw [← hs]
    exact hPP
  have he (i : n) : e i=0 ∨ e i=1 := by
    have hh := congrArg (fun A : Matrix n n ℂ => (A i i).re) hd
    have hi : e i*e i=e i := by
      simpa [realDiagonal, diagonal_mul_diagonal, Complex.mul_re] using hh
    have hz : e i*(e i-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (by linarith)
  rw [hs, spectralState_real_smul, matrixLog_spectralState,
    spectralState_real_smul]
  unfold spectralState
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    rcases he i with hi | hi
    · simp [realDiagonal, hi]
    · simp only [realDiagonal, diagonal_apply_eq, Function.comp_apply, hi]
      rw [Real.log_mul ht.ne' one_ne_zero, Real.log_one, add_zero, mul_one]
  · simp [realDiagonal, hij]

end C149.DRE32TracialFunctional
