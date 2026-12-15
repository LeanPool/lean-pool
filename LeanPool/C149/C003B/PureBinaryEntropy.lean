/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.PureBinaryCQ
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Binary pure-CQ entropy potentials and their scalar derivatives. -/

@[expose] public section


noncomputable section
open scoped MatrixOrder ComplexOrder
open Matrix Unitary
namespace C003B.PureBinaryCQ
open QuantumEntropy PositiveTrace UmegakiHessian

/-- Trace entropy of the binary pure-CQ output. -/
def outputPotential (v p : ℝ) : ℝ := traceEntropy (omega v p)
/-- Trace entropy of the binary input probability vector. -/
def inputPotential (p : ℝ) : ℝ := p*Real.log p + (1-p)*Real.log (1-p)
/-- The first derivative of the binary input potential. -/
def inputFirst (p : ℝ) : ℝ := Real.log p-Real.log (1-p)
/-- The first derivative of the binary output potential. -/
def outputFirst (v p : ℝ) : ℝ := (1-v^2)*(2*p-1)*logSlope (radius v p)

lemma omega_affine (v p : ℝ) : affinePath (pureOne v) (delta v) p = omega v p := by
  simp only [affinePath,delta,omega,TracialBinaryCQ.omega,smul_sub,sub_smul,one_smul]
  abel

lemma delta_isHermitian (v : ℝ) : (delta v).IsHermitian := by
  have h1 : (pureOne v).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pureOne]
  have h0 : pureZero.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pureZero]
  exact h0.sub h1

lemma delta_omega_trace (v p : ℝ) (hv2 : v ^ 2 ≤ 1) :
    rTr (delta v * omega v p) = (1-v^2)*(2*p-1) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hv2)
  rw [omega_entries]
  simp [rTr, delta, pureZero, pureOne, Matrix.trace, Fin.sum_univ_two,
    Complex.mul_re, -Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination -2*v^2*(1-p)*hs

lemma logSlope_eq_artanh (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    logSlope r = 2*Real.artanh r/r := by
  rw [Real.artanh_eq_half_log (show r ∈ Set.Icc (-1:ℝ) 1 by constructor <;> linarith)]
  unfold logSlope
  rw [Real.log_div (by linarith : (1+r:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by linarith : (1-r:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by linarith : (1+r:ℝ) ≠ 0) (by linarith : (1-r:ℝ) ≠ 0)]
  ring

lemma hasDerivAt_outputPotential (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (outputPotential v) (outputFirst v p) p := by
  have hP := omega_posDef v p hv hv1 hp hp1
  have hA : (pureOne v).IsHermitian := by
    simpa [omega,TracialBinaryCQ.omega] using omega_isHermitian v 0
  have hd := hasDerivAt_traceEntropy_affinePath (pureOne v) (delta v) hA
    (delta_isHermitian v) p (by rwa [omega_affine])
  simp only [omega_affine] at hd
  convert hd using 1
  · rfl
  · rw [matrixLog_omega v p hv hv1 hp hp1,mul_add,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_one,rTr_add,rTr_real_smul,rTr_real_smul,
      show rTr (delta v)=0 from by simpa [rTr] using congrArg Complex.re (delta_trace v),
      delta_omega_trace v p (by nlinarith)]
    unfold outputFirst
    ring

lemma hasDerivAt_inputPotential (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt inputPotential (inputFirst p) p := by
  have h := ((hasDerivAt_id p).mul (Real.hasDerivAt_log hp.ne')).add
    (((hasDerivAt_id p).const_sub 1).mul
      (((hasDerivAt_id p).const_sub 1).log (by change 1-p ≠ 0; linarith)))
  simp only [id_eq] at h
  convert h using 1
  · rfl
  · unfold inputFirst
    field_simp [hp.ne',show 1-p ≠ 0 by linarith]
    ring

lemma hasDerivAt_inputFirst (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt inputFirst (1/(p*(1-p))) p := by
  have h := (Real.hasDerivAt_log hp.ne').sub
    (((hasDerivAt_id p).const_sub 1).log (by change 1-p ≠ 0; linarith))
  simp only [id_eq] at h
  convert h using 1
  · rfl
  · field_simp [hp.ne',show 1-p ≠ 0 by linarith]
    ring

lemma hasDerivAt_radius (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (radius v) (2*(1-v^2)*(2*p-1)/radius v p) p := by
  have h := ((((hasDerivAt_id p).const_mul (4*(1-v^2))).mul
    ((hasDerivAt_id p).const_sub 1)).const_sub 1).sqrt
      (show 1-4*(1-v^2)*p*(1-p) ≠ 0 by
        have hr := radius_sq v p hv hv1 hp hp1
        have hp := radius_pos v p hv hv1 hp hp1
        nlinarith)
  simp only [id_eq, Pi.mul_apply] at h
  convert h using 1
  · rfl
  · change _ = _ / (2 * radius v p)
    field_simp
    ring

lemma hasDerivAt_logSlope (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt logSlope ((2*r/(1-r^2) -
      (Real.log ((1+r)/2)-Real.log ((1-r)/2)))/r^2) r := by
  have hu := ((((hasDerivAt_id r).const_add 1).div_const 2).log (by dsimp only [id_eq]; positivity))
  have hl := ((((hasDerivAt_id r).const_sub 1).div_const 2).log (by dsimp only [id_eq]; linarith))
  have h := (hu.sub hl).div (hasDerivAt_id r) hr.ne'
  simp only [id_eq, Pi.sub_apply] at h
  convert h using 1
  · rfl
  · field_simp [hr.ne', show 1 - r ≠ 0 by linarith, show 1 + r ≠ 0 by linarith,
      show 1 - r ^ 2 ≠ 0 by nlinarith]
    ring

end C003B.PureBinaryCQ
