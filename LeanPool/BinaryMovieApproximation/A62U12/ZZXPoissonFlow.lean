/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZHFiniteEndpoint
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Exact finite semigroups for wrapped Poisson translations. The analytic
exponential is that of a real finite matrix, not a postulated transition row. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open Matrix NormedSpace A62U12.Accuracy
open scoped Matrix.Norms.Operator NNReal
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Real square matrix on the finite state space. -/
abbrev Mat (X : Type*) := Matrix X X ℝ
/-- Apply a real matrix to a state observable by summing over the destination state. -/
def testM (A : Mat X) (f : X → ℝ) (x : X) := ∑ y,A x y*f y
omit [DecidableEq X] in
theorem test_mul (A B : Mat X) (f : X → ℝ) (x : X) :
    testM (A*B) f x=testM A (testM B f) x := by
  simp only [testM,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
theorem scalar_exp (r : ℝ) : exp (r • (1 : Mat X)) = Real.exp r • (1 : Mat X) := by
  have diagonal_scalar (a : ℝ) : Matrix.diagonal (fun _ : X => a) = a • (1 : Mat X) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [← diagonal_scalar r, ← diagonal_scalar (Real.exp r), Matrix.exp_diagonal, Pi.exp_def,
    ← Real.exp_eq_exp_ℝ]
theorem exp_shift (A : Mat X) (r : ℝ) :
    exp (A+r • (1 : Mat X))=Real.exp r • exp A := by
  rw [Matrix.exp_add_of_commute A _ ((Commute.one_right A).smul_right r),
    scalar_exp, mul_smul_comm, mul_one]
theorem exp_time_add (A : Mat X) (s t : ℝ) :
    exp ((s+t) • A) = exp (s • A)*exp (t • A) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
variable [AddCommGroup X]
/-- Permutation matrix for adding the fixed displacement `d`. -/
def shiftM (d : X) : Mat X := fun x y => if x+d=y then 1 else 0
theorem shift_mul (a b : X) : shiftM a * shiftM b = shiftM (a+b) := by
  ext x y; simp only [Matrix.mul_apply,shiftM,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,add_assoc]
theorem shift_pow (d : X) (n : ℕ) : shiftM d ^ n = shiftM (n • d) := by
  induction n with
  | zero => ext x y; simp [shiftM,Matrix.one_apply]
  | succ n ih => rw [pow_succ,ih,shift_mul,succ_nsmul]
theorem test_shift (d : X) (f : X → ℝ) (x : X) : testM (shiftM d) f x=f (x+d) := by
  simp [testM,shiftM,ite_mul]
theorem directed_poisson (u : ℝ≥0) (d : X) (f : X → ℝ) (x : X) :
    testM (exp ((u:ℝ) • (shiftM d - 1))) f x =
      ∑' n : ℕ, pm u n * f (x+n • d) := by
  have hs := exp_series_hasSum_exp' (𝕂:=ℝ) ((u:ℝ) • shiftM d)
  have he (y : X) := (Pi.hasSum.mp (Pi.hasSum.mp hs x) y).mul_right (f y)
  have h := (hasSum_sum (s:=Finset.univ) (fun y _ => he y)).mul_left (Real.exp (-(u:ℝ)))
  rw [show (u:ℝ) • (shiftM d-1)=(u:ℝ) • shiftM d+(-(u:ℝ)) • (1 :
    Mat X) by rw [smul_sub,neg_smul,sub_eq_add_neg],
    exp_shift]
  have hscl (a : ℝ) (A : Mat X) : testM (a • A) f x = a*testM A f x := by
    simp only [testM,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [hscl]
  symm;apply HasSum.tsum_eq
  convert h using 1 <;> try rfl
  funext n
  simp only [smul_pow,shift_pow,Matrix.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum]
  rw [show (∑ y, shiftM (n • d) x y * f y)=f (x+n • d) from test_shift ..]
  unfold pm;ring
/-- Generator of the two biased shifts, with rates `2q` forwards and `q` backwards. -/
def bias (q : ℝ) (d : X) : Mat X := (2*q) • (shiftM d-1) + q • (shiftM (-d)-1)
theorem biased_poisson (q t : ℝ≥0) (d : X) (f : X → ℝ) (x : X) :
    testM (exp ((t:ℝ) • bias q d)) f x =
    pairMean (2*(q*t)) (q*t) (fun n m => f (x+n • d+m • (-d))) := by
  have comm : Commute (shiftM d) (shiftM (-d)) := by
    change _ * _ = _ * _;rw [shift_mul,shift_mul,add_comm]
  have c := ((comm.sub_right (Commute.one_right _)).sub_left (Commute.one_left _))
  rw [show (t:ℝ) • bias q d = ((2*(q*t) : ℝ≥0):ℝ) • (shiftM d-1)+((q*t:ℝ≥0):ℝ) • (shiftM (-d)-1) by
    simp only [bias,smul_add,smul_smul,NNReal.coe_mul,NNReal.coe_ofNat];congr 2 <;> ring,
    Matrix.exp_add_of_commute _ _
      ((c.smul_left (↑(2 * (q * t)) : ℝ)).smul_right (↑(q * t) : ℝ)),
    test_mul, directed_poisson]
  simp only [directed_poisson,pairMean]
end A62U12.Flow
