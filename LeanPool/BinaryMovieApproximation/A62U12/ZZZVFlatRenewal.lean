/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZUClockGreen
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Full physical backward semigroup: the first resolved change of register
separates its two noncommuting parts. The no-boundary propagator is the
block exponential of the individual killed branches. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Palm A62U12.Physical NormedSpace Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator
variable {Y : Type*} [Fintype Y] [DecidableEq Y]
theorem duhamel (S R : Mat Y) (t : ℝ) :
    exp (t • (S+R))=exp (t • S)+(∫ s in 0..t,exp (s • S)*R*exp ((t-s) • (S+R))) := by
  let Q := S+R
  let F (s : ℝ) := exp (s • S)*exp ((t-s) • Q)
  have hd (s : ℝ) : HasDerivAt F (-(exp (s • S)*R*exp ((t-s) • Q))) s := by
    have h₁ := hasDerivAt_exp_smul_const S s
    have h₂ := (hasDerivAt_exp_smul_const' Q (t-s)).scomp s ((hasDerivAt_id s).const_sub t)
    convert h₁.mul h₂ using 1
    all_goals first | rfl | (simp [Q, add_mul, mul_add, mul_assoc]; rfl)
  have hc : Continuous (fun s : ℝ => exp (s • S)*R*exp ((t-s) • Q)) := by
    have c₁ : Continuous (fun s : ℝ => exp (s •
      S)) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const S s).continuousAt
    have c₂ : Continuous (fun s : ℝ => exp (s •
      Q)) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const Q s).continuousAt
    exact (c₁.mul continuous_const).mul (c₂.comp (continuous_const.sub continuous_id))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun s _ => hd
    s) (hc.neg.intervalIntegrable _ _)
  replace h : -∫ (x : ℝ) in 0..t, exp (x • S) * R * exp ((t - x) • S + (t - x) •
      R) = exp (t • S) - exp (t • S + t • R) := by
    simpa [F,Q,intervalIntegral.integral_neg] using h
  have h' := congrArg Neg.neg h
  simp only [neg_neg,neg_sub] at h'
  simp only [smul_add]
  rw [h']
  abel
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype
    L] [DecidableEq L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)] (A : Machine W M L X)
/-- Type of internal states for the branch indexed by a register state and level. -/
abbrev Fiber (s : W × L) := X (A.mark s.1) s.2
/-- Block-diagonal generator describing motion without register crossings. -/
def Sblock : Mat (Site A) := blockDiagonal' (fun s : W×L => doobQ (A.D (A.mark s.1) s.2))
/-- Matrix of the rates of crossing to a new register and branch. -/
def Eblock : Mat (Site A) := Matrix.of (cross A)
/-- Full site generator formed from physical transition rates and their negative row sums. -/
def full : Mat (Site A) := fun x y => physical A x y-(if x=y then ∑ z,physical A x z else 0)
omit [∀ m : M, (l : L) → DecidableEq (X m l)] in
theorem block_test (D : (s : W × L) → Mat (Fiber A s)) (v : Site A → ℝ) (s : W × L) (i :
    Fiber A s) :
    testM (blockDiagonal' D) v ⟨s,i⟩=testM (D s) (fun j => v ⟨s,j⟩) i := by
  simp only [testM,Fintype.sum_sigma]
  rw [Finset.sum_eq_single s]
  · simp only [blockDiagonal'_apply_eq]
  · intro r _ h;apply Finset.sum_eq_zero;intro j _;simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
  · simp
theorem full_split : full A=Sblock A+Eblock A := by
  have eqf (v : Site A→ℝ) (x : Site A) : testM (full A) v x=testM (Sblock A+Eblock A) v x := by
    have a := generator_row A v x
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at a
    simp only [full,testM,sub_mul,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
        ite_true,Finset.sum_sub_distrib,a,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    rcases x with ⟨⟨u,l⟩,i⟩
    change A.gen _ _ _ _=testM (Sblock A) v _+∑ y,cross A _ y*v y
    rw [Sblock,block_test,killed_action,cross_row]
    unfold Machine.gen;ring
  ext x y
  simpa [testM,mul_ite] using eqf (fun z => if z=y then 1 else 0) x
theorem silent_semigroup (t : ℝ) :
    exp (t • Sblock A)=blockDiagonal' (fun s : W×L => exp (t • doobQ (A.D (A.mark s.1) s.2))) := by
  rw [Sblock, ← blockDiagonal'_smul, Matrix.exp_blockDiagonal']
  apply congrArg blockDiagonal'
  funext s
  exact Pi.coe_exp _ s
theorem first_boundary (t : ℝ) :
    exp (t • full A)=exp (t • Sblock A)+∫ s in 0..t,exp (s • Sblock A)*Eblock A*exp ((t-s) • full
      A) := by
  rw [full_split];exact duhamel ..
end A62U12.Path
