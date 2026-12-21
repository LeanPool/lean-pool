/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZXPoissonFlow
public import LeanPool.BinaryMovieApproximation.A62U12.ZLRegisterStationary

/-! Finite-clock Doob conditioning at every time. The generator is taken
from the actual compensated rates and exit, not a hypothetical kernel. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open Matrix NormedSpace A62U12.Palm
open scoped Matrix.Norms.Operator
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Clock generator obtained by subtracting the identity from its kernel and scaling by its
rate. -/
def clockQ (C : Clock X) : Mat X := C.rate • ((Matrix.of C.K : Mat X)-1)
theorem test_clock (C : Clock X) (f : X → ℝ) (x : X) :
    testM (clockQ C) f x=f x-C.res f x := by
  simp only [clockQ,testM,Clock.res,act,Matrix.smul_apply,Matrix.sub_apply,Matrix.of_apply,
    smul_eq_mul,mul_assoc,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [Matrix.one_apply,ite_mul];ring
/-- Conjugate entries by multiplying by the destination potential and dividing by the source
potential. -/
def gauge (h : X → ℝ) (A : Mat X) : Mat X := fun x y => A x y*h y/h x
/-- Ring homomorphism implementing matrix conjugation by a strictly positive potential. -/
def gaugeHom (h : X → ℝ) (pos : ∀ x, 0 < h x) : Mat X →+* Mat X where
  toFun := gauge h
  map_one' := by ext x y;by_cases e : x=y <;> simp [gauge,Matrix.one_apply,e,(pos _).ne']
  map_zero' := by ext x y;simp [gauge]
  map_add' A B := by ext x y;simp [gauge,Matrix.add_apply,add_mul,add_div]
  map_mul' A B := by
    ext x y;simp only [gauge,Matrix.mul_apply,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl;intro z _;field_simp [(pos z).ne']
theorem gauge_exp (h : X → ℝ) (pos : ∀ x, 0 < h x) (A : Mat X) :
    exp (gauge h A)=gauge h (exp A) := by
  apply (map_exp (gaugeHom h pos) _ A).symm
  apply continuous_matrix;intro x y;change Continuous (fun A : Mat X => A x y*h y/h x);fun_prop
/-- Generator of the conditioned branch, including loss of mass through its exit rate. -/
def doobQ (D : Branch X) : Mat X := fun x y =>
  D.inside x y - (if x=y then (∑ j,D.inside x j)+D.exit x else 0)
omit [DecidableEq X] in
theorem rate_budget (D : Branch X) (x : X) :
    (∑ j,D.inside x j)+D.exit x=1+D.rate := by
  have h := D.harmonic x
  simp only [Clock.res,act] at h
  simp only [Branch.inside,tilt,Branch.exit,mul_div_assoc',←Finset.sum_div,←Finset.mul_sum]
  field_simp [(D.pos x).ne'];linear_combination -h
theorem physical_gauge (D : Branch X) :
    doobQ D=gauge D.h (clockQ D.toClock-1) := by
  ext x y;rw [doobQ,rate_budget];by_cases e : x=y
  · subst y;simp [gauge,clockQ,Branch.inside,tilt];field_simp [(D.pos x).ne'];ring
  · simp [gauge,clockQ,Branch.inside,tilt,e];ring
theorem killed_transition (D : Branch X) (t : ℝ) (x y : X) :
    exp (t • doobQ D) x y=Real.exp (-t)*exp (t • clockQ D.toClock) x y*D.h y/D.h x := by
  have e : t • doobQ D=gauge D.h (t • clockQ D.toClock+(-t) • 1) := by
    rw [physical_gauge];ext i j;simp [gauge,Matrix.smul_apply,smul_eq_mul];ring
  rw [e,gauge_exp _ D.pos,exp_shift];rfl
/-- Unnormalized branch subdensity: entrance h, endpoint h and exit
reciprocals all cancel, without averaging over waiting time. -/
theorem branch_wait (D : Branch X) (t : ℝ) :
    (∑ x,∑ y,D.start x * exp (t • doobQ D) x y * D.exit y) =
    Real.exp (-t)*∑ x,∑ y,D.a x*exp (t • clockQ D.toClock) x y*D.b y := by
  simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro y _
  rw [killed_transition];unfold Branch.start Branch.exit;field_simp [(D.pos x).ne',(D.pos y).ne']
end A62U12.Flow
