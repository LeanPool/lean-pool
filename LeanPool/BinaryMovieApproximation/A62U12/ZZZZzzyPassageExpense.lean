/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzxTransientClock

/-! Supports the binary-movie formalization, beginning with `ageCurrent`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Normalized difference of forward and reverse internal flux at age `t`. -/
def ageCurrent (t : ℝ) (i j : B) :=
  (ageFlux P t i j-ageFlux P t j i)/(ageFlux P t i j+ageFlux P t j i)
theorem flux_differentiable (t : ℝ) (i j : B) : DifferentiableAt ℝ (fun s => ageFlux P s i j) t :=
  ((age_forward P t i).mul_const _).differentiableAt
theorem tilt_slope_supported (t : ℝ) (ht : 0 ≤ t) (i j : B) (h : 0 < ageFlux P t i j) :
    HasDerivAt (fun c => ageTilt P c t i j) (P.q i j*ageCurrent P t i j) 1 := by
  have d (i j : B) : DifferentiableAt ℝ (fun c : ℝ => ageFlux P (c*t) i j) 1 :=
    (flux_differentiable P _ i j).comp 1 ((hasDerivAt_id 1).mul_const t).differentiableAt
  have reverse : 0≤ageFlux P t j i := mul_nonneg (age_nonneg P t ht j) (P.q0 ..)
  have n : ageFlux P (1*t) i j+ageFlux P (1*t) j i≠0 := by
    simpa using (add_pos_of_pos_of_nonneg h reverse).ne'
  have dc := ((d i j).sub (d j i)).div ((d i j).add (d j i)) n
  have hd := ((((hasDerivAt_id (1:ℝ)).sub_const 1).mul dc.hasDerivAt).const_add 1).const_mul (P.q i
    j)
  convert hd using 1 <;> first | rfl | (simp [ageCurrent])
/-- At zero forward flux no differentiability of a formal 0/0 current ratio
is required. Either the entrance-side state has no occupation or the
physical edge is absent. -/
theorem interior_fisher_density (t : ℝ) (ht : 0 ≤ t) (i j : B) :
    ageRow P t i*((deriv (fun c => ageTilt P c t i j) 1)^2/P.q i j)=
      ageFlux P t i j*(ageCurrent P t i j)^2 := by
  by_cases h : 0<ageFlux P t i j
  · rw [(tilt_slope_supported P t ht i j h).deriv]
    have nz : P.q i j≠0 := fun eq => by simp [ageFlux,eq] at h
    unfold ageFlux;field_simp
  · have z := (not_lt.mp h).antisymm (mul_nonneg (age_nonneg P t ht i) (P.q0 i j))
    change ageFlux P t i j=0 at z
    rw [z,zero_mul]
    rcases mul_eq_zero.mp z with zero|zero <;> simp [zero]
theorem exit_fisher_density (t : ℝ) (i : B) (e : E) :
    ageRow P t i*((deriv (fun c : ℝ => c*P.out i e) 1)^2/P.out i e)=ageRow P t i*P.out i e := by
  have d : HasDerivAt (fun c : ℝ => c*P.out i e) (P.out i
    e) 1 := by simpa using (hasDerivAt_id (1:ℝ)).mul_const (P.out i e)
  rw [d.deriv];simp [sq]
/-- Instantaneous squared cost of changing the internal and exit rates under fractional time
scaling. -/
def fractionalExpense (t : ℝ) :=
  (∑ i, ∑ j, ageRow P t i * ((deriv (fun c => ageTilt P c t i j) 1) ^ 2 / P.q i j)) +
    ∑ i, ∑ e, ageRow P t i * ((deriv (fun c : ℝ => c * P.out i e) 1) ^ 2 / P.out i e)
theorem expense_decomposition (t : ℝ) (ht : 0 ≤ t) :
    fractionalExpense P t=(∑ i,∑ j,ageFlux P t i j*(ageCurrent P t i j)^2)+
      ∑ i,∑ e,ageRow P t i*P.out i e := by
  simp only [fractionalExpense,interior_fisher_density P t ht,exit_fisher_density]
end A62U12.Ideal
