/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzGateMass

/-! Supports the binary-movie formalization, beginning with `escapePart`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Total exit rate to external labels, excluding jumps between internal states. -/
def escapePart (i : B) := ∑ e,P.out i e
/-- Forward equation on an internal row, with incoming flux and total outgoing loss. -/
def moveRow (v : B → ℝ) (i : B) := (∑ j,v j*P.q j i)-v i*loss P i
/-- Instantaneous rate of change of the surviving age row. -/
def velocity (t : ℝ) := moveRow P (ageRow P t)
/-- Tangent of the age row under fractional time rescaling, equal to age times its velocity. -/
def clockTangent (t : ℝ) (i : B) := t*velocity P t i
theorem row_sensitivity (t : ℝ) (i : B) :
    HasDerivAt (fun t => velocity P t i) (moveRow P (velocity P t) i) t :=
  (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
    (age_forward P t j).mul_const _)).sub ((age_forward P t i).mul_const _)
theorem tangent_derivative (t : ℝ) (i : B) :
    HasDerivAt (fun t => clockTangent P t i) (velocity P t i+moveRow P (clockTangent P t) i) t := by
  convert (hasDerivAt_id t).mul (row_sensitivity P t i) using 1 <;> try rfl
  simp only [id_eq,one_mul,moveRow,clockTangent,mul_sub,Finset.mul_sum,mul_assoc]
theorem paired_tangent (t : ℝ) (ht : 0 ≤ t) (i j : B) :
    ageFlux P t i j*ageCurrent P t i j-ageFlux P t j i*ageCurrent P t j i=
    ageFlux P t i j-ageFlux P t j i := by
  let a:=ageFlux P t i j;let b:=ageFlux P t j i
  change a*((a-b)/(a+b))-b*((b-a)/(b+a))=a-b
  by_cases h : a+b=0
  · have u : 0≤a := mul_nonneg (age_nonneg P t ht i) (P.q0 ..)
    have v : 0≤b := mul_nonneg (age_nonneg P t ht j) (P.q0 ..)
    have ha : a=0 := by linarith
    have hb : b=0 := by linarith
    simp [ha,hb]
  · rw [add_comm b a];field_simp;ring
/-- Net incoming minus outgoing edge weight at the specified state. -/
def net (x : B → B → ℝ) (i : B) :=
  ∑ j, (x j i - x i j)
omit [DecidableEq B] in
theorem move_net (v : B → ℝ) (i : B) :
    moveRow P v i=net (fun i j => v i*P.q i j) i-v i*escapePart P i := by
  simp only [moveRow,net,escapePart,loss,Finset.sum_sub_distrib,←Finset.mul_sum];ring
/-- Internal flux tangent including the occupancy derivative and normalized current
contribution. -/
def innerTangent (t : ℝ) (i j : B) := clockTangent P t i*P.q i j+ageFlux P t i j*ageCurrent P t i j
theorem tangent_net (t : ℝ) (ht : 0 ≤ t) (i : B) :
    velocity P t i+moveRow P (clockTangent P t) i=net (innerTangent P t) i-
       (ageRow P t i+clockTangent P t i)*escapePart P i := by
  simp only [velocity,move_net,innerTangent,net]
  simp_rw [show ∀ j,clockTangent P t j*P.q j i+ageFlux P t j i*ageCurrent P t j i-
      (clockTangent P t i*P.q i j+ageFlux P t i j*ageCurrent P t i j)=
      (clockTangent P t j*P.q j i-clockTangent P t i*P.q i j)+(ageFlux P t j i-ageFlux P t i j) by
    intro j;have h:=paired_tangent P t ht j i;linarith]
  simp only [Finset.sum_add_distrib,ageFlux];ring
omit [DecidableEq B] in
theorem weak_net (x : B → B → ℝ) (v : B → ℝ) :
    (∑ i, net x i * v i) = ∑ i, ∑ j, x i j * (v j - v i) := by
  simp only [net, Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => x j i * v i)]
end A62U12.Ideal
