/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzbLinearClock

/-! Supports the binary-movie formalization, beginning with `liveScore`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Clock-scaling tangent divided by the surviving mass in the specified state. -/
def liveScore (t : ℝ) (i : B) := clockTangent P t i/ageRow P t i
/-- Sum of squared clock tangents divided by the statewise surviving masses. -/
def liveInfo (t : ℝ) := ∑ i,(clockTangent P t i)^2/ageRow P t i
/-- Exit contribution to information, weighted by the squared shifted live score. -/
def lossScore (t : ℝ) := ∑ i,ageRow P t i*escapePart P i*(1+liveScore P t i)^2
/-- Rate expression obtained by differentiating the statewise live information. -/
def infoRate (t : ℝ) := ∑ i,((velocity P t i+moveRow P (clockTangent P t) i)*(2*liveScore P t i)-
    velocity P t i*(liveScore P t i)^2)
theorem live_info_deriv (t : ℝ) (h : ∀ i,
    0 < ageRow P t i) : HasDerivAt (liveInfo P) (infoRate P t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  convert ((tangent_derivative P t i).pow 2).div (age_forward P t i) (h i).ne' using 1
  simp only [liveScore,velocity,moveRow,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  field_simp [(h i).ne']
theorem information_loss (t : ℝ) (ht : 0 ≤ t) (h : ∀ i, 0 < ageRow P t i) :
    infoRate P t+lossScore P t≤fractionalExpense P t := by
  let x:=ageFlux P t;let v:=liveScore P t;let u:=ageCurrent P t
  let w:=innerTangent P t;let z:=fun i => ageRow P t i*escapePart P i
  have hv (i : B) : ageRow P t i*v i=clockTangent P t i := by
    dsimp [v,liveScore];field_simp [(h i).ne']
  have hw (i j : B) : w i j=x i j*(v i+u i j) := by
    dsimp [w,innerTangent,x,ageFlux,u];rw [←hv];ring
  have start : infoRate P t = (∑ i,net w i*(2*v i))-(∑ i,net x i*(v i)^2)-
      ∑ i,z i*((1+v i)*(2*v i)-(v i)^2) := by
    unfold infoRate
    simp_rw [tangent_net P t ht,show ∀ i,velocity P t i=net x i-z i by intro i;exact move_net P _ i]
    simp only [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _
    change (net w i-(ageRow P t i+clockTangent P t i)*escapePart P i)*(2*v i)-
      (net x i-z i)*v i^2=_
    rw [←hv i];dsimp [z];ring
  have cost := Finset.sum_le_sum (s:=Finset.univ) (fun (i:B) _ => Finset.sum_le_sum
      (s:=Finset.univ) (fun (j:B) _ =>
    show w i j*((2*v j)-(2*v i))-x i j*((v j)^2-(v i)^2) ≤ x i j*(u i j)^2 by
      rw [hw];have nn : 0≤x i j := mul_nonneg (h i).le (P.q0 ..)
      nlinarith only [mul_nonneg nn (sq_nonneg (u i j-(v j-v i)))]))
  simp only [Finset.sum_sub_distrib] at cost
  have ex : (∑ i,∑ e,ageRow P t i*P.out i e)=∑ i,z i := by simp only [z,escapePart,Finset.mul_sum]
  have hz : lossScore P t-(∑ i,z i*((1+v i)*(2*v i)-(v i)^2))=∑ i,z i := by
    unfold lossScore; rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _
    change z i*(1+v i)^2-z i*((1+v i)*(2*v i)-(v i)^2)=_;ring
  rw [start,weak_net,weak_net,expense_decomposition P t ht,ex]
  change _≤(∑ i,∑ j,x i j*u i j^2)+∑ i,z i
  linarith
end A62U12.Ideal
