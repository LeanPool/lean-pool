/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B161.RouteAffinity
public import LeanPool.BinaryMovieApproximation.U12B134.LogSum

/-! Full-path endpoint weights of the reflected complete-visit block.
Stationary entrance and opposite boundary intensities telescope against
the microscopic geometric gauge, on the same full trace. -/

@[expose] public section
namespace U12B161
open A62U12.Ideal A62U12.Path Set
noncomputable section


variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Total rate from a true-labeled state to states outside its color region. -/
def totalExit (j : Inside d) : ℝ := ∑ e,if d e then 0 else C.rate j e

omit [DecidableEq X] in
theorem entering_nonneg (j : Inside d) : 0≤entering C d j := by
  unfold entering
  apply Finset.sum_nonneg
  intro e _
  split
  · exact le_rfl
  · exact mul_nonneg (C.positive _).le (C.nonneg ..)

omit [DecidableEq X] in
theorem totalExit_nonneg (j : Inside d) : 0≤totalExit C d j := by
  unfold totalExit
  apply Finset.sum_nonneg
  intro e _
  split
  · exact le_rfl
  · exact C.nonneg ..

omit [DecidableEq X] in
theorem reverse_entrance_weight (j : Inside d) :
    entering (reversedRival C) d j=C.π j*totalExit C d j := by
  unfold entering totalExit
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : d e=true
  · simp [h]
  · simp only [ite_eq_right h]
    exact reverse_flux C e j

omit [DecidableEq X] in
theorem reverse_exit_weight (j : Inside d) :
    C.π j*totalExit (reversedRival C) d j=entering C d j := by
  unfold entering totalExit
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : d e=true
  · simp [h]
  · simp only [ite_eq_right h]
    exact reverse_flux C j e

omit [DecidableEq X] in
theorem incoming_outgoing_balance :
    (∑ j : Inside d,entering C d j)=∑ j : Inside d,C.π j*totalExit C d j := by
  classical
  have p (j : Inside d) :
      (∑ e : Inside d,flux C e j)+entering C d j=
        (∑ e : Inside d,flux C j e)+C.π j*totalExit C d j := by
    unfold entering
    rw [palette_sum d (fun e=>flux C e j)]
    have hz : (∑ e,flux C e j)=(∑ e,flux C j e) := (C.stationary j).symm
    rw [hz]
    have h : C.π j*totalExit C d j=∑ e, if d e then 0 else flux C j e := by
      unfold totalExit
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      cases d e <;> simp [A62U12.Ideal.flux]
    rw [h,palette_sum d (fun e=>flux C j e)]
  have eq : (∑ j : Inside d,((∑ e : Inside d,flux C e j)+entering C d j))=
      (∑ j : Inside d,((∑ e : Inside d,flux C j e)+C.π j*totalExit C d j)) :=
    Finset.sum_congr rfl (fun j _=>p j)
  simp only [Finset.sum_add_distrib] at eq
  rw [Finset.sum_comm (f:=fun (i j : Inside d)=>flux C j i)] at eq
  exact (add_left_cancel eq)

omit [DecidableEq X] in
theorem reversal_entrance_intensity :
    (∑ j : Inside d,entering (reversedRival C) d j)=∑ j : Inside d,entering C d j := by
  classical
  simp_rw [reverse_entrance_weight C d]
  exact (incoming_outgoing_balance C d).symm

/-- Geometric mean of the incoming stationary flux and the total exit rate. -/
def boundaryRoot (j : Inside d) : ℝ :=
  Real.sqrt (entering C d j)*Real.sqrt (totalExit C d j)

omit [DecidableEq X] in
theorem root_entry_pair (j : Inside d) :
    Real.sqrt (entering C d j)*Real.sqrt (entering (reversedRival C) d j)=
      rho C j*boundaryRoot C d j := by
  classical
  rw [reverse_entrance_weight,Real.sqrt_mul (C.positive j).le]
  unfold rho boundaryRoot
  ring

omit [DecidableEq X] in
theorem root_exit_pair (j : Inside d) :
    Real.sqrt (totalExit C d j)*Real.sqrt (totalExit (reversedRival C) d j)=
      boundaryRoot C d j/rho C j := by
  classical
  have e : totalExit (reversedRival C) d j=(entering C d j)/(C.π j) := by
    apply (eq_div_iff (C.positive _).ne').mpr
    rw [mul_comm,reverse_exit_weight]
  rw [e,Real.sqrt_div (entering_nonneg C d j)]
  unfold rho boundaryRoot
  ring

/-- Trace weight multiplied by its entrance flux and terminal exit rate. -/
def blockTraceDensity (x y : Inside d) (r : ℝ) (ls : List (ℝ × X)) : ℝ :=
  entering C d x*horizonD C 0 r x ls*totalExit C d y

omit [DecidableEq X] in
/-- The rates are the unnormalized physical entrance/exit fluxes; both
orientations share the actual total entrance intensity by stationarity. -/
theorem full_block_trace_affinity (x y : Inside d) (r : ℝ) (ls : List (ℝ × X))
    (ends : lastState (x : X) ls = y) :
    Real.sqrt (blockTraceDensity C d x y r ls)*
      Real.sqrt (blockTraceDensity (reversedRival C) d x y r ls)=
      boundaryRoot C d x*rootTrace C r x ls*boundaryRoot C d y := by
  classical
  unfold blockTraceDensity
  have a := entering_nonneg C d x
  have b := entering_nonneg (reversedRival C) d x
  have u := native_horizon_nonneg C r x ls
  have v := native_horizon_nonneg (reversedRival C) r x ls
  rw [Real.sqrt_mul (mul_nonneg a u),Real.sqrt_mul (mul_nonneg b v),
     Real.sqrt_mul a,Real.sqrt_mul b]
  rw [show ∀ a b c A B C : ℝ,(a*b*c)*(A*B*C)=(a*A)*(b*B)*(c*C) by intros;ring,
    root_entry_pair C d,native_route_affinity C,root_exit_pair C d,ends]
  field_simp [(rho_pos C x).ne',(rho_pos C y).ne']

/-- Stationary flux entering an inside state from the specified outside state, zero for inside
origins. -/
def incomingCell (j : Inside d) (e : X) : ℝ := if d e then 0 else flux C e j

/-- Stationary flux leaving an inside state for the specified outside state, zero for inside
destinations. -/
def outgoingCell (j : Inside d) (e : X) : ℝ := if d e then 0 else flux C j e

/-- Sum of both relative-entropy directions on the crossing-edge cells. -/
def crossingEntropy : ℝ := ∑ j : Inside d,∑ e,
  (U12B134.relTerm (incomingCell C d j e) (outgoingCell C d j e)+
   U12B134.relTerm (outgoingCell C d j e) (incomingCell C d j e))

omit [DecidableEq X] in
/-- The actual entrance/exit marginal Jeffreys contribution costs no
more than the entire stationary cross-sector entropy, even with common
zero cells. This is the boundary term only: it says nothing about the
expected internal-visit charges of the full stopped block. -/
theorem boundary_jeffreys_price (r0 : 0 < ∑ j : Inside d, entering C d j) :
    let r := ∑ j : Inside d,entering C d j
    let u (j : Inside d) := entering C d j/r
    let v (j : Inside d) := C.π j*totalExit C d j/r
    r*(∑ j,(U12B134.relTerm (u j) (v j)+U12B134.relTerm (v j) (u j)))≤crossingEntropy C d := by
  intro r u v
  have pg (j : Inside d) (e : X) : 0 ≤ incomingCell C d j e ∧ 0 ≤ outgoingCell C d j e := by
    unfold incomingCell outgoingCell
    split
    · exact ⟨le_rfl,le_rfl⟩
    · exact ⟨mul_nonneg (C.positive _).le (C.nonneg ..),
        mul_nonneg (C.positive _).le (C.nonneg ..)⟩
  have s1 (j : Inside d) (e : X) : 0 < incomingCell C d j e→0 < outgoingCell C d j e := by
    unfold incomingCell outgoingCell
    split
    · intro h
      exact (lt_irrefl _ h).elim
    · intro h
      exact mul_pos (C.positive _) (C.reciprocal e j (pos_of_mul_pos_right h (C.positive e).le))
  have s2 (j : Inside d) (e : X) : 0 < outgoingCell C d j e→0 < incomingCell C d j e := by
    unfold incomingCell outgoingCell
    split
    · intro h
      exact (lt_irrefl _ h).elim
    · intro h
      exact mul_pos (C.positive _) (C.reciprocal j e (pos_of_mul_pos_right h (C.positive j).le))
  have ex (j : Inside d) : ∑ e,outgoingCell C d j e=C.π j*totalExit C d j := by
    unfold outgoingCell totalExit
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    cases d e <;> simp [A62U12.Ideal.flux]
  unfold crossingEntropy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have one := U12B134.finite_log_sum (incomingCell C d j) (outgoingCell C d j)
    (fun e=>(pg j e).1) (fun e=>(pg j e).2) (s1 j)
  have two := U12B134.finite_log_sum (outgoingCell C d j) (incomingCell C d j)
    (fun e=>(pg j e).2) (fun e=>(pg j e).1) (s2 j)
  change U12B134.relTerm (entering C d j) (∑ e,outgoingCell C d j e)≤_ at one
  change U12B134.relTerm (∑ e,outgoingCell C d j e) (entering C d j)≤_ at two
  rw [ex] at one two
  have nz : r≠0 := r0.ne'
  have uu : r*u j=entering C d j := by
    dsimp only [u];rw [mul_comm r,div_mul_cancel₀ _ nz]
  have vv : r*v j=C.π j*totalExit C d j := by
    dsimp only [v];rw [mul_comm r,div_mul_cancel₀ _ nz]
  rw [mul_add,←U12B134.rel_scale,←U12B134.rel_scale,uu,vv,Finset.sum_add_distrib]
  exact add_le_add one two

end
end U12B161
