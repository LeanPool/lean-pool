/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B169.Reference

/-! Physical densities on a literal complete held record. The endpoint
factor is the real stationary entrance or the full color exit rate,
not a last censored survival probability. -/

@[expose] public section
namespace U12B169
open Set MeasureTheory A62U12.Ideal U12B161 U12B164
open A62U12.Path hiding flux
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool) {n : ℕ}

/-- Count changes of the observed color along consecutive states of a trace. -/
def phases (d : X → Bool) (z : Trace X n) : ℕ :=
  ∑ i : Fin n, if d (z i.castSucc).1=d (z i.succ).1 then 0 else 1

/-- Traces having exactly the prescribed even number of color changes. -/
def accepted (k : ℕ) : Set (Trace X n) := {z | phases d z=2*(2*k-1)}

omit [DecidableEq X] in
omit [Fintype X] [MeasurableSingletonClass X] in
theorem phases_reverse (z : Trace X n) : phases d (revE n z)=phases d z := by
  unfold phases
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp [rev_apply,Fin.rev_castSucc,Fin.rev_succ,eq_comm]

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem accepted_reverse [Finite X] (k : ℕ) (z : Trace X n) :
    revE n z∈accepted (n:=n) d k ↔ z∈accepted (n:=n) d k := by
  let : Fintype X := Fintype.ofFinite X
  simp only [accepted,mem_ofPred_eq,phases_reverse]

omit [DecidableEq X] in
omit [Fintype X] in
theorem phases_measurable [Finite X] : Measurable (phases (n:=n) d) := by
  classical
  let := Fintype.ofFinite X
  have h (i : Fin (n+1)) : Measurable (fun z : Trace X n=>d (z i).1) :=
    (measurable_of_countable d).comp ((measurable_pi_apply i).fst)
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun (h i.castSucc)
    (h i.succ)) measurable_const measurable_const

omit [DecidableEq X] in
omit [Fintype X] in
theorem accepted_measurable [Finite X] (k : ℕ) : MeasurableSet (accepted (n := by
  classical
  letI := Fintype.ofFinite X
  exact
    n) d k) :=
      (phases_measurable (n:=n) d) (measurableSet_singleton _)

/-- Stationary crossing flux entering the state if it lies inside, and zero otherwise. -/
def entrance (i : X) : ℝ := if hi : d i=true then entering C d ⟨i,hi⟩ else 0

/-- Total rate to the exterior if the state lies inside, and zero otherwise. -/
def departure (i : X) : ℝ := if hi : d i=true then totalExit C d ⟨i,hi⟩ else 0

/-- Product of no-jump survival factors for all state-holding pairs in the trace. -/
def holdProd (z : Trace X n) : ℝ := ∏ i,Real.exp (-exits C (z i).1*(z i).2)

/-- Product of the given edge weights over adjacent hidden states in the trace. -/
def stepProd (q : X → X → ℝ) (z : Trace X n) : ℝ :=
  ∏ i : Fin n,q (z i.castSucc).1 (z i.succ).1

/-- Forward trace density with its entrance factor, all holding and jump factors, and terminal
exit factor. -/
def forward (z : Trace X n) : ℝ :=
  entrance C d (z 0).1*holdProd C z*stepProd C.rate z*departure C d (z (Fin.last n)).1

open scoped Classical in
/-- Forward density restricted to traces with the accepted number of color changes. -/
def heldDensity (k : ℕ) (z : Trace X n) : ℝ :=
  if z∈accepted d k then forward C d z else 0

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem entrance_nn (i : X) : 0≤entrance C d i := by
  unfold entrance; split
  · exact entering_nonneg C d _
  · exact le_rfl

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem departure_nn (i : X) : 0≤departure C d i := by
  unfold departure; split
  · exact totalExit_nonneg C d _
  · exact le_rfl

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raw_nn (z : Trace X n) : 0≤forward C d z :=
  mul_nonneg (mul_nonneg (mul_nonneg (entrance_nn C d _)
    (Finset.prod_nonneg (fun _ _=>(Real.exp_pos _).le)))
    (Finset.prod_nonneg (fun _ _=>C.nonneg ..))) (departure_nn C d _)

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem heldDensity_nn (k : ℕ) (z : Trace X n) : 0≤heldDensity C d k z := by
  classical
  unfold heldDensity;split
  · exact raw_nn C d z
  · exact le_rfl

omit [DecidableEq X] in
theorem forward_measurable : Measurable (forward C d : Trace X n→ℝ) := by
  let st (i : Fin (n+1)) (z : Trace X n) := (z i).1
  let tm (i : Fin (n+1)) (z : Trace X n) := (z i).2
  have ms (i) : Measurable (st i) := (measurable_pi_apply i).fst
  have mt (i) : Measurable (tm i) := (measurable_pi_apply i).snd
  have mh : Measurable (holdProd C : Trace X n→ℝ) := by
    apply Finset.measurable_prod
    intro i _
    exact ((measurable_of_countable (fun x=> -exits C x)).comp (ms i) |>.mul (mt i)).exp
  have mg : Measurable (stepProd C.rate : Trace X n→ℝ) := by
    apply Finset.measurable_prod
    intro i _
    exact (measurable_of_countable (Function.uncurry C.rate)).comp ((ms i.castSucc).prodMk
      (ms i.succ))
  exact ((((measurable_of_countable (entrance C d)).comp (ms 0)).mul mh).mul mg).mul
    ((measurable_of_countable (departure C d)).comp (ms (Fin.last n)))

omit [DecidableEq X] in
theorem heldDensity_measurable (k : ℕ) : Measurable (heldDensity C d k : Trace X n→ℝ) :=
  Measurable.ite (accepted_measurable (n:=n) d k) (forward_measurable C d) measurable_const

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem hold_reverse (z : Trace X n) : holdProd C (revE n z)=holdProd C z := by
  unfold holdProd
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  simp [rev_apply]

omit [DecidableEq X] in
omit [Fintype X] [MeasurableSingletonClass X] in
theorem step_reverse (q : X → X → ℝ) (z : Trace X n) :
    stepProd q (revE n z)=stepProd (fun i j=>q j i) z := by
  unfold stepProd
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  simp [rev_apply,Fin.rev_castSucc,Fin.rev_succ]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
omit [DecidableEq X] in
theorem holding_of_reverse_rival (z : Trace X n) :
    holdProd (reversedRival C) z=holdProd C z := by
  classical
  simp only [holdProd,reversed_escape_eq]

theorem ratios_telescope (a : Fin (n + 1) → ℝ) (pos : ∀ i, 0 < a i) :
    (∏ i : Fin n,a i.succ/a i.castSucc)=a (Fin.last n)/a 0 := by
  rw [Finset.prod_div_distrib]
  have e : (∏ j,a j)=a 0*(∏ i : Fin n,a i.succ) := Fin.prod_univ_succ a
  have f : (∏ j,a j)=(∏ i : Fin n,a i.castSucc)*a (Fin.last n) := Fin.prod_univ_castSucc a
  have pro : (∏ i : Fin n,a i.castSucc)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>(pos _).ne')
  apply (div_eq_div_iff pro (pos 0).ne').mpr
  linarith only [e,f,mul_comm (a 0) (∏ i : Fin n,a i.succ),mul_comm (a (Fin.last n)) (∏ i :
    Fin n,a i.castSucc)]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
omit [DecidableEq X] in
theorem reverse_step_gauge (z : Trace X n) :
    stepProd (reversedRival C).rate z=
      (C.π (z (Fin.last n)).1/C.π (z 0).1)*stepProd (fun i j=>C.rate j i) z := by
  unfold stepProd
  have eq (i : Fin n) : (reversedRival C).rate (z i.castSucc).1 (z i.succ).1=
      (C.π (z i.succ).1/C.π (z i.castSucc).1)*C.rate (z i.succ).1 (z i.castSucc).1 := by
    change C.π (z i.succ).1*C.rate (z i.succ).1 (z i.castSucc).1/C.π (z i.castSucc).1=_
    ring
  simp_rw [eq,Finset.prod_mul_distrib,ratios_telescope (fun i=>C.π (z i).1) (fun _=>C.positive _)]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
omit [DecidableEq X] in
theorem rev_entrance (i : X) : entrance (reversedRival C) d i=C.π i*departure C d i := by
  classical
  by_cases h : d i=true
  · simpa [entrance,departure,h] using reverse_entrance_weight C d ⟨i,h⟩
  · simp [h,entrance,departure]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
omit [DecidableEq X] in
theorem rev_departure (i : X) : departure (reversedRival C) d i=entrance C d i/C.π i := by
  classical
  by_cases h : d i=true
  · apply (eq_div_iff (C.positive i).ne').mpr
    rw [mul_comm]
    simpa [entrance,departure,h] using reverse_exit_weight C d ⟨i,h⟩
  · simp [h,entrance,departure]

omit [MeasurableSingletonClass X] in
omit [DecidableEq X] in
/-- Pointwise genuine chronological block weight equals the reversed
generator weight after moving every residence with its state. -/
theorem forward_reversal (z : Trace X n) :
    forward C d (revE n z)=forward (reversedRival C) d z := by
  classical
  unfold forward
  rw [hold_reverse,step_reverse,holding_of_reverse_rival,reverse_step_gauge,rev_entrance,
      rev_departure]
  simp only [rev_apply,Fin.rev_zero,Fin.rev_last]
  field_simp [(C.positive (z 0).1).ne',(C.positive (z (Fin.last n)).1).ne']

omit [MeasurableSingletonClass X] in
omit [DecidableEq X] in
theorem heldDensity_reversal (k : ℕ) (z : Trace X n) :
    heldDensity C d k (revE n z)=heldDensity (reversedRival C) d k z := by
  by_cases h : z∈accepted d k
  · have e := (accepted_reverse d k z).mpr h
    simp [heldDensity,h,e,forward_reversal]
  · have e := mt (accepted_reverse d k z).mp h
    simp [heldDensity,h,e]

end
end U12B169
