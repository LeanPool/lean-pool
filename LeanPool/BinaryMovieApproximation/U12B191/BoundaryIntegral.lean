/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B191.EndpointRead
public import LeanPool.BinaryMovieApproximation.U12B191.CrossPrice

/-! The exterior term of the actual held RN score integrates to
the original endpoint Jeffreys price, not an assumed endpoint law. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B188 U12B164
  MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Logarithm of the endpoint edge weight of a state. -/
def edgeLog (C : Rival X) (d : X → Bool) (x : X) : ℝ := Real.log (edgeEndpoint C d x)

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem edgeLog_outside (C : Rival X) (d : X → Bool) (x : X) (h : d x = false) :
    edgeLog C d x=0 := by simp [edgeLog,edgeEndpoint,entrance,departure,h]

/-- Difference between the log edge weights of a trace's initial and final labels. -/
def endpointObs (C : Rival X) (d : X → Bool) (z : AllTraces X) : ℝ :=
  edgeLog C d (frontLabel z)-edgeLog C d (lastLabel z)

omit [DecidableEq X] in
omit [Fintype X] in
theorem label_observable_int [Finite X] {Y : Type*} [MeasurableSpace Y] (M : Measure Y)
    [IsFiniteMeasure M]
    {g : Y → X} (mg : Measurable g) (v : X → ℝ) :
    Integrable (fun z=>v (g z)) M := by
  classical
  let := Fintype.ofFinite X
  have eq (z : Y) : v (g z)=∑ i : X,({z' | g z'=i} : Set Y).indicator (fun _=>v i) z := by
    rw [Finset.sum_eq_single (g z)]
    · exact (Set.indicator_of_mem (show z∈{z' | g z'=g z} from rfl) (fun _ : Y=>v (g z))).symm
    · intro i _ ne
      exact Set.indicator_of_notMem (show z∉{z' | g z'=i} from ne.symm) (fun _ : Y=>v i)
    · simp
  simp_rw [eq]
  exact integrable_finsetSum _ (fun i _=>(integrable_const _).indicator
    (measurableSet_eq_fun mg measurable_const))

omit [DecidableEq X] in
theorem label_integral {Y : Type*} [MeasurableSpace Y] (M : Measure Y) [IsFiniteMeasure M]
    {g : Y → X} (mg : Measurable g) (v : X → ℝ) :
    (∫ z,v (g z) ∂M)=∑ i : X,(M {z | g z=i}).toReal*v i := by
  have eq (z : Y) : v (g z)=∑ i : X,({z' | g z'=i} : Set Y).indicator (fun _=>v i) z := by
    rw [Finset.sum_eq_single (g z)]
    · exact (Set.indicator_of_mem (show z∈{z' | g z'=g z} from rfl) (fun _ : Y=>v (g z))).symm
    · intro i _ ne
      exact Set.indicator_of_notMem (show z∉{z' | g z'=i} from ne.symm) (fun _ : Y=>v i)
    · simp
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _=>(integrable_const _).indicator
    (measurableSet_eq_fun mg measurable_const))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (measurableSet_eq_fun mg measurable_const),integral_const]
  simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]

omit [DecidableEq X] in
theorem color_label_integral {Y : Type*} [MeasurableSpace Y] (M : Measure Y) [IsFiniteMeasure M]
    {g : Y → X} (mg : Measurable g) (d : X → Bool) (v : X → ℝ) (out : ∀ x, d x = false → v x = 0) :
    (∫ z,v (g z) ∂M)=∑ i : Inside d,(M {z | g z=(i:X)}).toReal*v i := by
  rw [label_integral M mg v]
  have h (i : X) : (if d i then 0 else (M {z | g z=i}).toReal*v i)=0 := by
    cases q : d i
    · simp [out i q]
    · simp
  have r := palette_sum d (fun i=>(M {z | g z=i}).toReal*v i)
  simp only [h,Finset.sum_const_zero,add_zero] at r
  exact r.symm

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem boundary_raw (C : Rival X) (d : X → Bool) (r0 : 0 < ∑ i : Inside d, entering C d i) :
    endpointCharge C d=
      ∑ i : Inside d,(entering C d i-C.π i*U12B161.totalExit C d i)*edgeLog C d i := by
  let r := ∑ i : Inside d,entering C d i
  have hr : r≠0 := r0.ne'
  unfold endpointCharge
  change r*(∑ i : Inside d,(U12B134.relTerm (entering C d i/r) (C.π i*U12B161.totalExit C d i/r)+
    U12B134.relTerm (C.π i*U12B161.totalExit C d i/r) (entering C d i/r)))=_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let u := entering C d i
  let v := C.π i*U12B161.totalExit C d i
  have w : edgeLog C d i=Real.log (u/v) := by
    simp [edgeLog,edgeEndpoint,entrance,departure,i.property,u,v]
  rw [w]
  change r*(U12B134.relTerm (u/r) (v/r)+U12B134.relTerm (v/r) (u/r))=(u-v)*Real.log (u/v)
  rw [U12B134.relTerm,U12B134.relTerm,div_div_div_cancel_right₀ hr,div_div_div_cancel_right₀ hr,
    show v/u=(u/v)⁻¹ from (inv_div _ _).symm,Real.log_inv]
  field_simp [hr]
  ring

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem held_endpoint_integrable (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) :
    Integrable (endpointObs C d) (U12B169.law C d k) := by
  let M := U12B169.law C d k
  let _ : IsFiniteMeasure M := ⟨by
    change U12B169.law C d k univ<∞
    rw [original_held_total_mass C P law seed d k hk];exact ENNReal.ofReal_lt_top⟩
  exact (label_observable_int M frontLabel_meas (edgeLog C d)).sub
    (label_observable_int M lastLabel_meas (edgeLog C d))

include law in
/-- The endpoint term in CP38's literal RN log on the actual held
law integrates to the exact original stationary boundary price. -/
theorem actual_boundary_integral (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    (∫ z,endpointObs C d z ∂U12B169.law C d k)=endpointCharge C d := by
  let M := U12B169.law C d k
  let _ : IsFiniteMeasure M := ⟨by
    change U12B169.law C d k univ<∞
    rw [original_held_total_mass C P law seed d k hk];exact ENNReal.ofReal_lt_top⟩
  have v := edgeLog_outside C d
  unfold endpointObs
  rw [integral_sub (label_observable_int M frontLabel_meas _) (label_observable_int M lastLabel_meas
    _),
    color_label_integral M frontLabel_meas d _ v,color_label_integral M lastLabel_meas d _ v]
  change (∑ i : Inside d,((U12B169.law C d k) {z | frontLabel z=(i:X)}).toReal*edgeLog C d i)-
      (∑ i : Inside d,((U12B169.law C d k) {z | lastLabel z=(i:X)}).toReal*edgeLog C d i)=_
  simp_rw [held_front_marginal C P law seed d k hk,held_last_marginal C P law seed d k hk,
    ENNReal.toReal_ofReal (U12B161.entering_nonneg C d _),
    ENNReal.toReal_ofReal (mul_nonneg (C.positive _).le (U12B161.totalExit_nonneg C d _))]
  rw [boundary_raw C d r0,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

include law in
/-- Verified cross/endpoint part of the original block budget;
the internal silent-jump charge is not included in this statement. -/
theorem actual_cross_boundary_budget (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    (∑ i∈Finset.range (2*k-1),interveningPair C P d (k-1) i)+
      (∫ z,endpointObs C d z ∂U12B169.law C d k)≤(2*(k:ℝ))*U12B161.crossingEntropy C d := by
  rw [actual_intervening_subtotal C P law seed d k,actual_boundary_integral C P law seed d k hk r0]
  have h : ((2*k-1:ℕ):ℝ)=2*(k:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [h]
  have p : endpointCharge C d≤U12B161.crossingEntropy C d := U12B161.boundary_jeffreys_price C d r0
  calc
    _≤(2*(k:ℝ)-1)*U12B161.crossingEntropy C d+U12B161.crossingEntropy C d := add_le_add_right p _
    _=_ := by ring

end
end U12B191
