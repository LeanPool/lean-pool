/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.CenterRoute
public import LeanPool.BinaryMovieApproximation.U12B194.VisitChart

/-! Exact CP48 middle-sector chart, still with every held state
and wait. Only the reference coordinates are rotated; those
outside the middle color are removed by the literal support test. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory A62U12.Ideal U12B161 U12B169 U12B172 U12B194 U12B200
open A62U12.Path hiding flux density
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- All labels in the trace lie on the true side of the gate. -/
def inColor (c : X → Bool) {n : ℕ} (z : Trace X n) := ∀ i,c (z i).1=true

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
theorem in_color_meas [Finite X]
    (c : X → Bool) (n : ℕ) : MeasurableSet {z : Trace X n | inColor c z} := by
  let : Fintype X := Fintype.ofFinite X
  unfold inColor
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i=>color_coordinate_meas c i true)

open scoped Classical in
/-- Core weight times both endpoint weights, restricted to single-color traces with total hold
in the test set. -/
def centerPathPay (C : Rival X) (c : X → Bool) (w : X → ℝ) (D : Set ℝ)
    {n : ℕ} (z : Trace X n) : ℝ≥0∞ :=
  if inColor c z ∧ totalHold z∈D then
    ENNReal.ofReal (w (z 0).1*coreWeight C z*w (z (Fin.last n)).1) else 0

open scoped Classical in
omit [DecidableEq X] in
theorem center_path_pay_meas (C : Rival X) (c : X → Bool) (w : X → ℝ) (n : ℕ) {D : Set ℝ}
    (mD : MeasurableSet D) : Measurable (centerPathPay (n:=n) C c w D) :=
  Measurable.ite ((in_color_meas c n).inter ((total_hold_meas n) mD))
    ((((measurable_of_countable w).comp (measurable_pi_apply 0).fst).mul
      (core_weight_meas C n)).mul
        ((measurable_of_countable w).comp (measurable_pi_apply (Fin.last n)).fst)).ennreal_ofReal
    measurable_const

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] [MeasurableSingletonClass X] in
theorem chronological_meas {n : ℕ} (x : X) :
    Measurable (fun p : Prior X n×ℝ=>chronological x p.1 p.2) := by
  have eq : (fun p : Prior X n×ℝ=>chronological x p.1 p.2)=
      ((turnTrace n).symm ∘ fun p=>appendHold p.1 x p.2) := by
    funext p
    exact (turn_trace_undo ..).symm
  rw [eq]
  exact (turnTrace n).symm.measurable.comp (appendHold_measurable x)

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem chrono_prior_color (c : X → Bool) {n : ℕ} (x : X) (v : Prior X n) (r : ℝ) :
    inColor c (chronological x v r)↔c x=true ∧ v∈priorStates c n := by
  have eq : v∈priorStates c n↔∀ i,c (v i).1=true := by
    simp [priorStates,Set.mem_pi,localStates]
  rw [eq]
  constructor
  · intro h
    exact ⟨by simpa [chronological] using h 0,fun i=>by simpa [chronological] using h i.succ⟩
  · rintro ⟨cx,cv⟩ i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [chronological] using cx
    · simpa [chronological] using cv j

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem chrono_hold_sum {n : ℕ} (x : X) (v : Prior X n) (r : ℝ) :
    totalHold (chronological x v r)=spent v+r := by
  unfold totalHold spent
  rw [Fin.sum_univ_castSucc]
  simp [chronological]

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem chrono_prior_hold_sum [Finite X]
    (c : X → Bool) {n : ℕ} (x : Inside c) (v : Prior (Inside c) n) (r :
    ℝ) :
    totalHold (chronological (x:X) (priorIn c v) r)=spent v+r := by
  let : Fintype X := Fintype.ofFinite X
  rw [chrono_hold_sum]
  rfl

variable (C : Rival X) (c : X → Bool)

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem chart_end_value (w : X → ℝ) (x : Inside c) {n : ℕ} (v : Prior (Inside c) n) (r : ℝ) :
    chartPay (endPay C c w x) n (v,r)=
      ENNReal.ofReal (coreWeight C (chronological (x:X) (priorIn c v) r)*
        w ( (chronological (x:X) (priorIn c v) r) (Fin.last n)).1) := by
  let z := chronological (x:X) (priorIn c v) r
  have ij : (z 0).1=(x:X) := by simp [z,chronological]
  have endGap : (z (Fin.last n)).2=r := by simp [z,chronological]
  have G : nativeGaps z=(records v).map (fun p=>(p.1,(p.2:X))) := by
    change nativeGaps (chronological (x:X) (priorIn c v) r)=_
    rw [chart_gaps,prior_gaps]
  have last : ((lastState x (records v):Inside c):X)=(z (Fin.last n)).1 := by
    rw [←last_embed c,G.symm,←ij,nativeGaps_last]
  have core := literal_core_route C z
  rw [endGap,ij,G] at core
  change ENNReal.ofReal (endRoute C c w x (records v) r)=_
  rw [endRoute,core,last]

open scoped Classical in
omit [DecidableEq X] in
theorem chart_end_meas (w : X → ℝ) (x : Inside c) (n : ℕ) :
    Measurable (chartPay (endPay C c w x) n) := by
  classical
  have q : Measurable (fun p : Prior (Inside c) n×ℝ=>chronological (x:X) (priorIn c p.1) p.2) :=
    (chronological_meas (x:X)).comp (((priorIn_meas c).comp measurable_fst).prodMk measurable_snd)
  have m : Measurable (fun z : Trace X n=>coreWeight C z*w (z (Fin.last n)).1) :=
    (core_weight_meas C n).mul ((measurable_of_countable w).comp (measurable_pi_apply
      (Fin.last n)).fst)
  have e : chartPay (endPay C c w x) n=fun p=>ENNReal.ofReal
      (coreWeight C (chronological (x:X) (priorIn c p.1) p.2)*
        w ((chronological (x:X) (priorIn c p.1) p.2) (Fin.last n)).1) :=
    funext fun p=>chart_end_value C c w x p.1 p.2
  rw [e]
  exact (m.comp q).ennreal_ofReal

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem evaluated_middle_path (w : X → ℝ) (w0 : ∀ x, 0 ≤ w x) (D : Set ℝ)
    (x : Inside c) {n : ℕ} (v : Prior (Inside c) n) (r : ℝ) :
    centerPathPay C c w D (chronological (x:X) (priorIn c v) r)=
      ENNReal.ofReal (w x)*timed (chartPay (endPay C c w x) n) D (v,r) := by
  classical
  let z := chronological (x:X) (priorIn c v) r
  have e : inColor c z := (chrono_prior_color c _ _ _).mpr
    ⟨x.property,by simp [priorStates,priorIn,localStates,Set.mem_pi]⟩
  have ij : (z 0).1=(x:X) := by simp [z,chronological]
  unfold centerPathPay timed
  rw [chrono_prior_hold_sum c]
  by_cases h : spent v+r∈D
  · have h' : inColor c (chronological (x:X) (priorIn c v) r) ∧ spent v+r∈D := ⟨e,h⟩
    rw [ite_eq_left h',ite_eq_left h,chart_end_value C c w x v r]
    change ENNReal.ofReal (w (z 0).1*coreWeight C z*w (z (Fin.last n)).1)=_
    rw [ij,show w x*coreWeight C z*w (z (Fin.last n)).1=w x*(coreWeight C z*w (z
      (Fin.last n)).1) by ring,
      ENNReal.ofReal_mul (w0 x)]
  · simp [h]

open scoped Classical in
omit [DecidableEq X] in
/-- Exact middle path on every fixed CP48 length. The future
terminal weighting is the same endpoint vector, not an exit hazard. -/
theorem middle_fiber_chart (w : X → ℝ) (w0 : ∀ x,
    0 ≤ w x) (n : ℕ) {D : Set ℝ} (mD : MeasurableSet D) :
    (∫⁻ z,centerPathPay C c w D z ∂ref n)=∑ x : Inside c,ENNReal.ofReal (w x)*
      ∫⁻ v,timed (chartPay (endPay C c w x) n) D v ∂(priorRef n).prod positiveTime := by
  classical
  let F := centerPathPay (n:=n) C c w D
  have mm : Measurable F := center_path_pay_meas C c w n mD
  rw [reindex_held_ref mm]
  let A (x : X) := ∫⁻ p,F (chronological x p.1 p.2) ∂(priorRef n).prod positiveTime
  have mask : (∑ x : X,A x)=∑ x : Inside c,A x := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun x=>c x=true)) (by simp) A]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ h
    have cx : c x≠true := by simpa using h
    have eq (p : Prior X n×ℝ) : F (chronological x p.1 p.2)=0 := by
      simp [F,centerPathPay,chrono_prior_color,cx]
    simp [A,eq]
  change (∑ x,A x)=_
  rw [mask]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [A]
  have mC : Measurable (fun p : Prior X n×ℝ=>F (chronological (x:X) p.1 p.2)) :=
    mm.comp (chronological_meas (x:X))
  have cut (p : Prior X n×ℝ) (neg : p.1∉priorStates c n) :
      F (chronological (x:X) p.1 p.2)=0 := by
    simp [F,centerPathPay,chrono_prior_color,neg]
  rw [restricted_prior_product c mC cut,←lintegral_const_mul _
    (timed_measurable (chart_end_meas C c w x n) mD)]
  apply lintegral_congr
  intro p
  exact evaluated_middle_path C c w w0 D x p.1 p.2

end
end U12B203
