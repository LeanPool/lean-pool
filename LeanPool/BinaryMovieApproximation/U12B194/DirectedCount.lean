/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.VisitChart
public import LeanPool.BinaryMovieApproximation.U12B169.IntegratedAffinity

/-! The literal CP44 one-visit edge counting observable is exactly
the B167 stopped compensated count, not a count on an approximant. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B164 U12B167 U12B169 U12B172
open A62U12.Path hiding flux density
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Count adjacent occurrences of the directed label pair in a finite state vector. -/
def labelCount (a b : X) {n : ℕ} (l : Fin (n + 1) → X) : ℕ :=
  ∑ i : Fin n, if l i.castSucc=a ∧ l i.succ=b then 1 else 0

open scoped Classical in
/-- Count occurrences of a directed state transition within a length-tagged held trace. -/
def heldCount (a b : X) (z : AllTraces X) : ℕ := labelCount a b (fun i=>(z.2 i).1)

open scoped Classical in
omit [Fintype X] in
theorem held_count_meas (a b : X) : Measurable (heldCount a b) := by
  apply sigma_measurable
  intro n
  unfold heldCount labelCount
  have h (i : Fin (n+1)) : Measurable (fun z : Trace X n=>(z i).1) :=
    (measurable_pi_apply i).fst
  have hm (i : Fin n) : Measurable (fun z : Trace X n=>
      if (z i.castSucc).1=a ∧ (z i.succ).1=b then (1:ℕ) else 0) := by
    apply Measurable.ite
    · exact ((h i.castSucc).eq_const a).setOf.inter ((h i.succ).eq_const b).setOf
    · exact measurable_const
    · exact measurable_const
  exact Finset.measurable_sum Finset.univ (fun i _=>hm i)

variable (d : X → Bool)

open scoped Classical in
omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem count_chart (a b x : Inside d) {n : ℕ} (v : Prior (Inside d) n) :
    labelCount (a:X) (b:X) (Fin.cons (α:=fun _=>X) (x:X) (fun i=>(v i).1.val))=
      edgeCount d a b x (records v) := by
  induction n generalizing x with
  | zero => simp [labelCount,records,edgeCount]
  | succ n ih =>
    rw [labelCount,Fin.sum_univ_succ,records,List.ofFn_succ,edgeCount]
    have h := ih (v 0).1 (fun i=>v i.succ)
    simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_succ] at *
    congr 1
    · by_cases ha : x=a <;> by_cases hb : (v 0).1=b
      all_goals
        simp [ha,hb,Subtype.val_injective.eq_iff]
    · have f (i : Fin (n+1)) : (v i).1.val=
          Fin.cons (α:=fun _=>X) (v 0).1.val (fun j=>(v j.succ).1.val) i := by
        refine Fin.cases ?_ (fun j=>?_) i <;> simp
      simpa only [labelCount,←f,records] using h

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem last_labels (x : Inside d) (ls : List (ℝ × Inside d)) :
    lastState (x:X) (ls.map (fun p=>(p.1,(p.2:X)))) =
      ((ls.map Prod.snd).getLastD x).val := by
  induction ls generalizing x with
  | nil => rfl
  | cons a ls ih =>
    rcases a with ⟨t,y⟩
    change lastState (y:X) (ls.map (fun p=>(p.1,(p.2:X))))=
      ((List.map Prod.snd ((t,y)::ls)).getLastD x).val
    rw [ih y]
    cases ls <;> rfl

variable (C : Rival X)

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem chart_visit_density (x : Inside d) {n : ℕ} (v : Prior (Inside d) n) (r : ℝ) :
    heldDensity C d 0 (chronological (x:X) (priorIn d v) r)=
      entering C d x*silentRoute C d (fun _=>1) r x (records v) := by
  let z := chronological (x:X) (priorIn d v) r
  have zz : ∀ i, d (z i).1=true := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [z,chronological] using x.property
    · simpa [z,chronological,priorIn] using (v j).1.property
  have head : (z 0).1=(x:X) := by simp [z,chronological]
  have tail : (z (Fin.last n)).2=r := by simp [z,chronological]
  have route : (records v).map (fun p=>(p.1,(p.2:X)))=nativeGaps z := by
    change _=nativeGaps (chronological (x:X) (priorIn d v) r)
    rw [chart_gaps,prior_gaps]
  have last : (((records v).map Prod.snd).getLastD x : X)=(z (Fin.last n)).1 := by
    rw [←last_labels d,route,←head,nativeGaps_last]
  have lt : ((records v).map Prod.snd).getLastD x=⟨(z (Fin.last n)).1,zz _⟩ :=
    Subtype.ext last
  have ss := silent_native_record C d (fun _=>1) r x (records v)
  rw [route,lt,←head,←tail,native_hold_product,tail] at ss
  rw [show outPay C d (fun _=>1) ⟨(z (Fin.last n)).1,zz _⟩=
    departure C d (z (Fin.last n)).1 by simp [outPay,departure,zz,totalExit]] at ss
  change heldDensity C d 0 z=_
  rw [heldDensity,ite_eq_left (mono_chosen d zz),U12B169.forward,ss]
  simp [entrance,head,x.property,mul_assoc]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem chart_not_visit {n : ℕ} (x : X) (v : Prior X n) (r : ℝ) :
    d x≠true ∨ v∉priorStates d n→heldDensity C d 0 (chronological x v r)=0 := by
  intro bad
  let z := chronological x v r
  change heldDensity C d 0 z=0
  by_cases h : z∈accepted d 0
  · have head : (z 0).1=x := by simp [z,chronological]
    have hx : d x≠true := by
      rcases bad with no|no
      · exact no
      · intro ht
        apply no
        intro i _
        have hh := chosen_monochrome d h i.succ
        have hi : d (v i).1 = true := by
          simpa [z, chronological, ht] using hh
        exact ⟨hi, Set.mem_univ _⟩
    simp [heldDensity,h,U12B169.forward,entrance,head,hx]
  · simp [heldDensity,h]

open scoped Classical in
theorem count_fiber (a b : Inside d) (n : ℕ) :
    (∫⁻ z,ENNReal.ofReal (heldDensity C d 0 z)*(heldCount (a:X) (b:X) ⟨n,z⟩:ℝ≥0∞) ∂ref n)=
      ∑ x : Inside d, ENNReal.ofReal (entering C d x)*
        ∫⁻ p,chartPay (countedPay C d a b x) n p ∂(priorRef n).prod positiveTime := by
  let F (z : Trace X n) := ENNReal.ofReal (heldDensity C d 0 z)*(heldCount (a:X) (b:X) ⟨n,z⟩:ℝ≥0∞)
  have mf : Measurable F := (heldDensity_measurable C d 0).ennreal_ofReal.mul
    ((measurable_of_countable (fun j : ℕ=>(j:ℝ≥0∞))).comp ((held_count_meas _ _).comp
      (measurable_fiber _)))
  have mg (x : X) : Measurable (fun p : Prior X n×ℝ=>F (chronological x p.1 p.2)) := by
    have eq : (fun p : Prior X n×ℝ=>chronological x p.1 p.2)=
        ((turnTrace n).symm ∘ fun p=>appendHold p.1 x p.2) := by
      funext p
      exact (turn_trace_undo ..).symm
    change Measurable (F ∘ (fun p : Prior X n×ℝ=>chronological x p.1 p.2))
    rw [eq]
    exact mf.comp ((turnTrace n).symm.measurable.comp (appendHold_measurable x))
  change (∫⁻ z,F z ∂ref n)=_
  rw [reindex_held_ref mf]
  let g (x : X) := ∫⁻ p,F (chronological x p.1 p.2) ∂(priorRef n).prod positiveTime
  have only : (∑ x : X,g x)=∑ x : Inside d,g x := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun x=>d x=true)) (by simp) g]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ bad
    have dc : d x≠true := by simpa using bad
    have eq (p : Prior X n×ℝ) : F (chronological x p.1 p.2)=0 := by
      simp [F,chart_not_visit (C:=C) (d:=d) x p.1 p.2 (.inl dc)]
    simp [g,eq]
  change (∑ x,g x)=_
  rw [only]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [g]
  rw [restricted_prior_product d (mg (x:X)) (fun p hp=>by
    simp [F,chart_not_visit (C:=C) (d:=d) (x:X) p.1 p.2 (.inr hp)])]
  rw [←lintegral_const_mul _ (countedPay_meas C d a b x n)]
  apply lintegral_congr
  intro p
  have hh : heldCount (a:X) (b:X) ⟨n,chronological (x:X) (priorIn d p.1) p.2⟩=
      edgeCount d a b x (records p.1) := count_chart d a b x p.1
  dsimp only [F]
  rw [chart_visit_density (C:=C) (d:=d),hh,ENNReal.ofReal_mul (entering_nonneg C d x),
    mul_assoc,chartPay,countedPay,ENNReal.ofReal_mul (silentRoute_nonneg C d
      (fun _=>by norm_num) _ _ _)]
  simp

open scoped Classical in
/-- The raw held-record count integrates to the genuine complete-visit
stationary compensator, on the actual CP45 one-visit measure. -/
theorem held_directed_count (a b : Inside d) :
    (∫⁻ z,(heldCount (a:X) (b:X) z:ℝ≥0∞) ∂U12B169.law C d 0)=
      ENNReal.ofReal (occ C d a*C.rate a b) := by
  have mh : Measurable (fun z=>(heldCount (a:X) (b:X) z:ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ=>(j:ℝ≥0∞))).comp (held_count_meas _ _)
  have md : Measurable (fun z=>ENNReal.ofReal (density C d 0 z)) :=
    (density_measurable C d 0).ennreal_ofReal
  rw [U12B169.law,lintegral_withDensity_eq_lintegral_mul _ md mh,allRef,lintegral_sum_measure]
  simp_rw [fun n=>lintegral_map (md.mul mh) (measurable_fiber n)]
  change (∑' n,∫⁻ z,ENNReal.ofReal (heldDensity C d 0 z)*(heldCount (a:X)
    (b:X) ⟨n,z⟩:ℝ≥0∞) ∂ref n)=_
  simp_rw [count_fiber (C:=C) (d:=d) a b]
  rw [Summable.tsum_finsetSum (fun _ _=>CompleteLattice.summable),
      ←chart_counted_compensator C d a b]
  apply Finset.sum_congr rfl
  intro x _
  rw [ENNReal.tsum_mul_left]

end
end U12B194
