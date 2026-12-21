/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.TimeCampbell

/-! The actual stationary crossing-count entrance mark, not an
assumed stationary-start conditional draw. It retains the physical
arrival microstate and arbitrary observation time set. -/

@[expose] public section
namespace U12B176
open A62U12.Ideal A62U12.Flow Set MeasureTheory Filter U12B164
open A62U12.Path hiding flux
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem jump_labels_unique {f : RegularPath X} {t : ℝ} {x e y z : X}
    (p : Jump f x e t) (q : Jump f y z t) : x=y ∧ e=z := by
  obtain ⟨_,ei,a,at',pre⟩:=p
  obtain ⟨_,ze,b,bt,prev⟩:=q
  have l : max a b<t := max_lt at' bt
  let s := (max a b+t)/2
  have ls : max a b<s := by dsimp [s];linarith
  have st : s<t := by dsimp [s];linarith
  exact ⟨(pre s ((le_max_left ..).trans_lt ls) st).symm.trans
    (prev s ((le_max_right ..).trans_lt ls) st),ei.symm.trans ze⟩

/-- Jumps arriving at the specified inside state from any opposite-color state during `E`. -/
def arrivals (d : X → Bool) (f : RegularPath X) (e : Inside d) (E : Set ℝ) : Set ℝ :=
  ⋃ x : Inside (opp d),(jumpSet f x e∩E)

/-- All opposite-to-inside crossing times in the specified time set. -/
def crossings (d : X → Bool) (f : RegularPath X) (E : Set ℝ) : Set ℝ :=
  ⋃ e : Inside d,arrivals d f e E

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem arrival_card (d : X → Bool) (f : RegularPath X) (e : Inside d) (E : Set ℝ) :
    (arrivals d f e E).ncard=∑ x : Inside (opp d),(jumpSet f x e∩E).ncard := by
  classical
  unfold arrivals
  rw [ncard_iUnion_of_finite (fun (x : Inside (opp d))=>(finite_jumpSet f (x:X) e).inter_of_left E),
    finsum_eq_sum_of_fintype]
  intro x y ne
  apply disjoint_left.mpr
  intro t h1 h2
  exact ne (Subtype.ext ((jump_labels_unique h1.1.2 h2.1.2).1))

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem crossing_card (d : X → Bool) (f : RegularPath X) (E : Set ℝ) :
    (crossings d f E).ncard=∑ e : Inside d,(arrivals d f e E).ncard := by
  classical
  unfold crossings
  have fin (e : Inside d) : (arrivals d f e E).Finite :=
    finite_iUnion (fun x=>(finite_jumpSet f x e).inter_of_left E)
  rw [ncard_iUnion_of_finite fin,finsum_eq_sum_of_fintype]
  intro e z ne
  apply disjoint_left.mpr
  intro t he hz
  obtain ⟨x,hx⟩:=mem_iUnion.mp he
  obtain ⟨y,hy⟩:=mem_iUnion.mp hz
  exact ne (Subtype.ext ((jump_labels_unique hx.1.2 hy.1.2).2))

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem opposite_entry_sum (C : Rival X) (d : X → Bool) (e : Inside d) :
    (∑ x : Inside (opp d),flux C x e)=entering C d e := by
  unfold entering
  have a := split_color_sum d (fun x=>flux C x e)
  have b := palette_sum d (fun x=>flux C x e)
  linarith only [a,b]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
omit [IsProbabilityMeasure P] in
theorem count_aemeasurable (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    AEMeasurable (fun f=>((jumpSet f x e∩E).ncard:ℝ≥0∞)) P := by
  have h : AEMeasurable (fun f=>⨆ n,observedMarked n x e E f) P :=
    (Measurable.iSup (fun n=>observedMarked_meas n x e mE)).aemeasurable
  exact h.congr ((good_ae C P law x e).mono (fun _ g=>marked_count_sup g E))

include law in
/-- Actual count-Palm ingress intensity for each microscopic arrival
state, jointly with arbitrary measurable physical times. -/
theorem native_entrance_measure (d : X → Bool) (e : Inside d) {E : Set ℝ} (mE : MeasurableSet E) :
    (∫⁻ f,((arrivals d f e E).ncard:ℝ≥0∞) ∂P)=
      ENNReal.ofReal (entering C d e)*volume (E∩Ioo 0 1) := by
  simp_rw [arrival_card,Nat.cast_sum]
  rw [lintegral_finsetSum' (μ:=P) (Finset.univ : Finset (Inside (opp d)))
    (fun (x : Inside (opp d)) _=>count_aemeasurable C P law (x:X) (e:X) mE)]
  simp_rw [native_time_campbell C P law _ _ mE,directedFlux]
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg
    (fun x _=>mul_nonneg (C.positive _).le (C.nonneg ..))]
  change ENNReal.ofReal (∑ x : Inside (opp d),flux C x e)*_ = _
  rw [opposite_entry_sum]

include law in
theorem native_total_crossing_measure (d : X → Bool) {E : Set ℝ} (mE : MeasurableSet E) :
    (∫⁻ f,((crossings d f E).ncard:ℝ≥0∞) ∂P)=
      ENNReal.ofReal (∑ e : Inside d,entering C d e)*volume (E∩Ioo 0 1) := by
  have m (e : Inside d) :
      AEMeasurable (fun f=>((arrivals d f e E).ncard:ℝ≥0∞)) P := by
    simp_rw [arrival_card,Nat.cast_sum]
    have a := Finset.aemeasurable_sum (Finset.univ : Finset (Inside (opp d)))
      (fun (x : Inside (opp d)) _=>count_aemeasurable C P law (x:X) (e:X) mE)
    convert a using 1
    funext f
    rw [Finset.sum_apply]
  simp_rw [crossing_card,Nat.cast_sum]
  rw [lintegral_finsetSum' (μ:=P) (Finset.univ : Finset (Inside d)) (fun e _=>m e)]
  simp_rw [native_entrance_measure C P law d _ mE]
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun e _=>U12B161.entering_nonneg C d e)]

include law in
/-- Normalized arrival-state/time marginal of the actual crossing count
on a unit stationary window; no conditioning on the first start. -/
theorem native_count_palm_entrance (d : X → Bool) (e : Inside d)
    (pos : 0 < ∑ i : Inside d, entering C d i) {E : Set ℝ} (mE : MeasurableSet E) :
    (∫⁻ f,((arrivals d f e E).ncard:ℝ≥0∞) ∂P).toReal /
      (∫⁻ f,((crossings d f univ).ncard:ℝ≥0∞) ∂P).toReal =
    (entering C d e/(∑ i : Inside d,entering C d i))*(volume (E∩Ioo 0 1)).toReal := by
  rw [native_entrance_measure C P law d e mE,native_total_crossing_measure C P law d
    MeasurableSet.univ]
  rw [univ_inter,Real.volume_Ioo]
  norm_num only [sub_zero,ENNReal.ofReal_one,mul_one,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pos.le,ENNReal.toReal_ofReal (U12B161.entering_nonneg C d e)]
  ring

end
end U12B176
