/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.PhysicalClock
public import Mathlib.MeasureTheory.Measure.Count

/-! Native count measurability for jointly measurable time/path marks
of all true color entrances, not only finite horizons or ray marks. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Time section of a marked time-and-path event for one fixed path. -/
def sectionMark (H : Set (ℝ × RegularPath X)) (f : RegularPath X) : Set ℝ :=
  {t | (t,f)∈H}

omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem sectionMark_meas {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) (f : RegularPath X) :
    MeasurableSet (sectionMark H f) :=
  mH.preimage (measurable_id.prodMk measurable_const)

omit [Fintype X] in
theorem dyadic_joint_count_meas [Finite X] (n : ℕ) (x e : X) {H : Set (ℝ × RegularPath X)}
    (mH : MeasurableSet H) : Measurable (fun f=>observedMarked n x e (sectionMark H f) f) := by
  let : Fintype X := Fintype.ofFinite X
  let event (i : Fin (2^n)) := cellEvent n i.val x e∩
    ((fun f=>(clock (beginning n i.val) (ending n i.val) x f,f)) ⁻¹' H)
  have me (i : Fin (2^n)) : MeasurableSet (event i) :=
    (cell_event_meas n i.val x e).inter (mH.preimage ((clock_meas _ _ x).prodMk measurable_id))
  have eq (f : RegularPath X) (i : Fin (2^n)) :
      f∈markedCell n i.val x e (sectionMark H f) ↔ f∈event i := by
    rw [marked_cell_literal]
    constructor
    · rintro ⟨t,ht,ft⟩
      exact ⟨(cell_event_literal _ _ _ _ _).mpr
        ⟨t,ft⟩,by simpa only [sectionMark,mem_ofPred_eq,mem_preimage,clock_picks ft] using ht⟩
    · rintro ⟨fire,hit⟩
      obtain ⟨t,ft⟩:=(cell_event_literal _ _ _ _ _).mp fire
      refine ⟨t,?_,ft⟩
      simpa only [sectionMark,mem_ofPred_eq,mem_preimage,clock_picks ft] using hit
  have v (f : RegularPath X) : observedMarked n x e (sectionMark H f) f=
      ∑ i : Fin (2^n),(event i).indicator (fun _=>1) f := by
    unfold observedMarked
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : f∈event i
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((eq f i).mpr h)]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (eq f i).mp h)]
  simp_rw [v]
  exact Finset.measurable_sum _ (fun i _=>measurable_const.indicator (me i))

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem crossings_ingress (d : X → Bool) (f : RegularPath X) (E : Set ℝ) :
    crossings d f E={t | (t∈Ioo 0 1 ∧ ingress d f t) ∧ t∈E} := by
  ext t
  simp only [crossings,arrivals,mem_iUnion,mem_inter_iff,jumpSet,mem_ofPred_eq,ingress]
  constructor
  · rintro ⟨e,x,⟨tw,j⟩,te⟩
    exact ⟨⟨tw,x,e,by simpa [opp] using x.property,e.property,j⟩,te⟩
  · rintro ⟨⟨tw,x,e,hx,he,j⟩,te⟩
    exact ⟨⟨e,he⟩,⟨x,by simp [opp,hx]⟩,⟨tw,j⟩,te⟩

/-- Half-open interval of unit length with left endpoint `a`. -/
def unitCell (a : ℝ) : Set ℝ := Ico a (a+1)

/-- Entrances in the specified unit cell carrying the required mark. -/
def retainedIngress (d : X → Bool) (a : ℝ) (H : Set (ℝ × RegularPath X)) (f : RegularPath X) :
    Set ℝ :=
  {t | t∈unitCell a ∧ ingress d f t ∧ (t,f)∈H}

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
omit [Fintype X] in
theorem retainedIngress_finite (d : X → Bool) (a : ℝ) (H : Set (ℝ × RegularPath X)) (f :
    RegularPath X) [Finite X] :
    (retainedIngress d a H f).Finite := by
  classical
  let := Fintype.ofFinite X
  exact
    (ingress_finite d f a (a+1)).subset (fun _ h=>⟨Ico_subset_Icc_self h.1,h.2.1⟩)

/-- Number of marked entrances in the specified half-open unit cell. -/
def nativeCount (d : X → Bool) (a : ℝ) (H : Set (ℝ × RegularPath X)) (f : RegularPath X) : ℝ≥0∞ :=
  (retainedIngress d a H f).ncard

omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem nativeCount_as_measure [Finite X] (d : X → Bool) (a : ℝ) (H : Set (ℝ × RegularPath X)) (f :
    RegularPath X) :
    nativeCount d a H f=Measure.count (retainedIngress d a H f) := by
  classical
  let := Fintype.ofFinite X
  exact
    by
        rw [nativeCount,Measure.count_apply_finite _ (retainedIngress_finite d a H f),
          Set.ncard_eq_toFinset_card _ (retainedIngress_finite d a H f)]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem timeShift_add (a b : ℝ) (f : RegularPath X) :
    timeShift b (timeShift a f)=timeShift (a+b) f := by
  apply Subtype.ext
  funext t
  change f.val (t+b+a)=f.val (t+(a+b))
  exact congrArg f.val (by ring)

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem timeShift_zero (f : RegularPath X) : timeShift 0 f=f := by
  apply Subtype.ext
  funext t
  change f.val (t+0)=f.val t
  rw [add_zero]

/-- Translate a time-and-path mark, compensating by the opposite shift of the path. -/
def markShift (a : ℝ) (H : Set (ℝ × RegularPath X)) :=
  (fun z : ℝ×RegularPath X=>(a+z.1,timeShift (-a) z.2)) ⁻¹' H

omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem markShift_meas (a : ℝ) {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) :
    MeasurableSet (markShift a H) :=
  mH.preimage ((measurable_const.add measurable_fst).prodMk
    ((timeShift_meas _).comp measurable_snd))

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem nativeCount_shift [Finite X]
    (d : X → Bool) (a b : ℝ) (H : Set (ℝ × RegularPath X)) (f : RegularPath X) :
    nativeCount d b (markShift a H) (timeShift a f)=nativeCount d (a+b) H f := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have eq : (a+·) '' retainedIngress d b (markShift a H) (timeShift a f)=
      retainedIngress d (a+b) H f := by
    have same : timeShift (-a) (timeShift a
      f)=f := by rw [timeShift_add,add_neg_cancel,timeShift_zero]
    ext t
    constructor
    · rintro ⟨u,⟨uv,ing,h⟩,rfl⟩
      have eqcell : a+u∈unitCell (a+b) := by
        have lo:=uv.1
        have hi:=uv.2
        exact ⟨by linarith,by linarith⟩
      exact ⟨eqcell,(ingress_shift d f a u).mp
        ing,by simpa only [markShift,mem_preimage,same] using h⟩
    · intro p
      have lo:=p.1.1
      have hi:=p.1.2
      have u : a+(t-a)=t := by ring
      refine ⟨t-a,⟨⟨by linarith,by linarith⟩,(ingress_shift d f a (t-a)).mpr (u.symm ▸ p.2.1),?_⟩,u⟩
      simpa only [markShift,mem_preimage,same,u] using p.2.2
  unfold nativeCount
  rw [←eq,ncard_image_of_injective _ (show Function.Injective (fun x :
    ℝ=>a+x) from fun x y q=>by linarith)]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
omit [IsProbabilityMeasure P] in
theorem joint_directed_ae (x e : X) {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) :
    AEMeasurable (fun f=>((jumpSet f x e∩sectionMark H f).ncard:ℝ≥0∞)) P := by
  apply (Measurable.iSup (fun n=>dyadic_joint_count_meas n x e mH)).aemeasurable.congr
  exact (good_ae C P law x e).mono (fun f g=>marked_count_sup g (sectionMark H f))

include law in
omit [IsProbabilityMeasure P] in
theorem open_ingress_ae (d : X → Bool) {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) :
    AEMeasurable (fun f=>((crossings d f (sectionMark H f)).ncard:ℝ≥0∞)) P := by
  simp_rw [crossing_card,arrival_card,Nat.cast_sum]
  exact Finset.aemeasurable_fun_sum _ (fun (e : Inside d) _=>
    Finset.aemeasurable_fun_sum _ (fun (x : Inside (opp d)) _=>joint_directed_ae C P law x e mH))

include law in
omit [IsProbabilityMeasure P] in
theorem native_count_open_agree_ae (d : X → Bool) (H : Set (ℝ × RegularPath X)) :
    ∀ᵐ f ∂P,((crossings d f (sectionMark H f)).ncard:ℝ≥0∞)=nativeCount d 0 H f := by
  have zero : ∀ᵐ f ∂P,∀ x e,¬Jump f x e 0 :=
    eventually_all.mpr (fun x=>eventually_all.mpr (fun e=>no_deterministic_jump C P law x e 0))
  filter_upwards [zero] with f hf
  rw [nativeCount,crossings_ingress]
  congr 2
  ext t
  change ((0<t ∧ t<1) ∧ ingress d f t) ∧ (t,f)∈H ↔
    (0≤t ∧ t<0+1) ∧ ingress d f t ∧ (t,f)∈H
  simp only [zero_add]
  refine ⟨fun ⟨⟨ht,g⟩,b⟩=>⟨⟨ht.1.le,ht.2⟩,g,b⟩,?_⟩
  rintro ⟨⟨lo,hi⟩,g,b⟩
  have lt : 0<t := by
    rcases lo.eq_or_lt with z|z
    · obtain ⟨x,e,_,_,j⟩:=g
      exact (hf x e (z.symm ▸ j)).elim
    · exact z
  exact ⟨⟨⟨lt,hi⟩,g⟩,b⟩

include law in
omit [IsProbabilityMeasure P] in
theorem native_count_zero_ae (d : X → Bool) {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) :
    AEMeasurable (nativeCount d 0 H) P :=
  (open_ingress_ae C P law d mH).congr (native_count_open_agree_ae C P law d H)

include law in
omit [IsProbabilityMeasure P] in
theorem native_count_ae (seed : X) (d : X → Bool) (a : ℝ) {H : Set (ℝ × RegularPath X)} (mH :
    MeasurableSet H) :
    AEMeasurable (nativeCount d a H) P := by
  have v := (native_count_zero_ae C P law d (markShift_meas a mH)).comp_quasiMeasurePreserving
    (native_time_shift C P law seed a).quasiMeasurePreserving
  have eq : nativeCount d a H=nativeCount d 0 (markShift a H) ∘ timeShift a := by
    funext f
    simpa only [Function.comp_apply,add_zero] using (nativeCount_shift d a 0 H f).symm
  rwa [←eq] at v

end
end U12B182
