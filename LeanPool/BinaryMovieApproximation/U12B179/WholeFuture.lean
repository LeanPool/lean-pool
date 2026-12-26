/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B179.FutureCampbell
public import Mathlib.MeasureTheory.Measure.Count

/-! Whole nonnegative relative-time ray. The cylinder extension is
on the actual finite jump counting measure, not a postulated law. -/

@[expose] public section
namespace U12B179
open A62U12.Ideal A62U12.Path U12B172 U12B176 MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- State path on all nonnegative times, including the origin. -/
abbrev PositiveRay (X : Type*) := Ici (0:ℝ)→X

/-- Read the entire nonnegative-time portion of a regular path. -/
def wholeMovie (f : RegularPath X) : PositiveRay X := ray (Ici 0) (observeReg id f)
/-- Read the whole future ray beginning at a shifted time on a regular path. -/
def wholeAfter (s : ℝ) (f : RegularPath X) : PositiveRay X := wholeMovie (timeShift s f)

omit [DecidableEq X] in
omit [Fintype X] in
theorem wholeMovie_meas [Finite X] : Measurable (wholeMovie (X := by
  classical
  letI := Fintype.ofFinite X
  exact
    X)) :=
      (ray_meas _).comp (observeReg_meas _)

omit [DecidableEq X] in
omit [Fintype X] in
theorem wholeAfter_meas [Finite X] : Measurable (fun p : ℝ × RegularPath X=>wholeAfter
    p.1 p.2) := by
  classical
  let := Fintype.ofFinite X
  exact
    wholeMovie_meas.comp shift_flow_meas

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem wholeAfter_shift (a t : ℝ) (f : RegularPath X) :
    wholeAfter t (timeShift a f)=wholeAfter (a+t) f := by
  funext q
  change f.val (q.val+t+a)=f.val (q.val+(a+t))
  exact congrArg f.val (by ring)

/-- Times in the specified set from which the whole future belongs to the test event. -/
def wholeTimes (E : Set ℝ) (B : Set (PositiveRay X)) (f : RegularPath X) :=
  E∩{t | wholeAfter t f∈B}

/-- Path event selecting a first directed jump together with a whole-future mark. -/
def firstWhole (h : ℝ) (x e : X) (E : Set ℝ) (B : Set (PositiveRay X)) :=
  {f : RegularPath X | ∃ t∈E,First f 0 h x e t ∧ wholeAfter t f∈B}

omit [Fintype X] in
omit [DecidableEq X] in
theorem firstWhole_meas [Finite X] (h : ℝ) (hh : 0 < h) (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) : MeasurableSet (firstWhole h x e E B) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let τ (f : RegularPath X) := movieTick h x (movie h f)
  have mτ : Measurable τ := ((firstTick_meas h x).comp (flagRay_meas h x)).comp (movie_meas h)
  have eq : firstWhole h x e E B=firstMarked h x e E∩((fun f=>wholeAfter (τ f) f) ⁻¹' B) := by
    ext f
    rw [mem_inter_iff,firstMarked_literal f hh]
    change (∃ t∈E,First f 0 h x e t ∧ wholeAfter t f∈B)↔
      (∃ t∈E,First f 0 h x e t) ∧ wholeAfter (τ f) f∈B
    have tick (t : ℝ) (ft : First f 0 h x e t) : τ f=t := by
      dsimp only [τ,movieTick]
      rw [flag_movie,(first_hits_movie f ft).1]
    constructor
    · rintro ⟨t,tE,ft,b⟩
      exact ⟨⟨t,tE,ft⟩,by simpa only [tick t ft] using b⟩
    · rintro ⟨⟨t,tE,ft⟩,b⟩
      exact ⟨t,tE,ft,by simpa only [tick t ft] using b⟩
  rw [eq]
  exact (firstMarked_meas _ _ _ mE).inter (mB.preimage (wholeAfter_meas.comp
    (mτ.prodMk measurable_id)))

/-- Shift the whole-future first-jump test to the origin of a dyadic cell. -/
def wholeCell (n i : ℕ) (x e : X) (E : Set ℝ) (B : Set (PositiveRay X)) :=
  timeShift (beginning n i) ⁻¹' firstWhole (mesh n) x e (relative (beginning n i) E) B

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem wholeCell_exact [Finite X] (n i : ℕ) (x e : X) (E : Set ℝ) (B : Set (PositiveRay X)) (f :
    RegularPath X) :
    f∈wholeCell n i x e E B↔f∈markedCell n i x e (wholeTimes E B f) := by
  let : Fintype X := Fintype.ofFinite X
  rw [marked_cell_literal]
  change (∃ t∈relative (beginning n i) E,
    First (timeShift (beginning n i) f) 0 (mesh n) x e t ∧
      wholeAfter t (timeShift (beginning n i) f)∈B)↔_
  simp_rw [first_shift,wholeAfter_shift]
  constructor
  · rintro ⟨t,ht,q,b⟩
    exact ⟨_,⟨ht,b⟩,q⟩
  · rintro ⟨t,⟨ht,b⟩,q⟩
    refine ⟨t-beginning n i,?_,?_,?_⟩
    · simpa [relative] using ht
    · simpa [ending] using q
    · simpa using b

omit [Fintype X] in
theorem wholeCount_meas [Finite X] (n : ℕ) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) {B : Set
    (PositiveRay X)}
    (mB : MeasurableSet B) : Measurable (fun f=>observedMarked n x e (wholeTimes E B f) f) := by
  let : Fintype X := Fintype.ofFinite X
  have mm (i : Fin (2^n)) : MeasurableSet (wholeCell n i.val x e E B) :=
    (firstWhole_meas _ (mesh_pos n) x e (mE.preimage
      (measurable_const.add measurable_id)) mB).preimage
      (timeShift_meas _)
  have eq (f : RegularPath X) : observedMarked n x e (wholeTimes E B f) f=
      ∑ i : Fin (2^n),(wholeCell n i.val x e E B).indicator (fun _=>1) f := by
    unfold observedMarked
    apply Finset.sum_congr rfl
    intro i _
    have ex := wholeCell_exact n i.val x e E B f
    by_cases a : f∈wholeCell n i.val x e E B
    · rw [Set.indicator_of_mem a,Set.indicator_of_mem (ex.mp a)]
    · rw [Set.indicator_of_notMem a,Set.indicator_of_notMem (mt ex.mpr a)]
  simp_rw [eq]
  exact Finset.measurable_sum _ (fun i _=>measurable_const.indicator (mm i))

/-- Counting measure on directed jumps in the specified time set, pushed to their future rays. -/
def pathCount (x e : X) (E : Set ℝ) (f : RegularPath X) : Measure (PositiveRay X) :=
  (Measure.count.restrict (jumpSet f x e∩E)).map (fun t=>wholeAfter t f)

omit [Fintype X] in
omit [DecidableEq X] in
theorem pathCount_apply [Finite X]
    (x e : X) (E : Set ℝ) (f : RegularPath X) {B : Set (PositiveRay X)} (mB :
    MeasurableSet B) :
    pathCount x e E f B=((jumpSet f x e∩wholeTimes E B f).ncard:ℝ≥0∞) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have mt : Measurable (fun t=>wholeAfter t f) :=
    wholeAfter_meas.comp (measurable_id.prodMk measurable_const)
  have eq : (fun t=>wholeAfter t f) ⁻¹' B∩(jumpSet f x e∩E)=jumpSet f x e∩wholeTimes E B f := by
    ext t
    simp only [mem_inter_iff,mem_preimage,wholeTimes,mem_ofPred_eq]
    tauto
  rw [pathCount,Measure.map_apply mt mB,Measure.restrict_apply (mB.preimage mt),eq,
    Measure.count_apply_finite _ ((finite_jumpSet f x e).inter_of_left
      _),Set.ncard_eq_toFinset_card _ ((finite_jumpSet f x e).inter_of_left _)]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
omit [IsProbabilityMeasure P] in
theorem pathCount_ae (x e : X) {E : Set ℝ} (mE : MeasurableSet E) {B : Set (PositiveRay X)}
    (mB : MeasurableSet B) : AEMeasurable (fun f=>pathCount x e E f B) P := by
  apply ((Measurable.iSup (fun n=>wholeCount_meas n x e mE mB)).aemeasurable).congr
  filter_upwards [good_ae C P law x e] with f g
  rw [pathCount_apply x e E f mB]
  exact marked_count_sup g (wholeTimes E B f)

include law in
/-- Expected finite point measure of the actual full native future
rays attached to all jumps of an ordered edge in a physical time test. -/
def wholeIntensity (x e : X) {E : Set ℝ} (mE : MeasurableSet E) : Measure (PositiveRay X) :=
  Measure.ofMeasurable (fun B _=>∫⁻ f,pathCount x e E f B ∂P) (by simp)
    (fun B mB dis=>by
      simp_rw [measure_iUnion dis mB]
      exact lintegral_tsum (fun i=>pathCount_ae C P law x e mE (mB i)))

include law in
theorem wholeIntensity_apply (x e : X) {E : Set ℝ} (mE : MeasurableSet E) {B : Set (PositiveRay X)}
    (mB : MeasurableSet B) :
    wholeIntensity C P law x e mE B=
      ∫⁻ f,((jumpSet f x e∩wholeTimes E B f).ncard:ℝ≥0∞) ∂P := by
  rw [wholeIntensity,Measure.ofMeasurable_apply _ mB]
  simp_rw [pathCount_apply x e E _ mB]

include law in
theorem wholeIntensity_finite (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    IsFiniteMeasure (wholeIntensity C P law x e mE) := by
  constructor
  rw [wholeIntensity_apply C P law x e mE MeasurableSet.univ]
  simp only [wholeTimes,mem_univ,Set.ofPred_true,inter_univ]
  rw [native_time_campbell C P law x e mE]
  apply lt_top_iff_ne_top.mpr
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  calc
    _≤volume (Ioo (0:ℝ) 1) := measure_mono inter_subset_right
    _=1 := by simp

end
end U12B179
