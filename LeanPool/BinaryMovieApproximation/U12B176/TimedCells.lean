/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.DirectedCount

/-! Retain the physical real time of each first-cell discovery.
Arbitrary elapsed-time sets, not just bins, can be preserved under
the monotone refinement. -/

@[expose] public section
namespace U12B176
open A62U12.Ideal A62U12.Path U12B172 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Pinned paths whose first directed jump is detected in the specified time set. -/
def firstMarked (h : ℝ) (x e : X) (E : Set ℝ) : Set (RegularPath X) :=
  emitted (atMicro x) h (seed x) ⁻¹' caught h x e E ∩ regPin 0 x

omit [Fintype X] in
theorem firstMarked_meas [Finite X] (h : ℝ) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    MeasurableSet (firstMarked h x e E) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((caught_meas h x e mE).preimage ((ray_meas _).comp (observeReg_meas _))).inter
        (regPin_meas _ _)

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem firstMarked_literal [Finite X]
    (f : RegularPath X) {h : ℝ} (hh : 0 < h) (x e : X) (E : Set ℝ) :
    f∈firstMarked h x e E↔∃ t∈E,First f 0 h x e t := by
  let : Fintype X := Fintype.ofFinite X
  let m:=emitted (atMicro x) h (seed x) f
  change ((firstTick h x m<h ∧ firstTick h x m∈E ∧ _) ∧ f.val 0=x)↔_
  constructor
  · rintro ⟨⟨ht,he,hg⟩,hx⟩
    have v : f∈firstDirected h x e := ⟨⟨ht,mem_univ _,hg⟩,hx⟩
    obtain ⟨t,ft⟩:=(movie_first_literal f h hh x e).mp v
    have tk := (first_hits_movie f ft).1
    exact ⟨t,tk ▸ he,ft⟩
  · rintro ⟨t,he,ft⟩
    obtain ⟨tk,⟨⟨ht,_,hg⟩,hx⟩⟩:=first_hits_movie f ft
    exact ⟨⟨ht,tk.symm ▸ he,hg⟩,hx⟩

/-- Translate absolute times into coordinates relative to the cell origin. -/
def relative (a : ℝ) (E : Set ℝ) : Set ℝ := (a + ·) ⁻¹' E

/-- Paths with a first marked directed jump in the indicated dyadic cell and absolute time set. -/
def markedCell (n i : ℕ) (x e : X) (E : Set ℝ) : Set (RegularPath X) :=
  timeShift (beginning n i) ⁻¹' firstMarked (mesh n) x e (relative (beginning n i) E)

omit [Fintype X] in
theorem marked_cell_meas [Finite X] (n i : ℕ) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    MeasurableSet (markedCell n i x e E) := by
  classical
  let := Fintype.ofFinite X
  exact
    (firstMarked_meas (mesh n) x e ((measurable_const.add measurable_id) mE)).preimage
        (timeShift_meas
        _)

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem marked_cell_literal [Finite X] (n i : ℕ) (x e : X) (E : Set ℝ) (f : RegularPath X) :
    f∈markedCell n i x e E↔∃ t∈E,First f (beginning n i) (ending n i) x e t := by
  let : Fintype X := Fintype.ofFinite X
  unfold markedCell
  rw [Set.mem_preimage,firstMarked_literal _ (mesh_pos n)]
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨_,hs,first_shift.mp h⟩
  · rintro ⟨t,ht,h⟩
    refine ⟨t-beginning n i,?_ ,first_shift.mpr (by simpa [ending] using h)⟩
    simpa [relative] using ht

/-- Number of dyadic cells in which a marked directed jump was observed. -/
def observedMarked (n : ℕ) (x e : X) (E : Set ℝ) (f : RegularPath X) : ℝ≥0∞ :=
  ∑ i : Fin (2^n),(markedCell n i.val x e E).indicator (fun _=>1) f

omit [Fintype X] in
theorem observedMarked_meas [Finite X] (n : ℕ) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    Measurable (observedMarked n x e E) := by
  let : Fintype X := Fintype.ofFinite X
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator (marked_cell_meas n i.val x e mE)

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem marked_count_card [Finite X] (n : ℕ) (x e : X) (E : Set ℝ) (f : RegularPath X) :
    observedMarked n x e E f=(retained f x e n∩E).ncard := by
  let : Fintype X := Fintype.ofFinite X
  let A (i : Fin (2^n)) := {t | First f (beginning n i.val) (ending n i.val) x e t}
  have ex : retained f x e n∩E=⋃ i,A i∩E := by
    ext s
    simp only [mem_inter_iff,retained,mem_iUnion]
    exact ⟨fun ⟨⟨i,h⟩,hE⟩=>⟨i,h,hE⟩,fun ⟨i,h,hE⟩=>⟨⟨i,h⟩,hE⟩⟩
  rw [ex,ncard_iUnion_of_finite (fun i=>(finite_first_set f _ _ x e).inter_of_left E)
    (fun i j ne=>(cells_disjoint f x e n ne).mono inter_subset_left inter_subset_left),
    finsum_eq_sum_of_fintype,Nat.cast_sum]
  unfold observedMarked
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f∈markedCell n i.val x e E
  · obtain ⟨t,hE,ht⟩ := (marked_cell_literal n i.val x e E f).mp h
    have a : A i ∩ E={t} := by
      ext s
      exact ⟨fun hs=>mem_singleton_iff.mpr
        (first_unique hs.1 ht),fun hs=>(mem_singleton_iff.mp hs).symm ▸ ⟨ht,hE⟩⟩
    rw [Set.indicator_of_mem h,a,ncard_singleton,Nat.cast_one]
  · have a : A i∩E=∅ := eq_empty_iff_forall_notMem.mpr
      (fun t hz=>h ((marked_cell_literal n i.val x e E f).mpr ⟨t,hz.2,hz.1⟩))
    rw [Set.indicator_of_notMem h]
    change (0:ℝ≥0∞)=↑(A i∩E).ncard
    simp [a]

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem marked_count_mono [Finite X] {f : RegularPath X} {x e : X} (g : Good f x e) (E : Set ℝ) :
    Monotone (fun n=>observedMarked n x e E f) := by
  let : Fintype X := Fintype.ofFinite X
  apply monotone_nat_of_le_succ
  intro n
  rw [marked_count_card,marked_count_card]
  exact_mod_cast ncard_le_ncard (inter_subset_inter_left _ (retained_step g n))
    ((finite_jumpSet f x e).subset ((inter_subset_left.trans (retained_subset f x e (n+1)))))

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem marked_count_sup [Finite X] {f : RegularPath X} {x e : X} (g : Good f x e) (E : Set ℝ) :
    (⨆ n,observedMarked n x e E f)=(jumpSet f x e∩E).ncard := by
  classical
  let := Fintype.ofFinite X
  apply le_antisymm
  · apply iSup_le
    intro n
    rw [marked_count_card]
    exact_mod_cast ncard_le_ncard (inter_subset_inter_left _ (retained_subset f x e n))
      ((finite_jumpSet f x e).inter_of_left E)
  · obtain ⟨n,hn⟩ := (all_jumps_eventually g).exists
    rw [←hn,←marked_count_card]
    exact le_iSup (fun k : ℕ=>observedMarked k x e E f) n

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_marked_first_mass (h : ℝ) (hh : 0 ≤ h) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    P (firstMarked h x e E)=ENNReal.ofReal (C.π x)*
      ∫⁻ s in E∩Ioo 0 h,ENNReal.ofReal (nativeRace C x e s) := by
  have mm : Measurable (emitted (atMicro x) h (seed x)) :=
    (ray_meas _).comp (observeReg_meas _)
  have v := actual_first_jump C P law h hh x e mE
  rw [Measure.map_apply mm (caught_meas _ _ _ mE),pinned,_root_.smul_apply,smul_eq_mul,
    Measure.restrict_apply ((caught_meas _ _ _ mE).preimage mm)] at v
  change (ENNReal.ofReal (C.π x))⁻¹*P (firstMarked h x e E)=_ at v
  rw [←v,←mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (C.positive x)).ne'
    ENNReal.ofReal_ne_top,one_mul]

end
end U12B176
