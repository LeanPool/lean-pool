/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.Neighbours

/-! Stationary native crossing mass transport on true physical
integer cells. Marks are arbitrary measurable tests on the whole
actual path anchored at the source crossing. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
/-- A marked time together with the underlying regular path. -/
abbrev Points (X : Type*) := ℝ×RegularPath X

/-- Restrict a point event to selectors whose output falls in the specified unit cell. -/
def slice (F : Points X → ℝ) (a : ℝ) (H : Set (Points X)) := H∩F ⁻¹' unitCell a

omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem slice_meas {F : Points X → ℝ} (mF : Measurable F) (a : ℝ)
    {H : Set (Points X)} (mH : MeasurableSet H) : MeasurableSet (slice F a H) :=
  mH.inter (measurableSet_Ico.preimage mF)

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem nativeCount_split [Finite X] (d : X → Bool) (a : ℝ) {F : Points X → ℝ} (_mF : Measurable F)
    {H : Set (Points X)} (_mH : MeasurableSet H) (f : RegularPath X) :
    nativeCount d a H f=∑' j : ℤ,nativeCount d a (slice F (j:ℝ) H) f := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let D (j : ℤ) := retainedIngress d a (slice F (j:ℝ) H) f
  have union : (⋃ j,D j)=retainedIngress d a H f := by
    ext t
    simp only [mem_iUnion]
    exact ⟨fun ⟨j,h⟩=>⟨h.1,h.2.1,h.2.2.1⟩,
      fun h=>⟨⌊F (t,f)⌋,h.1,h.2.1,h.2.2,cell_floor.mpr rfl⟩⟩
  have dis : Pairwise (Disjoint on D) := by
    intro i j ne
    apply disjoint_left.mpr
    intro t hi hj
    exact ne ((cell_floor.mp hi.2.2.2).symm.trans (cell_floor.mp hj.2.2.2))
  have mD (j : ℤ) : MeasurableSet (D j) :=
    (retainedIngress_finite d a (slice F (j:ℝ) H) f).measurableSet
  simp_rw [nativeCount_as_measure]
  exact (congrArg Measure.count union).symm.trans (measure_iUnion dis mD)

/-- Pull a path event back to points by shifting the marked origin to zero. -/
def anchored (B : Set (RegularPath X)) : Set (Points X) :=
  (fun p=>timeShift p.1 p.2) ⁻¹' B

omit [DecidableEq X] in
omit [Fintype X] in
theorem anchored_meas [Finite X] {B : Set (RegularPath X)} (m : MeasurableSet B) :
    MeasurableSet (anchored B) := by
  classical
  let := Fintype.ofFinite X
  exact
    m.preimage shift_flow_meas

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem markShift_anchored [Finite X] (a : ℝ) (B : Set (RegularPath X)) :
    markShift a (anchored B)=anchored B := by
  let : Fintype X := Fintype.ofFinite X
  ext p
  change timeShift (a+p.1) (timeShift (-a) p.2)∈B ↔ timeShift p.1 p.2∈B
  rw [timeShift_add,show -a+(a+p.1)=p.1 by ring]

/-- The selected time transforms compatibly when the path and its time origin are translated. -/
def EquivariantPoint (F : Points X → ℝ) : Prop :=
  ∀ a t f,F (a+t,f)=a+F (t,timeShift a f)

/-- Test a point event after replacing its time by the time selected from the same path. -/
def pullMark (G : Points X → ℝ) (H : Set (Points X)) : Set (Points X) :=
  (fun p=>(G p,p.2)) ⁻¹' H

omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem pullMark_meas {G : Points X → ℝ} (mG : Measurable G) {H : Set (Points X)} (mH :
    MeasurableSet H) :
    MeasurableSet (pullMark G H) := mH.preimage (mG.prodMk measurable_snd)

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem slice_shift [Finite X]
    {F : Points X → ℝ} (eqF : EquivariantPoint F) (a : ℝ) (B : Set (RegularPath X)) :
    markShift a (slice F a (anchored B))=slice F 0 (anchored B) := by
  let : Fintype X := Fintype.ofFinite X
  ext p
  have eq := eqF a p.1 (timeShift (-a) p.2)
  rw [timeShift_add,neg_add_cancel,timeShift_zero] at eq
  change ((a+p.1,timeShift (-a) p.2)∈anchored B ∧
    F (a+p.1,timeShift (-a) p.2)∈unitCell a) ↔
      p∈anchored B ∧ F p∈unitCell 0
  rw [eq]
  have bo : (a+p.1,timeShift (-a) p.2)∈anchored B↔p∈anchored B := by
    change p∈markShift a (anchored B)↔_
    rw [markShift_anchored]
  rw [bo]
  exact and_congr_right (fun _=>by simp [unitCell])

/-- Forward and backward selectors pair all entrances of the two colorings bijectively along the
given path. -/
structure MatchLine (d e : X → Bool) (F G : Points X → ℝ) (f : RegularPath X) : Prop where
  forward : ∀ t,ingress d f t→ingress e f (F (t,f)) ∧ G (F (t,f),f)=t
  backward : ∀ s,ingress e f s→ingress d f (G (s,f)) ∧ F (G (s,f),f)=s

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem matched_cell_count {d e : X → Bool} {F G : Points X → ℝ} {f : RegularPath X}
    (h : MatchLine d e F G f) (a b : ℝ) (H : Set (Points X)) :
    nativeCount d a (slice F b H) f=nativeCount e b (slice G a (pullMark G H)) f := by
  let S := retainedIngress d a (slice F b H) f
  let D := retainedIngress e b (slice G a (pullMark G H)) f
  have inj : Set.InjOn (fun t=>F (t,f)) S := by
    intro t ht u hu eq
    have h1 := (h.forward t ht.2.1).2
    have h2 := (h.forward u hu.2.1).2
    change F (t,f)=F (u,f) at eq
    rw [←h1,←h2,eq]
  have eq : (fun t=>F (t,f)) '' S=D := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      have v := h.forward t ht.2.1
      refine ⟨ht.2.2.2,v.1,?_⟩
      change (G (F (t,f),f),f)∈H ∧ G (F (t,f),f)∈unitCell a
      rw [v.2]
      exact ⟨ht.2.2.1,ht.1⟩
    · intro hs
      obtain ⟨e',ret⟩:=h.backward s hs.2.1
      refine ⟨G (s,f),⟨hs.2.2.2,e',hs.2.2.1,?_⟩,ret⟩
      change F (G (s,f),f)∈unitCell b
      rw [ret]
      exact hs.1
  change (S.ncard:ℝ≥0∞)=(D.ncard:ℝ≥0∞)
  rw [←eq,inj.ncard_image]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
omit [IsProbabilityMeasure P] in
theorem expected_count_shift (seed : X) (d : X → Bool) (a b : ℝ)
    {H : Set (Points X)} (mH : MeasurableSet H) :
    (∫⁻ f,nativeCount d (a+b) H f ∂P)=∫⁻ f,nativeCount d b (markShift a H) f ∂P := by
  let m := native_time_shift C P law seed a
  calc
    _=(∫⁻ f,nativeCount d b (markShift a H) (timeShift a f) ∂P) :=
      lintegral_congr (fun f=>(nativeCount_shift d a b H f).symm)
    _=(∫⁻ f,nativeCount d b (markShift a H) f ∂(P.map (timeShift a))) := by
      symm
      apply lintegral_map'
      · rw [m.map_eq]
        exact native_count_ae C P law seed d b (markShift_meas a mH)
      · exact m.measurable.aemeasurable
    _=_ := by rw [m.map_eq]

include law in
omit [IsProbabilityMeasure P] in
theorem expected_count_split (seed : X) (d : X → Bool) (a : ℝ)
    {F : Points X → ℝ} (mF : Measurable F) {H : Set (Points X)} (mH : MeasurableSet H) :
    (∫⁻ f,nativeCount d a H f ∂P)=∑' j : ℤ,∫⁻ f,nativeCount d a (slice F (j:ℝ) H) f ∂P := by
  simp_rw [nativeCount_split d a mF mH]
  exact lintegral_tsum (fun j=>native_count_ae C P law seed d a (slice_meas mF (j:ℝ) mH))

include law in
omit [IsProbabilityMeasure P] in
/-- True stationary crossing transport: split over destination cells,
translate the actual movie, then reassemble via a native matching. -/
theorem native_mark_transport (seed : X) (d e : X → Bool) {F G : Points X → ℝ}
    (mF : Measurable F) (mG : Measurable G) (eqF : EquivariantPoint F)
    (matchAE : ∀ᵐ f ∂P, MatchLine d e F G f) {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount d 0 (anchored B) f ∂P)=∫⁻ f,nativeCount e 0 (pullMark G
      (anchored B)) f ∂P := by
  have mH := anchored_meas mB
  rw [expected_count_split C P law seed d 0 mF mH,
    expected_count_split C P law seed e 0 mG (pullMark_meas mG mH)]
  calc
    _=(∑' j : ℤ,∫⁻ f,nativeCount d (-(j:ℝ)) (slice F 0 (anchored B)) f ∂P) := by
      apply tsum_congr
      intro j
      have v := expected_count_shift C P law seed d (j:ℝ) (-(j:ℝ)) (slice_meas mF (j:ℝ) mH)
      rw [add_neg_cancel,slice_shift eqF] at v
      exact v
    _=(∑' j : ℤ,∫⁻ f,nativeCount e 0 (slice G (-(j:ℝ)) (pullMark G (anchored B))) f ∂P) := by
      apply tsum_congr
      intro j
      exact lintegral_congr_ae (matchAE.mono (fun _ h=>matched_cell_count h _ _ (anchored B)))
    _=_ := by
      simp only [←Int.cast_neg]
      exact (Equiv.neg ℤ).tsum_eq (fun j : ℤ=>∫⁻ f,nativeCount e 0 (slice G (j:ℝ) (pullMark G
        (anchored B))) f ∂P)

end
end U12B182
