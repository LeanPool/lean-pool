/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B191.FinalRank

/-! The original held-reference endpoints are genuine source and
pre-terminal labels of the physical counted block. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 U12B188 U12B164
  MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- State label in the first entry of a length-tagged trace. -/
def frontLabel (z : AllTraces X) := (z.2 0).1
/-- State label in the final entry of a length-tagged trace. -/
def lastLabel (z : AllTraces X) := (z.2 (Fin.last z.1)).1

omit [DecidableEq X] in
omit [Fintype X] [MeasurableSingletonClass X] in
theorem frontLabel_meas : Measurable (frontLabel (X:=X)) :=
  sigma_measurable _ (fun _=>(measurable_pi_apply 0).fst)

omit [DecidableEq X] in
omit [Fintype X] [MeasurableSingletonClass X] in
theorem lastLabel_meas : Measurable (lastLabel (X:=X)) :=
  sigma_measurable _ (fun n=>(measurable_pi_apply (Fin.last n)).fst)

/-- Paths with a jump at zero from the specified state into the opposite side of the gate. -/
def departMark (d : X → Bool) (x : X) : Set (RegularPath X) :=
  ⋃ e : Inside (opp d),edgeAtZero x (e:X)

omit [DecidableEq X] [Fintype X] in
theorem departMark_meas [Finite X] (d : X → Bool) (x : X) : MeasurableSet (departMark d x) := by
  classical
  let := Fintype.ofFinite X
  exact
    MeasurableSet.iUnion (fun e=>edgeAtZero_meas x (e:X))

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem depart_count_sum (d : X → Bool) (x : X) (f : RegularPath X) :
    nativeCount (opp d) 0 (anchored (departMark d x)) f=
      ∑ e : Inside (opp d),nativeCount (opp d) 0 (anchored (edgeAtZero x (e:X))) f := by
  classical
  let E (e : Inside (opp d)) := retainedIngress (opp d) 0 (anchored (edgeAtZero x (e:X))) f
  have eq : retainedIngress (opp d) 0 (anchored (departMark d x)) f=⋃ e,E e := by
    ext t
    constructor
    · rintro ⟨w,g,j⟩
      change timeShift t f∈departMark d x at j
      obtain ⟨e,je⟩:=mem_iUnion.mp j
      exact mem_iUnion.mpr ⟨e,w,g,je⟩
    · intro hj
      obtain ⟨e,w,g,j⟩:=mem_iUnion.mp hj
      exact ⟨w,g,mem_iUnion.mpr ⟨e,j⟩⟩
  have dis : Pairwise (Disjoint on E) := by
    intro a b ne
    apply disjoint_left.mpr
    intro t ta tb
    have ja : Jump (timeShift t f) x (a:X) 0 := ta.2.2
    have jb : Jump (timeShift t f) x (b:X) 0 := tb.2.2
    exact ne (Subtype.ext ((jump_labels_unique ja jb).2))
  simp_rw [nativeCount_as_measure]
  rw [eq,measure_iUnion (μ:=Measure.count) dis
    (fun e=>(retainedIngress_finite (opp d) 0 (anchored (edgeAtZero x
      (e:X))) f).measurableSet),tsum_fintype]

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem opposite_exit_sum (C : Rival X) (d : X → Bool) (x : Inside d) :
    (∑ e : Inside (opp d),C.rate x e)=U12B161.totalExit C d x := by
  unfold U12B161.totalExit
  have a := split_color_sum d (fun e=>C.rate x e)
  have b := palette_sum d (fun e=>C.rate x e)
  linarith only [a,b]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem front_tag_literal (seed : X) (d : X → Bool) (k n : ℕ) (f : RegularPath X)
    (h : wholeMovie f ∈ observedStop d k n univ) :
    frontLabel (taggedRead seed d k (wholeMovie f))=f.val 0 := by
  rw [tagged_at seed d k n _ h]
  rfl

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem last_tag_literal (seed : X) (d : X → Bool) (k n : ℕ) (f : RegularPath X)
    (hr : fullReady (wholeMovie f)) (a : Bilateral d f) (b : Bilateral (opp d) f)
    (root : ingress d f 0) (hk : 0 < k) (h : wholeMovie f ∈ observedStop d k n univ) (x : X) :
    lastLabel (taggedRead seed d k (wholeMovie f))=x↔
      f∈rerootEvent (toCentral d (2*k-1)) (departMark d x) := by
  let c := clockTime (wholeMovie f)
  have jump : Jump f (f.val (c n)) (f.val (c (n+1))) (c (n+1)) :=
    first_is_jump (step_native_clock f hr n)
  have endEq := terminal_matches_rank d f hr a b root hk h
  have hB : (opp d) (f.val (c (n+1)))=true := by
    rw [←atState_native f hr (n+1)]
    simp [opp,((stop_iff_rank d k n (wholeMovie f)).mp h).2.2]
  rw [tagged_at seed d k n _ h]
  change ((readPrefix (n+1) (wholeMovie f)).1 (Fin.last n)).1=x↔_
  rw [prefix_coord,Fin.val_last,atState_native f hr n]
  change f.val (c n)=x↔timeShift (toCentral d (2*k-1) (0,f)) f∈departMark d x
  rw [←endEq]
  constructor
  · rintro rfl
    apply mem_iUnion.mpr
    exact ⟨⟨f.val (c (n+1)),hB⟩,(jump_shift (f:=f) (a:=c (n+1)) (t:=0)).mpr (by simpa using jump)⟩
  · intro j
    obtain ⟨e,je⟩:=mem_iUnion.mp j
    have h' : Jump (timeShift (c (n+1)) f) x (e:X) 0 := je
    have j' : Jump f x (e:X) (c (n+1)) := by
      simpa using (jump_shift (f:=f) (a:=c (n+1)) (t:=0)).mp h'
    exact (jump_labels_unique jump j').1

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_departure_flux (seed : X) (d : X → Bool) (x : Inside d) :
    (∫⁻ f,nativeCount (opp d) 0 (anchored (departMark d x)) f ∂P)=
      ENNReal.ofReal (C.π x*U12B161.totalExit C d x) := by
  simp_rw [depart_count_sum]
  rw [lintegral_finsetSum' (μ:=P) (Finset.univ : Finset (Inside (opp d))) (fun e _=>
    native_count_ae C P law seed (opp d) 0 (anchored_meas (edgeAtZero_meas (x:X) (e:X))))]
  have v (e : Inside (opp d)) := native_ingress_edge C P law (opp d)
    (x:=(x:X)) (e:=(e:X)) (by simp [opp,x.property]) e.property
  simp_rw [v,A62U12.Ideal.flux,←ENNReal.ofReal_sum_of_nonneg (fun e _=>mul_nonneg (C.positive _).le
    (C.nonneg ..)),
    ←Finset.mul_sum,opposite_exit_sum]

include law in
theorem outer_full_ready (seed : X) (d : X → Bool) :
    ∀ᵐ f ∂P,∀ t∈unitCell 0,ingress d f t→fullReady (wholeAfter t f) := by
  let B : Set (PositiveRay X) := {m | ¬fullReady m}
  have mB : MeasurableSet B := fullReady_meas.compl
  have h : (∫⁻ f,nativeCount d 0 (outerFutureMark B) f ∂P)=0 :=
    (outerRay_native C P law d mB).trans (outerRay_ready_null C P law d)
  have m := native_count_ae C P law seed d 0 (anchored_meas (mB.preimage wholeMovie_meas))
  have ae := (lintegral_eq_zero_iff' m).mp h
  filter_upwards [ae] with f hz t tw ig
  by_contra no
  let T := retainedIngress d 0 (outerFutureMark B) f
  have z : T.ncard=0 := by
    change (T.ncard:ℝ≥0∞)=0 at hz
    exact_mod_cast hz
  have c : T=∅ := (Set.ncard_eq_zero (retainedIngress_finite d 0 (outerFutureMark B) f)).mp z
  have mem : t∈T := ⟨tw,ig,no⟩
  rw [c] at mem
  exact mem.elim

include law in
theorem outer_ready_recurrent (seed : X) (d : X → Bool) :
    ∀ᵐ f ∂P,∀ t∈unitCell 0,ingress d f t→
      fullReady (wholeAfter t f)∧Bilateral d (timeShift t f)∧Bilateral (opp d) (timeShift t f)∧
      ingress d (timeShift t f) 0 := by
  have ar : ∀ᵐ f ∂P,Bilateral d f := eventually_all.mpr (fun fw=>native_recurrent C P law seed d fw)
  have br : ∀ᵐ f ∂P,Bilateral (opp d) f := eventually_all.mpr (fun fw=>native_recurrent C P law seed
    (opp d) fw)
  filter_upwards [outer_full_ready C P law seed d,ar,br] with f ready a b t tw ig
  exact ⟨ready t tw ig,bilateral_timeShift d f t a,bilateral_timeShift (opp d) f t b,
    (ingress_shift d f t 0).mpr (by simpa using ig)⟩

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem counts_congr {d : X → Bool} {H J : Set (Points X)} {f : RegularPath X}
    (eq : ∀ t ∈ unitCell 0, ingress d f t → ((t, f) ∈ H ↔ (t, f) ∈ J)) :
    nativeCount d 0 H f = nativeCount d 0 J f := by
  unfold nativeCount
  congr 2
  ext t
  exact
    ⟨fun ⟨ti, i, m⟩ => ⟨ti, i, (eq t ti i).mp m⟩, fun ⟨ti, i, m⟩ =>
      ⟨ti, i, (eq t ti i).mpr m⟩⟩

include law in
theorem held_test_as_outer_count (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    {S : Set (AllTraces X)} (mS : MeasurableSet S) :
    U12B169.law C d k S=
      ∫⁻ f,nativeCount d 0 (outerFutureMark (taggedRead seed d k ⁻¹' S)) f ∂P := by
  rw [outerRay_native C P law d (mS.preimage (taggedRead_meas seed d k)),
    ←physicalHeld_eq_CP38 C P law seed d k hk,physicalHeld,Measure.map_apply (taggedRead_meas seed d
      k) mS]

include law in
theorem held_front_marginal (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) (x : Inside d) :
    U12B169.law C d k {z | frontLabel z=(x:X)}=ENNReal.ofReal (entering C d x) := by
  rw [held_test_as_outer_count C P law seed d k hk
    (measurableSet_eq_fun frontLabel_meas measurable_const)]
  refine (lintegral_congr_ae ((outer_ready_recurrent C P law seed d).mono (fun f good=>?_))).trans
    (native_ingress_state C P law d x)
  apply counts_congr
  intro t tw ig
  obtain ⟨ready,a,_,p0⟩:=good t tw ig
  obtain ⟨n,hit⟩:=physical_stopping_exists d (timeShift t f) a p0 ready k hk
  change frontLabel (taggedRead seed d k (wholeMovie
    (timeShift t f)))=(x:X)↔(timeShift t f).val 0=(x:X)
  rw [front_tag_literal seed d k n _ hit]

include law in
/-- Exact last-state marginal of the actual held law, using the
pre-jump state at the true terminal A→B crossing. -/
theorem held_last_marginal (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) (x : Inside d) :
    U12B169.law C d k {z | lastLabel z=(x:X)}=
      ENNReal.ofReal (C.π x*U12B161.totalExit C d x) := by
  rw [held_test_as_outer_count C P law seed d k hk
    (measurableSet_eq_fun lastLabel_meas measurable_const)]
  calc
    _=(∫⁻ f,nativeCount d 0 (anchored (rerootEvent (toCentral d (2*k-1))
      (departMark d x))) f ∂P) := by
      apply lintegral_congr_ae
      refine (outer_ready_recurrent C P law seed d).mono (fun f good=>counts_congr
        (fun t tw ig=>?_))
      obtain ⟨ready,a,b,p0⟩:=good t tw ig
      obtain ⟨n,hit⟩:=physical_stopping_exists d (timeShift t f) a p0 ready k hk
      exact last_tag_literal seed d k n (timeShift t f) ready a b p0 hk hit x
    _=_ := by rw [native_odd_phase C P law seed d (2*k-1) (departMark_meas _ _),
      native_departure_flux C P law seed d x]

end
end U12B191
