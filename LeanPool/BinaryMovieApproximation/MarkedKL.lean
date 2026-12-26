/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.MovieBin

/-! Supports the binary-movie formalization, beginning with `sigma_mk_meas`. -/

@[expose] public section
noncomputable section
namespace C195.MarkedKL
open Set Filter MeasureTheory InformationTheory
open A62U12.Path A62U12.Ideal U12B145 U12B176 U12B179 U12B184
open C195.ActualJump C195.RawDirectedCount C195.PalmAllocation C195.RawPalm C195.RawFirst
open C195.RawStopped
open C195.TwoPalm C195.ActualFlank C195.MovieBin
open scoped Topology ENNReal NNReal





section Sigma
variable {I : Type*} {Y : I → Type*} [my : ∀ i, MeasurableSpace (Y i)]

open scoped Classical in
theorem sigma_mk_meas (i : I) : Measurable (Sigma.mk i : Y i→Sigma Y) :=
  Measurable.of_le_map (iInf_le (fun j=>(my j).map (Sigma.mk j)) i)

open scoped Classical in
theorem sigma_measurable {D : Type*} [MeasurableSpace D] {f : Sigma Y → D}
    (h : ∀ i, Measurable (f ∘ Sigma.mk i)) : Measurable f :=
  Measurable.of_comap_le (le_iInf fun i=>MeasurableSpace.comap_le_iff_le_map.2 (h i))

open scoped Classical in
/-- Combine weighted component measures on the disjoint union of their fibers. -/
def bundle (w : I → ℝ≥0∞) (ν : ∀ i, Measure (Y i)) : Measure (Sigma Y) :=
  Measure.sum fun i=>w i • (ν i).map (Sigma.mk i)

open scoped Classical in
theorem bundle_mass (w : I → ℝ≥0∞) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (ν i)] :
    bundle w ν univ=∑' i,w i := by
  rw [bundle,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,smul_eq_mul,Measure.map_apply (sigma_mk_meas _),MeasurableSet.univ,
    preimage_univ,measure_univ,mul_one]

open scoped Classical in
theorem bundle_finite (w : I → ℝ≥0∞) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (ν i)] (h : (∑' i, w i) ≠ ⊤) :
    IsFiniteMeasure (bundle w ν) :=
  ⟨(bundle_mass w ν).symm ▸ lt_top_iff_ne_top.mpr h⟩

open scoped Classical in
theorem density_map_pull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {g : A → B} (mg : Measurable g) {f : B → ℝ≥0∞} (mf : Measurable f) :
    (μ.map g).withDensity f=(μ.withDensity (f ∘ g)).map g := by
  ext s ms
  rw [withDensity_apply _ ms,Measure.map_apply mg ms,withDensity_apply _ (mg ms),
    setLIntegral_map ms mf mg]
  rfl

open scoped Classical in
theorem bundle_density (w : I → ℝ≥0∞) (ν : ∀ i, Measure (Y i))
    {f : Sigma Y → ℝ≥0∞} (mf : Measurable f) :
    (bundle w ν).withDensity f=bundle w (fun i=>(ν i).withDensity (f ∘ Sigma.mk i)) := by
  simp_rw [bundle,withDensity_sum,withDensity_smul_measure,density_map_pull _ (sigma_mk_meas _) mf]

open scoped Classical in
theorem bundle_integral (w : I → ℝ≥0∞) (ν : ∀ i, Measure (Y i))
    {f : Sigma Y → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x,f x ∂bundle w ν)=∑' i,w i*(∫⁻ y,f ⟨i,y⟩ ∂ν i) := by
  rw [bundle,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_map mf (sigma_mk_meas _)]

open scoped Classical in
theorem bundle_map {D : Type*} [MeasurableSpace D] (w : I → ℝ≥0∞)
    (ν : ∀ i, Measure (Y i)) {f : Sigma Y → D} (mf : Measurable f) :
    (bundle w ν).map f=Measure.sum (fun i=>w i • (ν i).map (f ∘ Sigma.mk i)) := by
  ext s ms
  rw [Measure.map_apply mf ms,bundle,Measure.sum_apply _ (mf ms),Measure.sum_apply _ ms]
  simp_rw [smul_apply,smul_eq_mul,Measure.map_apply (sigma_mk_meas _) (mf ms),
    Measure.map_apply (mf.comp (sigma_mk_meas _)) ms,preimage_comp]

open scoped Classical in
theorem kl_with_density {D : Type*} [MeasurableSpace D]
    (μ ν : Measure D) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : D → ℝ≥0∞} (mg : Measurable g) (density : ν.withDensity g = μ) :
    klDiv μ ν=∫⁻ z,ENNReal.ofReal (klFun (g z).toReal) ∂ν := by
  have hμν : μ ≪ ν := density ▸ withDensity_absolutelyContinuous _ _
  rw [klDiv_eq_lintegral_klFun_of_ac hμν]
  have rr := Measure.rnDeriv_withDensity ν mg
  rw [density] at rr
  exact lintegral_congr_ae (rr.mono fun z h=>congrArg (fun t : ℝ≥0∞=>ENNReal.ofReal
    (klFun t.toReal)) h)

open scoped Classical in
/-- Kullback-Leibler divergence on a tagged disjoint union with
identical (not necessarily normalized) bin weights. Zero weights
are allowed and cost nothing. No finite truncation and no finite
weighted entropy assumption are required for the identity. -/
theorem same_weight_kl (w : I → ℝ≥0∞)
    (μ ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (total : (∑' i, w i) ≠ ⊤) (ac : ∀ i, μ i ≪ ν i) :
    klDiv (bundle w μ) (bundle w ν)=∑' i,w i*klDiv (μ i) (ν i) := by
  let g : Sigma Y→ℝ≥0∞:=fun z=>(μ z.1).rnDeriv (ν z.1) z.2
  have mg : Measurable g := sigma_measurable (fun i=>by
    change Measurable ((μ i).rnDeriv (ν i))
    exact Measure.measurable_rnDeriv _ _)
  let _ : IsFiniteMeasure (bundle w μ) := bundle_finite w μ total
  let _ : IsFiniteMeasure (bundle w ν) := bundle_finite w ν total
  have D : (bundle w ν).withDensity g=bundle w μ := by
    rw [bundle_density w ν mg]
    congr 1
    funext i
    exact Measure.withDensity_rnDeriv_eq (μ i) (ν i) (ac i)
  rw [kl_with_density (bundle w μ) (bundle w ν) mg D,
    bundle_integral w ν (show Measurable (fun z=>ENNReal.ofReal (klFun (g z).toReal)) by fun_prop)]
  simp_rw [klDiv_eq_lintegral_klFun_of_ac (ac _)]
  rfl

end Sigma


section Actual
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : StationaryRates X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : rawHiddenLaw C (P.map Subtype.val))

open scoped Classical in
/-- Specify a state itinerary without restricting any of its holding times. -/
def wordTape (S : List X) : Tape X := S.map (fun j=>(j, (univ : Set ℝ)))

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem wordTape_length (S : List X) : (wordTape S).length=S.length :=
  List.length_map _

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem wordTape_meas (S : List X) : ∀ k∈wordTape S,MeasurableSet k.2 := by
  intro k h
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
  exact MeasurableSet.univ

open scoped Classical in
/-- Future rays that follow the given state word, without restrictions on the holding durations. -/
def fixedWord (S : List X) : Set (PositiveRay X) := tapeTest (wordTape S) univ

open scoped Classical in
theorem fixedWord_meas (S : List X) : MeasurableSet (fixedWord S) :=
  tapeTest_meas (wordTape S) (wordTape_meas S) MeasurableSet.univ

open scoped Classical in
/-- Successive jump-label test read recursively from the future ray. -/
def labelWord : List X→Set (PositiveRay X)
  | [] => univ
  | j::S => step ⁻¹' (univ ×ˢ ({j} ×ˢ labelWord S))

open scoped Classical in
theorem labelWord_meas (S : List X) : MeasurableSet (labelWord S) := by
  induction S with
  | nil => exact MeasurableSet.univ
  | cons j S ih =>
    exact (MeasurableSet.univ.prod ((measurableSet_singleton j).prod ih)).preimage step_meas

open scoped Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem fixed_eq_label (S : List X) (z : PositiveRay X) (h : ready S.length z) :
    z∈fixedWord S ↔ z∈labelWord S := by
  induction S generalizing z with
  | nil => rfl
  | cons j S ih =>
    change 0<(step z).1 ∧ ready S.length (step z).2.2 at h
    change ((step z).1∈((univ:Set ℝ)∩Ioi 0) ∧ (step z).2.1∈({j}:Set X) ∧
      (step z).2.2∈fixedWord S) ↔
      ((step z).1∈(univ:Set ℝ) ∧ (step z).2.1∈({j}:Set X) ∧ (step z).2.2∈labelWord S)
    simp [h.1,ih _ h.2]

open scoped Classical in
/-- Extract the first `n` holding times and return the unused remainder of the future ray. -/
def holdRead : (n : ℕ)→PositiveRay X→HoldVector n × PositiveRay X
  | 0,z => ((),z)
  | n+1,z => let h:=step z; let R:=holdRead n h.2.2; ((h.1,R.1),R.2)

open scoped Classical in
theorem holdRead_meas (n : ℕ) : Measurable (holdRead (X:=X) n) := by
  induction n with
  | zero => exact measurable_const.prodMk measurable_id
  | succ n ih =>
    exact (step_meas.fst.prodMk (ih.comp step_meas.snd.snd).fst).prodMk (ih.comp
      step_meas.snd.snd).snd

open scoped Classical in
/-- Sequence of total exit rates encountered along the given itinerary from state `x`. -/
def rateWord : (x : X) → (S : List X) → Fin S.length→ℝ
  | _,[] => Fin.elim0
  | x,j::S => Fin.cons (exitRate C x) (rateWord j S)

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem rateWord_pos (x : X) (hx : Active C x) (S : List X)
    (good : positivePlan C x (wordTape S)) : ∀ i,0<rateWord C x S i := by
  induction S generalizing x with
  | nil => intro i;exact i.elim0
  | cons j S ih =>
    have g : 0<C.rate x j ∧ positivePlan C j (wordTape S) := good
    exact Fin.cases hx.2 (ih j (arrival_active C hx.1 g.1) g.2)

open scoped Classical in
/-- Product of the itinerary holding-time law and the future law pinned at its terminal state. -/
def heldFiber (x : X) (S : List X) : Measure (HoldVector S.length × PositiveRay X) :=
  (itineraryHolds S.length (rateWord C x S)).prod (postPin C P (terminal x (wordTape S)))

open scoped Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem expHold_eq_hold (x : X) : expHold C x=holdLaw (exitRate C x) := by
  unfold expHold holdLaw holdDensity
  congr 1
  funext t
  rw [mul_comm]

open scoped Classical in
include law in
theorem actual_step_integral (x : X) (hx : Active C x) {G : (ℝ × X × PositiveRay X) → ℝ≥0∞}
    (mG : Measurable G) :
    (∫⁻ z,G (step z) ∂postPin C P x)=
      ∑ e,∫⁻ t,∫⁻ z,G (t,e,z) ∂postPin C P e ∂gap C x e := by
  have M := step_payoff C P law x hx mG
  rw [←M]
  apply lintegral_congr_ae
  filter_upwards [pin_start_ray C P x] with z pin
  change G (firstRec (stateZero z) z)=_
  rw [pin]

open scoped Classical in
include law in
/-- Arbitrary measurable readout, not just an event rectangle: the
exact word has its own heterogeneous genuine held-clock product and
the unaltered real remaining ray at its terminal state. -/
theorem actual_word_payoff (x : X) (hx : Active C x) (S : List X)
    (good : positivePlan C x (wordTape S))
    {F : HoldVector S.length × PositiveRay X → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ z,((labelWord S).indicator (F ∘ holdRead S.length)) z ∂postPin C P x)=
      embedded C x (wordTape S)*(∫⁻ z,F z ∂heldFiber C P x S) := by
  induction S generalizing x with
  | nil =>
    have e : labelWord (X:=X) []=univ := rfl
    simp only [e,indicator_univ,Function.comp_apply,heldFiber,wordTape,List.map_nil,List.length_nil,
      holdRead,itineraryHolds,embedded,one_mul,terminal]
    let _ : IsFiniteMeasure (postPin C P x) := postPin_finite C P law x
    let Z : Measure (HoldVector ([] : List X).length) := Measure.dirac ()
    change _=∫⁻ z,F z ∂(Z.prod (postPin C P x))
    have h := lintegral_prod (μ:=Z) (ν:=postPin C P x) F mF.aemeasurable
    rw [h]
    exact (lintegral_dirac' _ (Measurable.lintegral_prod_right' mF)).symm
  | cons j S ih =>
    have gj : 0<C.rate x j ∧ positivePlan C j (wordTape S) := good
    have jx : Active C j := arrival_active C hx.1 gj.1
    have ma : Measurable (fun q : ℝ×(HoldVector S.length × PositiveRay X)=>((q.1,q.2.1),q.2.2) :
      ℝ × (HoldVector S.length × PositiveRay X) → HoldVector (j::S).length × PositiveRay X) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    let G : (ℝ×X×PositiveRay X)→ℝ≥0∞ := fun q =>
      if q.2.1=j then (labelWord S).indicator
        (fun z=>F ((q.1,(holdRead S.length z).1),(holdRead S.length z).2)) q.2.2 else 0
    have mG : Measurable G := by
      apply Measurable.ite (measurableSet_eq_fun measurable_snd.fst
        measurable_const) _ measurable_const
      have mm : Measurable (fun q : ℝ×X×PositiveRay X=>(q.1,holdRead S.length q.2.2)) :=
        measurable_fst.prodMk ((holdRead_meas S.length).comp measurable_snd.snd)
      change Measurable (((fun q : ℝ×X×PositiveRay X=>q.2.2) ⁻¹' labelWord S).indicator
        (F ∘ (fun p : ℝ×(HoldVector S.length×PositiveRay X)=>((p.1,p.2.1),p.2.2)) ∘
          (fun q : ℝ×X×PositiveRay X=>(q.1,holdRead S.length q.2.2))))
      exact (mF.comp (ma.comp mm)).indicator ((labelWord_meas S).preimage measurable_snd.snd)
    have eq (z : PositiveRay X) :
        (labelWord (j::S)).indicator (F ∘ holdRead (j::S).length) z=G (step z) := by
      have em : z∈labelWord (j::S) ↔ (step z).2.1=j ∧ (step z).2.2∈labelWord S := by
        change ((step z).1∈(univ:Set ℝ) ∧ (step z).2.1∈({j}:Set X) ∧ (step z).2.2∈labelWord S) ↔ _
        simp
      simp only [Set.indicator_apply,em,G,Function.comp_apply]
      by_cases h1 : (step z).2.1=j <;> by_cases h2 : (step z).2.2∈labelWord S <;>
        simp [h1,h2,holdRead]
    simp_rw [eq]
    rw [actual_step_integral C P law x hx mG,Finset.sum_eq_single j]
    · simp only [G,ite_eq_left rfl]
      have hh (t : ℝ) : Measurable (fun z : HoldVector S.length×PositiveRay X=>F ((t,z.1),z.2)) :=
        mF.comp (ma.comp (measurable_prodMk_left (x:=t)))
      have fit (t : ℝ) : (∫⁻ z,(labelWord S).indicator
          (fun a=>F ((t,(holdRead S.length a).1),(holdRead S.length a).2)) z ∂postPin C P j)=
          embedded C j (wordTape S)*(∫⁻ z,F ((t,z.1),z.2) ∂heldFiber C P j S) :=
        ih j jx gj.2 (hh t)
      simp_rw [fit]
      rw [edge_gap_split C x j hx.2,expHold_eq_hold C x,lintegral_smul_measure,smul_eq_mul]
      let _ : IsFiniteMeasure (heldFiber C P j S) := by
        unfold heldFiber
        let _ : IsProbabilityMeasure (itineraryHolds S.length (rateWord C j S)) :=
          itineraryHolds_prob S.length _ (rateWord_pos C j jx S gj.2)
        let _ : IsFiniteMeasure (postPin C P (terminal j (wordTape S))) := postPin_finite C P law _
        infer_instance
      have ms : Measurable (fun t : ℝ=>∫⁻ z,F ((t,z.1),z.2) ∂heldFiber C P j S) :=
        Measurable.lintegral_prod_right' (mF.comp ma)
      rw [lintegral_const_mul _ ms]
      let μ := itineraryHolds S.length (rateWord C j S)
      let ν := postPin C P (terminal j (wordTape S))
      let _ : IsProbabilityMeasure μ := itineraryHolds_prob S.length _ (rateWord_pos C j jx S gj.2)
      let _ : IsFiniteMeasure ν := postPin_finite C P law _
      have unr : (∫⁻ t,∫⁻ z,F ((t,z.1),z.2) ∂(μ.prod ν) ∂holdLaw (exitRate C x)) =
          ∫⁻ z,F z ∂((holdLaw (exitRate C x)).prod μ).prod ν := by
        let μ' : Measure (HoldVector (j::S).length) := (holdLaw (exitRate C x)).prod μ
        change _=∫⁻ z,F z ∂μ'.prod ν
        rw [lintegral_prod (μ:=μ') (ν:=ν) F mF.aemeasurable]
        have nf : Measurable (fun y : ℝ×HoldVector S.length=>∫⁻ z,F (y,z) ∂ν) :=
          Measurable.lintegral_prod_right' mF
        change _=∫⁻ y : ℝ×HoldVector S.length,∫⁻ z,F (y,z) ∂ν ∂(holdLaw (exitRate C x)).prod μ
        rw [lintegral_prod _ nf.aemeasurable]
        apply lintegral_congr
        intro t
        rw [lintegral_prod _ (hh t).aemeasurable]
      change _ * (embedded C j (wordTape S) *
        (∫⁻ t,∫⁻ z,F ((t,z.1),z.2) ∂(μ.prod ν) ∂holdLaw (exitRate C x))) =
        _ * (∫⁻ z,F z ∂heldFiber C P x (j::S))
      rw [unr,←mul_assoc]
      rfl
    · intro e _ ej
      simp [G,ej]
    · simp

open scoped Classical in
include law in
theorem fixed_word_full_measure (x : X) (hx : Active C x) (S : List X)
    (good : positivePlan C x (wordTape S)) :
    ((postPin C P x).restrict (fixedWord S)).map (holdRead S.length)=
      embedded C x (wordTape S) • heldFiber C P x S := by
  ext E mE
  rw [Measure.map_apply (holdRead_meas S.length) mE,Measure.restrict_apply ((holdRead_meas S.length)
    mE),
    smul_apply,smul_eq_mul]
  have e := actual_word_payoff C P law x hx S good
    (F:=E.indicator (fun _=>(1:ℝ≥0∞))) (measurable_const.indicator mE)
  rw [lintegral_indicator_const mE,one_mul] at e
  have pt : ((fixedWord S).indicator
      ((E.indicator (fun _=>(1:ℝ≥0∞))) ∘ holdRead S.length)) =
      ((holdRead S.length) ⁻¹' E ∩ fixedWord S).indicator (fun _=>(1:ℝ≥0∞)) := by
    funext p
    simp only [Set.indicator_apply,Function.comp_apply,mem_inter_iff,mem_preimage]
    by_cases p1 : p∈fixedWord S <;> by_cases p2 : holdRead S.length p∈E <;> simp [p1,p2]
  have ae : (fun z => (labelWord S).indicator ((E.indicator
    (fun _=>(1:ℝ≥0∞))) ∘ holdRead S.length) z)
      =ᵐ[postPin C P x] (fun z => (fixedWord S).indicator ((E.indicator
        (fun _=>(1:ℝ≥0∞))) ∘ holdRead S.length) z) := by
    filter_upwards [all_finite_ready C P law x hx] with z valid
    simp only [Set.indicator_apply]
    rw [fixed_eq_label S z (valid S.length)]
  rw [lintegral_congr_ae ae,pt,lintegral_indicator_const (((holdRead_meas S.length) mE).inter
    (fixedWord_meas S)),one_mul] at e
  exact e


open scoped Classical in
/-- Fixed itinerary event intersected with the prescribed stopping rule on observed colors. -/
def wordStop (d : X → Bool) (S : List X) : Set (PositiveRay X) :=
  fixedWord S∩colorStop d S.length

open scoped Classical in
theorem wordStop_meas (d : X → Bool) (S : List X) : MeasurableSet (wordStop d S) :=
  (fixedWord_meas S).inter (colorStop_meas d S.length)

open scoped Classical in
include law in
theorem stopped_full_measure (d : X → Bool) (x : X) (hx : Active C x) (S : List X)
    (good : positivePlan C x (wordTape S)) (legal : colorPlan d x (wordTape S)) :
    ((postPin C P x).restrict (wordStop d S)).map (holdRead S.length)=
      embedded C x (wordTape S) • heldFiber C P x S := by
  have ae : wordStop d S=ᵐ[postPin C P x] fixedWord S := by
    filter_upwards [pin_start_ray C P x] with p hp
    constructor
    · exact And.left
    · intro h
      have m := (tape_color_stop d x (wordTape S) (B:=univ) h hp).mpr legal
      rw [wordTape_length] at m
      exact ⟨h,m⟩
  rw [Measure.restrict_congr_set ae,fixed_word_full_measure C P law x hx S good]

open scoped Classical in
/-- Reference measure pairing the pinned pre-jump past with itinerary holds and the terminal
future. -/
def markedFiber (a x : X) (S : List X) : Measure (PastRay X ×
    (HoldVector S.length × PositiveRay X)) :=
  (beforePin C P a).prod (heldFiber C P x S)

open scoped Classical in
/-- Intensity of an entrance edge followed by the specified embedded state word. -/
def positiveWeight (a x : X) (S : List X) : ℝ≥0∞ :=
  ENNReal.ofReal (C.π a*C.rate a x)*embedded C x (wordTape S)

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem markedFiber_prob (a x : X) (S : List X) (flow : 0 < C.π a * C.rate a x)
    (good : positivePlan C x (wordTape S)) : IsProbabilityMeasure (markedFiber C P a x S) := by
  have ax : Active C x := ⟨dest_positive C a x flow,arrival_live C a x flow⟩
  have tar := (positive_plan_factors C x ax (wordTape S) good).2.2
  let _ : IsProbabilityMeasure (rawPin C P a) :=
    pin_probability C P law a (pos_of_mul_pos_left flow (C.nonneg _ _))
  let _ : IsProbabilityMeasure (rawPin C P (terminal x (wordTape S))) :=
    pin_probability C P law _ tar.1
  let _ : IsProbabilityMeasure (postPin C P (terminal x (wordTape S))) := by
    unfold postPin;infer_instance
  let _ : IsProbabilityMeasure (beforePin C P a) := by unfold beforePin;infer_instance
  let _ : IsProbabilityMeasure (itineraryHolds S.length (rateWord C x S)) :=
    itineraryHolds_prob S.length _ (rateWord_pos C x ax S good)
  unfold markedFiber heldFiber
  infer_instance

open scoped Classical in
include law in
/-- A literal measured stopped stratum with both entire external rays.
No flank-conditioned density premise: actual two-ray Palm law and
the actual held stopped-word induction prove this product. -/
theorem actual_both_flank_stratum (d : X → Bool) (a x : X) (S : List X)
    (flow : 0 < C.π a * C.rate a x) (good : positivePlan C x (wordTape S))
    (legal : colorPlan d x (wordTape S)) :
    (((twoIntensity C P law a x).map (Prod.map id (extendZero x))).restrict
      ((univ : Set (PastRay X)) ×ˢ wordStop d S)).map (Prod.map id (holdRead S.length)) =
      positiveWeight C a x S • markedFiber C P a x S := by
  have ax : Active C x := ⟨dest_positive C a x flow,arrival_live C a x flow⟩
  have mf : Measurable (Prod.map (id : PastRay X→PastRay X) (holdRead (X:=X) S.length)) :=
    measurable_id.prodMap (holdRead_meas S.length)
  let _ : IsFiniteMeasure (postPin C P x) := postPin_finite C P law x
  let _ : IsProbabilityMeasure (rawPin C P a) :=
    pin_probability C P law a (pos_of_mul_pos_left flow (C.nonneg _ _))
  let _ : IsProbabilityMeasure (beforePin C P a) := by unfold beforePin;infer_instance
  let _ : IsFiniteMeasure (heldFiber C P x S) := by
    let _ : IsProbabilityMeasure (itineraryHolds S.length (rateWord C x S)) :=
      itineraryHolds_prob S.length _ (rateWord_pos C x ax S good)
    let _ : IsFiniteMeasure (postPin C P (terminal x (wordTape S))) := postPin_finite C P law _
    unfold heldFiber
    infer_instance
  have g := two_sided_readouts C P law a x flow (id : PastRay X→PastRay X)
    (id : PositiveRay X→PositiveRay X) measurable_id measurable_id
  simp only [Function.id_comp,Measure.map_id] at g
  rw [g,Measure.restrict_smul,←Measure.prod_restrict,Measure.restrict_univ,
    Measure.map_smul _ mf.aemeasurable,
    ←Measure.map_prod_map _ _ measurable_id (holdRead_meas S.length),Measure.map_id,
    stopped_full_measure C P law d x ax S good legal,Measure.prod_smul_right,
        markedFiber,positiveWeight,
    smul_smul]

open scoped Classical in
/-- Elapsed time obtained by summing all the itinerary’s holding times. -/
def itineraryEnd : (n : ℕ)→HoldVector n→ℝ
  | 0,_=>0
  | n+1,v=>v.1+itineraryEnd n v.2

open scoped Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem holdRead_sum (n : ℕ) (z : PositiveRay X) :
    itineraryEnd n (holdRead n z).1=(blockClock n z).1 ∧ (holdRead n z).2=(blockClock n z).2 := by
  induction n generalizing z with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    dsimp only [holdRead,blockClock,itineraryEnd]
    obtain ⟨a,b⟩:=ih (step z).2.2
    exact ⟨congrArg (fun r=> (step z).1+r) a,b⟩

open scoped Classical in
theorem itineraryEnd_meas (n : ℕ) : Measurable (itineraryEnd n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_fst.add (ih.comp measurable_snd)

open scoped Classical in
theorem itineraryEnd_scale (n : ℕ) (v : HoldVector n) (c : ℝ) :
    itineraryEnd n (itineraryScale n (fun _=>true) c v)=c*itineraryEnd n v := by
  induction n with
  | zero => simp [itineraryEnd]
  | succ n ih =>
    change c*v.1+itineraryEnd n (itineraryScale n (fun _=>true) c v.2)=c*(v.1+itineraryEnd n v.2)
    rw [ih,mul_add]

open scoped Classical in
theorem hold_ac {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    holdLaw a ≪ holdLaw b := by
  rw [←holdLaw_tilt ha hb]
  exact withDensity_absolutelyContinuous _ _

open scoped Classical in
theorem itinerary_ac (n : ℕ) (a b : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    itineraryHolds n a ≪ itineraryHolds n b := by
  induction n with
  | zero => exact Measure.AbsolutelyContinuous.rfl
  | succ n ih =>
    let _ : IsProbabilityMeasure (itineraryHolds n (a ∘ Fin.succ)) :=
      itineraryHolds_prob n _ (fun j=>ha j.succ)
    let _ : IsProbabilityMeasure (itineraryHolds n (b ∘ Fin.succ)) :=
      itineraryHolds_prob n _ (fun j=>hb j.succ)
    exact (hold_ac (ha 0) (hb 0)).prod (ih _ _ (fun j=>ha j.succ) (fun j=>hb j.succ))

open scoped Classical in
/-- Scale every holding time without changing the past or the residual future ray. -/
def scaleMarked (n : ℕ) (c : ℝ)
    (v : PastRay X × (HoldVector n × PositiveRay X)) : PastRay X × (HoldVector n × PositiveRay X) :=
  (v.1,(itineraryScale n (fun _=>true) c v.2.1,v.2.2))

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem scaleMarked_meas (n : ℕ) (c : ℝ) :
    Measurable (scaleMarked (X:=X) n c) :=
  measurable_id.prodMap ((itineraryScale_measurable n (fun _=>true) c).prodMap measurable_id)

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem markedFiber_scale (a x : X) (S : List X)
    (flow : 0 < C.π a * C.rate a x) (good : positivePlan C x (wordTape S))
    {c : ℝ} (hc : 0 < c) :
    let μ:=markedFiber C P a x S
    let μc:=μ.map (scaleMarked S.length c)
    μc ≪ μ ∧ klDiv μc μ=(S.length:ℝ≥0∞)*ENNReal.ofReal (c-1-Real.log c) := by
  have ax : Active C x := ⟨dest_positive C a x flow,arrival_live C a x flow⟩
  have px := rateWord_pos C x ax S good
  have tar := (positive_plan_factors C x ax (wordTape S) good).2.2
  let A := beforePin C P a
  let R := postPin C P (terminal x (wordTape S))
  let H := itineraryHolds S.length (rateWord C x S)
  let D := itineraryScale S.length (fun _=>true) c
  let Hd := H.map D
  let _ : IsProbabilityMeasure (rawPin C P a) :=
    pin_probability C P law a (pos_of_mul_pos_left flow (C.nonneg _ _))
  let _ : IsProbabilityMeasure (rawPin C P (terminal x (wordTape S))) :=
    pin_probability C P law _ tar.1
  let _ : IsProbabilityMeasure R := by unfold R postPin;infer_instance
  let _ : IsProbabilityMeasure A := by unfold A beforePin;infer_instance
  let _ : IsProbabilityMeasure H := itineraryHolds_prob S.length _ px
  let mD : Measurable D := itineraryScale_measurable S.length _ _
  let _ : IsProbabilityMeasure Hd :=
      (Measure.isProbabilityMeasure_map_iff mD.aemeasurable).mpr inferInstance
  have dmap : (A.prod (H.prod R)).map (scaleMarked S.length c)=A.prod (Hd.prod R) := by
    change (A.prod (H.prod R)).map (Prod.map id (Prod.map D id))=_
    rw [←Measure.map_prod_map _ _ measurable_id (mD.prodMap measurable_id),Measure.map_id,
      ←Measure.map_prod_map _ _ mD measurable_id,Measure.map_id]
  change (A.prod (H.prod R)).map (scaleMarked S.length c) ≪ (A.prod (H.prod R)) ∧
    klDiv ((A.prod (H.prod R)).map (scaleMarked S.length c)) (A.prod (H.prod R))=_
  rw [dmap]
  constructor
  · have AC : Hd ≪ H := by
      unfold Hd H D
      rw [itinerary_map _ _ px _ hc]
      apply itinerary_ac
      · intro i
        exact div_pos (px i) hc
      · exact px
    exact Measure.AbsolutelyContinuous.rfl.prod (AC.prod Measure.AbsolutelyContinuous.rfl)
  · rw [product_kl,product_kl,klDiv_self,klDiv_self,zero_add,add_zero]
    have e := itinerary_kl S.length (rateWord C x S) px (fun _=>true) hc
    rw [e]
    simp [nsmul_eq_mul]

open scoped Classical in
/-- State words satisfying both positive-transition and color-plan requirements from `x`. -/
abbrev GoodWord (d : X → Bool) (x : X) :=
  { S : List X // positivePlan C x (wordTape S) ∧ colorPlan d x (wordTape S) }

open scoped Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem word_same_length_unique (A B : List X) (len : A.length = B.length) (z : PositiveRay X)
    (ha : z ∈ fixedWord A) (hb : z ∈ fixedWord B) : A=B := by
  induction A generalizing B z with
  | nil =>
    have zlen : B.length=0 := len.symm
    exact (List.length_eq_zero_iff.mp zlen).symm
  | cons j A ih =>
    cases B with
    | nil => simp at len
    | cons k B =>
      change ((step z).1∈((univ:Set ℝ)∩Ioi 0) ∧ (step z).2.1∈({j}:Set X) ∧
        (step z).2.2∈fixedWord A) at ha
      change ((step z).1∈((univ:Set ℝ)∩Ioi 0) ∧ (step z).2.1∈({k}:Set X) ∧
        (step z).2.2∈fixedWord B) at hb
      exact congrArg₂ List.cons ((mem_singleton_iff.mp ha.2.1).symm.trans
        (mem_singleton_iff.mp hb.2.1))
        (ih B (by simpa using len) _ ha.2.2 hb.2.2)

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem wordStop_disjoint (d : X → Bool) :
    Pairwise (fun S T : List X => Disjoint (wordStop d S) (wordStop d T)) := by
  intro S T ne
  apply Set.disjoint_left.mpr
  intro z hS hT
  by_cases eq : S.length=T.length
  · exact ne (word_same_length_unique S T eq z hS.1 hT.1)
  · exact Set.disjoint_left.mp (colorStop_disjoint (X:=X) d eq) hS.2 hT.2

open scoped Classical in
/-- Two-sided entrance intensity with the arrival state restored at time zero in the future. -/
def enteredPair (a x : X) : Measure (PastRay X×PositiveRay X) :=
  (twoIntensity C P law a x).map (Prod.map id (extendZero x))

open scoped Classical in
include law in
theorem enteredPair_measmap (a x : X) :
    enteredPair C P law a x univ=ENNReal.ofReal (C.π a*C.rate a x) := by
  rw [enteredPair,Measure.map_apply (measurable_id.prodMap (extendZero_meas x)) MeasurableSet.univ,
    preimage_univ,twoIntensity_mass C P law]

open scoped Classical in
include law in
theorem actual_weight_is_mass (d : X → Bool) (a x : X)
    (flow : 0 < C.π a * C.rate a x) (S : GoodWord C d x) :
    positiveWeight C a x S.val =
      enteredPair C P law a x ((univ : Set (PastRay X)) ×ˢ wordStop d S.val) := by
  let _ : IsProbabilityMeasure (markedFiber C P a x S.val) :=
      markedFiber_prob C P law a x S.val flow S.property.1
  have e := congrArg (fun m : Measure (PastRay X ×
    (HoldVector S.val.length × PositiveRay X))=>m univ)
    (actual_both_flank_stratum C P law d a x S.val flow S.property.1 S.property.2)
  change (((enteredPair C P law a x).restrict (univ ×ˢ wordStop d S.val)).map
    (Prod.map id (holdRead S.val.length))) univ = _ at e
  rw [Measure.map_apply (measurable_id.prodMap (holdRead_meas _)) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_apply,smul_eq_mul,
        measure_univ,mul_one] at e
  exact e.symm

open scoped Classical in
include law in
theorem actual_word_weights_bounded (d : X → Bool) (a x : X) (flow : 0 < C.π a * C.rate a x) :
    (∑' S : GoodWord C d x,positiveWeight C a x S.val) ≤ ENNReal.ofReal (C.π a*C.rate a x) := by
  let T (S : GoodWord C d x) : Set (PastRay X×PositiveRay X) := univ ×ˢ wordStop d S.val
  have mT (S : GoodWord C d x) : MeasurableSet (T S) :=
    MeasurableSet.univ.prod (wordStop_meas d S.val)
  have dis : Pairwise (fun S U=>Disjoint (T S) (T U)) := by
    intro S U ne
    apply Set.disjoint_left.mpr
    intro y hS hU
    exact Set.disjoint_left.mp (wordStop_disjoint d (fun e=>ne (Subtype.ext e))) hS.2 hU.2
  simp_rw [actual_weight_is_mass C P law d a x flow]
  change (∑' S,enteredPair C P law a x (T S))≤_
  rw [←measure_iUnion dis mT,←enteredPair_measmap C P law a x]
  exact measure_mono (subset_univ _)

open scoped Classical in
/-- Track type for one admissible word, including past, intervening holds and remaining future. -/
abbrev MarkedTrack (d : X → Bool) (x : X) (S : GoodWord C d x) :=
  PastRay X × (HoldVector S.val.length × PositiveRay X)

open scoped Classical in
include law in
/-- Disjoint union of the actual marked entrance records over admissible stopping words. -/
def enteredRecord (d : X → Bool) (a x : X) : Measure (Sigma (MarkedTrack C d x)) :=
  Measure.sum (fun S : GoodWord C d x =>
    (((enteredPair C P law a x).restrict (univ ×ˢ wordStop d S.val)).map
      (Prod.map id (holdRead S.val.length))).map (Sigma.mk S))

open scoped Classical in
/-- Scale holding times on each tagged record while preserving its word label. -/
def trackScale (d : X → Bool) (x : X) (c : ℝ) :
    Sigma (MarkedTrack C d x)→Sigma (MarkedTrack C d x) :=
  fun S => ⟨S.1,scaleMarked S.1.val.length c S.2⟩

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem trackScale_meas (d : X → Bool) (x : X) (c : ℝ) :
    Measurable (trackScale C d x c) :=
  sigma_measurable (fun S => (sigma_mk_meas S).comp (scaleMarked_meas S.val.length c))

open scoped Classical in
include law in
/-- Exact countable KL for the genuine tagged stopped entrance record
on one positive edge. The same measured itinerary weights and both
exterior rays are retained under central scaling. -/
theorem actual_tagged_edge_kl (d : X → Bool) (a x : X)
    (flow : 0 < C.π a * C.rate a x) {c : ℝ} (hc : 0 < c) :
    klDiv ((enteredRecord C P law d a x).map (trackScale C d x c))
      (enteredRecord C P law d a x)=∑' S : GoodWord C d x,
        positiveWeight C a x S.val*((S.val.length:ℝ≥0∞)*ENNReal.ofReal (c-1-Real.log c)) := by
  let w (S : GoodWord C d x) := positiveWeight C a x S.val
  let μ (S : GoodWord C d x) : Measure (MarkedTrack C d x S) := markedFiber C P a x S.val
  let μc (S : GoodWord C d x) : Measure (MarkedTrack C d x S) :=
      (μ S).map (scaleMarked S.val.length c)
  let _ (S : GoodWord C d x) : IsProbabilityMeasure (μ S) :=
      markedFiber_prob C P law a x S.val flow S.property.1
  let _ (S : GoodWord C d x) : IsProbabilityMeasure (μc S) :=
    (Measure.isProbabilityMeasure_map_iff
      (scaleMarked_meas S.val.length c).aemeasurable).mpr inferInstance
  have E : enteredRecord C P law d a x=bundle w μ := by
    unfold enteredRecord bundle
    congr 1
    funext S
    have T := actual_both_flank_stratum C P law d a x S.val flow S.property.1 S.property.2
    change (((enteredPair C P law a x).restrict (univ ×ˢ wordStop d S.val)).map
      (Prod.map id (holdRead S.val.length)))=w S • μ S at T
    rw [T,Measure.map_smul _ (sigma_mk_meas S).aemeasurable]
  have M : (bundle w μ).map (trackScale C d x c)=bundle w μc := by
    rw [bundle_map w μ (trackScale_meas C d x c),bundle]
    congr 1
    funext S
    rw [show trackScale C d x c ∘ Sigma.mk S=Sigma.mk S ∘ scaleMarked S.val.length c from rfl,
      ←Measure.map_map (sigma_mk_meas S) (scaleMarked_meas S.val.length c)]
  have total : (∑' S,w S)≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (actual_word_weights_bounded C P law d a x flow)
  have KL (S : GoodWord C d x) := markedFiber_scale C P law a x S.val flow S.property.1 hc
  rw [E,M,same_weight_kl w μc μ total (fun S=>(KL S).1)]
  apply tsum_congr
  intro S
  exact congrArg (fun t=>w S*t) (KL S).2


open scoped Classical in
/-- Read the next `n` state labels from successive jumps of a future ray. -/
def readLabels : ℕ→PositiveRay X→List X
  | 0,_=>[]
  | n+1,z=>(step z).2.1::readLabels n (step z).2.2

open scoped Classical in
theorem readLabels_meas (n : ℕ) : @Measurable _ (List X) _ ⊤ (readLabels n) := by
  let _ : MeasurableSpace (List X) := ⊤
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have m : Measurable (fun p : X×List X=>p.1::p.2) := measurable_of_countable _
    exact m.comp (step_meas.snd.fst.prodMk (ih.comp step_meas.snd.snd))

open scoped Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem readLabels_len (n : ℕ) (z : PositiveRay X) : (readLabels n z).length=n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [readLabels,ih]

open scoped Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem readLabels_fixed (n : ℕ) (z : PositiveRay X) (h : ready n z) :
    z∈fixedWord (readLabels n z) := by
  induction n generalizing z with
  | zero => trivial
  | succ n ih =>
    change 0<(step z).1 ∧ ready n (step z).2.2 at h
    exact ⟨⟨mem_univ _,h.1⟩,mem_singleton _,ih _ h.2⟩

open scoped Classical in
include law in
theorem readLabels_positive_ae (n : ℕ) (x : X) (hx : Active C x) :
    ∀ᵐ z ∂postPin C P x,positivePlan C x (wordTape (readLabels n z)) := by
  induction n generalizing x with
  | zero => exact ae_of_all _ (fun _=>trivial)
  | succ n ih =>
    let _ : MeasurableSpace (List X) := ⊤
    let Q : Set (ℝ×X×PositiveRay X) := {p | 0<C.rate x p.2.1 ∧
      positivePlan C p.2.1 (wordTape (readLabels n p.2.2))}
    have mP : MeasurableSet {q : X×List X | positivePlan C q.1 (wordTape q.2)} :=
      measurableSet_setOfPred.mpr (measurable_of_countable _)
    have mQ : MeasurableSet Q :=
      (measurableSet_lt measurable_const ((measurable_of_countable
        (C.rate x)).comp measurable_snd.fst)).inter
        (mP.preimage (measurable_snd.fst.prodMk ((readLabels_meas n).comp measurable_snd.snd)))
    change ∀ᵐ z ∂postPin C P x,step z∈Q
    rw [←ae_map_iff step_meas.aemeasurable (p:=fun p=>p∈Q) mQ,
      step_measure C P law x hx,firstKernel,ae_finsetSum_measure_iff]
    intro j _
    by_cases live : 0<C.rate x j
    · let _ : IsFiniteMeasure (postPin C P j) := postPin_finite C P law j
      apply (Measure.ae_prod_mem_iff_ae_ae_mem mQ).mpr
      apply Filter.Eventually.of_forall
      intro t
      rw [ae_map_iff measurable_prodMk_left.aemeasurable ((measurable_prodMk_left (x:=t)) mQ)]
      exact (ih j (arrival_active C hx.1 live)).mono (fun z h=>⟨live,h⟩)
    · rw [gap_eq_zero C x j (le_antisymm (not_lt.mp live) (C.nonneg _ _)),Measure.zero_prod]
      simp

open scoped Classical in
include law in
theorem actual_stop_word_exhaustion (d : X → Bool) (a x : X)
    (pre : d a = false) (_dst : d x = true) (flow : 0 < C.π a * C.rate a x) :
    ∀ᵐ z ∂postPin C P x, z∈⋃ S : GoodWord C d x,wordStop d S.val := by
  have ax : Active C x := ⟨dest_positive C a x flow,arrival_live C a x flow⟩
  have posAll : ∀ᵐ z ∂postPin C P x,∀ n,positivePlan C x (wordTape (readLabels n z)) :=
    ae_all_iff.mpr (fun n=>readLabels_positive_ae C P law n x ax)
  have one:=palm_color_stop_total C P law d a x pre flow
  let _ : IsProbabilityMeasure (rawPin C P x) := pin_probability C P law x ax.1
  let _ : IsProbabilityMeasure (postPin C P x) := by unfold postPin;infer_instance
  have stopped : ∀ᵐ z ∂postPin C P x,z∈stoppedUnion d := by
    have e : postPin C P x (stoppedUnion d)=1 := (stoppedUnion_mass _ _).trans one
    exact (mem_ae_iff_prob_eq_one (stoppedUnion_meas d)).mpr e
  filter_upwards [stopped,posAll,all_finite_ready C P law x ax,pin_start_ray C P
    x] with z hz pp rr pin
  obtain ⟨n,hn⟩:=mem_iUnion.mp hz
  let S:=readLabels n z
  have len : S.length=n := readLabels_len n z
  have word : z∈fixedWord S := readLabels_fixed n z (rr n)
  have sc : z∈colorStop d (wordTape S).length := by rwa [wordTape_length,len]
  have shape := (tape_color_stop d x (wordTape S) (B:=univ) word pin).mp sc
  exact mem_iUnion.mpr ⟨⟨S,pp n,shape⟩,word,(len.symm ▸ hn)⟩

open scoped Classical in
include law in
theorem actual_stop_weight_total (d : X → Bool) (a x : X)
    (pre : d a = false) (dst : d x = true) (flow : 0 < C.π a * C.rate a x) :
    (∑' S : GoodWord C d x,positiveWeight C a x S.val)=ENNReal.ofReal (C.π a*C.rate a x) := by
  let T (S : GoodWord C d x) : Set (PastRay X×PositiveRay X) := univ ×ˢ wordStop d S.val
  let G := ⋃ S : GoodWord C d x,wordStop d S.val
  have Tcover : (⋃ S,T S)=univ ×ˢ G := by ext z;simp [T,G,mem_iUnion]
  have mT (S : GoodWord C d x) : MeasurableSet (T S) :=
    MeasurableSet.univ.prod (wordStop_meas d S.val)
  have dis : Pairwise (fun S U=>Disjoint (T S) (T U)) := by
    intro S U ne
    apply Set.disjoint_left.mpr
    intro y hS hU
    exact Set.disjoint_left.mp (wordStop_disjoint d (fun e=>ne (Subtype.ext e))) hS.2 hU.2
  have mG : MeasurableSet G := MeasurableSet.iUnion (fun S=>wordStop_meas d S.val)
  have A := actual_stop_word_exhaustion C P law d a x pre dst flow
  have H := two_sided_readouts C P law a x flow (id : PastRay X→PastRay X)
    (id : PositiveRay X→PositiveRay X) measurable_id measurable_id
  simp only [Function.id_comp,Measure.map_id] at H
  let _ : IsProbabilityMeasure (rawPin C P a) :=
    pin_probability C P law a (pos_of_mul_pos_left flow (C.nonneg _ _))
  let _ : IsProbabilityMeasure (rawPin C P x) :=
    pin_probability C P law x (dest_positive C a x flow)
  let _ : IsProbabilityMeasure (beforePin C P a) := by unfold beforePin;infer_instance
  let _ : IsProbabilityMeasure (postPin C P x) := by unfold postPin;infer_instance
  simp_rw [actual_weight_is_mass C P law d a x flow]
  change (∑' S,enteredPair C P law a x (T S))=_
  rw [←measure_iUnion dis mT,Tcover,enteredPair,H,smul_apply,smul_eq_mul,
    Measure.prod_prod,measure_univ,one_mul,(mem_ae_iff_prob_eq_one mG).mp A,mul_one]

open scoped Classical in
/-- Keep only elapsed itinerary time and the two Boolean flank tests. -/
def keptMark (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool) (n : ℕ)
    (q : PastRay X × (HoldVector n × PositiveRay X)) : ℝ×Bool×Bool :=
  (itineraryEnd n q.2.1,(if q.1∈leftFlank d k u v z L closed then true else false),
    (if q.2.2∈rightFlank d k u v z L closed then true else false))

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
theorem keptMark_meas [Finite X] (d : X → Bool) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (n : ℕ) (hv : 0 ≤ v) (hz : 0 ≤ z) : Measurable (keptMark d k u v z L closed n) := by
  let : Fintype X := Fintype.ofFinite X
  have A : Measurable (fun q : PastRay X×(HoldVector n×PositiveRay X) =>
      (if q.1∈leftFlank d k u v z L closed then true else false)) :=
    Measurable.ite ((leftFlank_meas d k u v z L closed hv hz).preimage
      measurable_fst) measurable_const measurable_const
  have B : Measurable (fun q : PastRay X×(HoldVector n×PositiveRay X) =>
      (if q.2.2∈rightFlank d k u v z L closed then true else false)) :=
    Measurable.ite ((rightFlank_meas d k u v z L closed hv hz).preimage
      measurable_snd.snd) measurable_const measurable_const
  exact ((itineraryEnd_meas n).comp measurable_snd.fst).prodMk (A.prodMk B)

open scoped Classical in
/-- Observed duration-and-flanks triple for a record tagged by its admissible word. -/
def observedRecordMark (d : X → Bool) (x : X) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (q : Sigma (MarkedTrack C d x)) : ℝ×Bool×Bool :=
  keptMark d k u v z L closed q.1.val.length q.2

open scoped Classical in
omit [DecidableEq X] in
theorem observedRecordMark_meas (d : X → Bool) (x : X) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (hv : 0 ≤ v) (hz : 0 ≤ z) : Measurable (observedRecordMark C d x k u v z L closed) :=
  sigma_measurable (fun S=>keptMark_meas d k u v z L closed S.val.length hv hz)

open scoped Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem trackScale_mark_commutes (d : X → Bool) (x : X) (k : ℕ) (u v z L : ℝ) (closed : Bool)
    (c : ℝ) :
    observedRecordMark C d x k u v z L closed ∘ trackScale C d x c =
      Prod.map (c*·) id ∘ observedRecordMark C d x k u v z L closed := by
  funext q
  apply Prod.ext
  · exact itineraryEnd_scale q.1.val.length q.2.2.1 c
  · rfl


open scoped Classical in
/-- Triples with both flank bits true and duration in `(l,r]` strictly below `H`. -/
def visibleBin (H l r : ℝ) : Set (ℝ×Bool×Bool) :=
  (Iio H ∩ Ioc l r) ×ˢ ({true} ×ˢ {true})

open scoped Classical in
theorem visibleBin_meas (H l r : ℝ) : MeasurableSet (visibleBin H l r) :=
  (measurableSet_Iio.inter measurableSet_Ioc).prod ((measurableSet_singleton _).prod
    (measurableSet_singleton _))

open scoped Classical in
include law in
/-- Observed duration-and-flanks measure at the specified entrance edge. -/
def observedIntensity (d : X → Bool) (a x : X) (k : ℕ) (u v z L : ℝ) (closed : Bool) :
    Measure (ℝ×Bool×Bool) :=
  (enteredRecord C P law d a x).map (observedRecordMark C d x k u v z L closed)

open scoped Classical in
include law in
theorem enteredRecord_finite (d : X → Bool) (a x : X) (flow : 0 < C.π a * C.rate a x) :
    IsFiniteMeasure (enteredRecord C P law d a x) := by
  let μ (W : GoodWord C d x) : Measure (MarkedTrack C d x W) := markedFiber C P a x W.val
  let _ (W : GoodWord C d x) : IsProbabilityMeasure (μ W) :=
      markedFiber_prob C P law a x W.val flow W.property.1
  have E : enteredRecord C P law d a x=bundle (fun W :
    GoodWord C d x=>positiveWeight C a x W.val) μ := by
    unfold enteredRecord bundle
    congr 1
    funext W
    have T := actual_both_flank_stratum C P law d a x W.val flow W.property.1 W.property.2
    change (((enteredPair C P law a x).restrict (univ ×ˢ wordStop d W.val)).map
      (Prod.map id (holdRead W.val.length)))=positiveWeight C a x W.val • μ W at T
    rw [T,Measure.map_smul _ (sigma_mk_meas W).aemeasurable]
  rw [E]
  exact bundle_finite _ μ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (actual_word_weights_bounded C P law d a x flow))

open scoped Classical in
include law in
/-- Compression to the central duration and two physical flank bits
with the exact cost of the unreduced tagged record on the right. -/
theorem observed_edge_kl (d : X → Bool) (a x : X) (k : ℕ)
    (u v z L : ℝ) (closed : Bool) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (flow : 0 < C.π a * C.rate a x) {c : ℝ} (hc : 0 < c) :
    let M:=observedIntensity C P law d a x k u v z L closed
    klDiv (M.map (Prod.map (c*·) id)) M ≤
      ∑' S : GoodWord C d x,positiveWeight C a x S.val*
        ((S.val.length:ℝ≥0∞)*ENNReal.ofReal (c-1-Real.log c)) := by
  let μ:=enteredRecord C P law d a x
  let Read:=observedRecordMark C d x k u v z L closed
  let Scale:=trackScale C d x c
  let Dilate:=Prod.map (c*·) (id : Bool×Bool→Bool×Bool)
  let _ : IsFiniteMeasure μ := enteredRecord_finite C P law d a x flow
  have mr : Measurable Read := observedRecordMark_meas C d x k u v z L closed hv hz
  have ms : Measurable Scale := trackScale_meas C d x c
  have md : Measurable Dilate := (measurable_const_mul _).prodMap measurable_id
  have joined : (μ.map Read).map Dilate=(μ.map Scale).map Read := by
    rw [Measure.map_map md mr,Measure.map_map mr ms,trackScale_mark_commutes C d x k u v z L closed
      c]
  change klDiv ((μ.map Read).map Dilate) (μ.map Read)≤_
  rw [joined,←actual_tagged_edge_kl C P law d a x flow hc]
  exact klDiv_map_le (μ.map Scale) μ mr


open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem mark_on_word_is_bin (d : X → Bool) (S : List X) (k : ℕ)
    (u v z L H l r : ℝ) (closed : Bool) (p : PastRay X × PositiveRay X)
    (hp : p.2 ∈ wordStop d S) :
    keptMark d k u v z L closed S.length (p.1,holdRead S.length p.2)∈visibleBin H l r ↔
      p∈leftFlank d k u v z L closed ×ˢ centerPostBin d k u v z L H l r closed := by
  have durations := holdRead_sum S.length p.2
  change (((itineraryEnd S.length (holdRead S.length p.2).1)∈Iio H∩Ioc l r) ∧
    (if p.1∈leftFlank d k u v z L closed then true else false)∈({true}:Set Bool) ∧
    (if (holdRead S.length p.2).2∈rightFlank d k u v z L closed then true else false)∈({true}:Set
      Bool)) ↔ _
  simp only [durations.1,durations.2,mem_prod,mem_singleton_iff,ite_eq_left_iff,Bool.false_eq_true,
    imp_false,not_not]
  constructor
  · rintro ⟨s,a,b⟩
    exact ⟨a,mem_iUnion.mpr ⟨S.length,hp.2,s,b⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨n,stop,pass⟩:=mem_iUnion.mp b
    have same : n=S.length := by
      by_contra ne
      exact Set.disjoint_left.mp (colorStop_disjoint (X:=X) d ne) stop hp.2
    subst n
    exact ⟨pass.1,a,pass.2⟩

open scoped Classical in
include law in
/-- The exact compressed countable marked law agrees with the raw
physical bin intensity used by the ordinary movie Eq. (13). -/
theorem observed_intensity_is_palm_bin (d : X → Bool) (a x : X) (k : ℕ)
    (u v z L H l r : ℝ) (closed : Bool) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (pre : d a = false) (dst : d x = true) (flow : 0 < C.π a * C.rate a x) :
    observedIntensity C P law d a x k u v z L closed (visibleBin H l r)=
      twoIntensity C P law a x (palmBin d x k u v z L H l r closed) := by
  let A := leftFlank d k u v z L closed
  let D := A ×ˢ centerPostBin d k u v z L H l r closed
  let T (S : GoodWord C d x) : Set (PastRay X×PositiveRay X) := univ ×ˢ wordStop d S.val
  let U := ⋃ S : GoodWord C d x,T S
  let μ:=enteredPair C P law a x
  let O:=observedRecordMark C d x k u v z L closed
  let BV:=visibleBin H l r
  have mD : MeasurableSet D :=
    (leftFlank_meas d k u v z L closed hv hz).prod (centerPostBin_meas d k u v z L H l r closed hv
      hz)
  have mT (S : GoodWord C d x) : MeasurableSet (T S) := MeasurableSet.univ.prod (wordStop_meas d
    S.val)
  have mU : MeasurableSet U := MeasurableSet.iUnion mT
  have mO : Measurable O := observedRecordMark_meas C d x k u v z L closed hv hz
  have mBV : MeasurableSet BV := visibleBin_meas H l r
  have g := two_sided_readouts C P law a x flow (id : PastRay X→PastRay X)
    (id : PositiveRay X→PositiveRay X) measurable_id measurable_id
  simp only [Function.id_comp,Measure.map_id] at g
  have muForm : μ=ENNReal.ofReal (C.π a*C.rate a x) • (beforePin C P a).prod (postPin C P x) := g
  let _ : IsProbabilityMeasure (rawPin C P a) :=
    pin_probability C P law a (pos_of_mul_pos_left flow (C.nonneg _ _))
  let _ : IsProbabilityMeasure (rawPin C P x) :=
    pin_probability C P law x (dest_positive C a x flow)
  let _ : IsProbabilityMeasure (beforePin C P a) := by unfold beforePin;infer_instance
  let _ : IsProbabilityMeasure (postPin C P x) := by unfold postPin;infer_instance
  have hit : ∀ᵐ p ∂μ,p∈U := by
    rw [muForm]
    apply Measure.ae_smul_measure
    apply (Measure.ae_prod_mem_iff_ae_ae_mem mU).mpr
    apply Filter.Eventually.of_forall
    intro a'
    exact (actual_stop_word_exhaustion C P law d a x pre dst flow).mono
      (fun z h=>by obtain ⟨S,hS⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨S,mem_univ _,hS⟩)
  have dis : Pairwise (fun S J=>Disjoint (D∩T S) (D∩T J)) := by
    intro S J ne
    apply Set.disjoint_left.mpr
    intro p ps pj
    exact Set.disjoint_left.mp (wordStop_disjoint d (fun e=>ne (Subtype.ext e))) ps.2.2 pj.2.2
  have eq : (⋃ S,D∩T S)=D∩U := by ext p;simp only [mem_iUnion,mem_inter_iff,U];aesop
  have norm : (∑' S,μ (D∩T S))=μ D := by
    rw [←measure_iUnion dis (fun S=>mD.inter (mT S)),eq]
    exact measure_congr (hit.mono fun p hp=>⟨And.left,fun hd=>⟨hd,hp⟩⟩)
  have slice (S : GoodWord C d x) :
      ((((μ.restrict (T S)).map (Prod.map id (holdRead S.val.length))).map (Sigma.mk S))
        (O ⁻¹' BV)) = μ (D∩T S) := by
    have mh : Measurable (Prod.map (id : PastRay X→PastRay X) (holdRead (X:=X) S.val.length)) :=
      measurable_id.prodMap (holdRead_meas (X:=X) _)
    rw [Measure.map_apply (sigma_mk_meas S) (mO mBV),
      Measure.map_apply mh ((sigma_mk_meas S) (mO mBV)),
      Measure.restrict_apply (mh ((sigma_mk_meas S) (mO mBV)))]
    congr 1
    ext p
    constructor
    · rintro ⟨c,e⟩
      exact ⟨(mark_on_word_is_bin d S.val k u v z L H l r closed p e.2).mp c,e⟩
    · rintro ⟨c,e⟩
      exact ⟨(mark_on_word_is_bin d S.val k u v z L H l r closed p e.2).mpr c,e⟩
  change ((enteredRecord C P law d a x).map O) BV=_
  rw [Measure.map_apply mO mBV,enteredRecord,Measure.sum_apply _ (mO mBV)]
  have fold : (∑' S : GoodWord C d x,((((μ.restrict (T S)).map (Prod.map id
    (holdRead S.val.length))).map
      (Sigma.mk S)) (O ⁻¹' BV)))=∑' S,μ (D∩T S) := tsum_congr slice
  change (∑' S : GoodWord C d x,((((μ.restrict (T S)).map (Prod.map id (holdRead S.val.length))).map
      (Sigma.mk S)) (O ⁻¹' BV)))=_
  rw [fold,norm]
  change ((twoIntensity C P law a x).map (Prod.map id (extendZero x))) D=_
  rw [Measure.map_apply (measurable_id.prodMap (extendZero_meas x)) mD]
  rfl


omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
open scoped Classical in
/-- Every slot in a finite central stopped clock corresponds to a
distinct true microscopic state change. All sources have central color;
the bound on their times includes the genuine terminal crossing. -/
theorem actual_end_sites (d : X → Bool) (n : ℕ) (f : RegularPath X)
    (h : wholeMovie f ∈ colorStop d n) :
    ∃ τ : Fin n→ℝ,Function.Injective τ ∧
      ∀ i,0<τ i ∧ τ i≤(blockClock n (wholeMovie f)).1 ∧
        ∃ x e,d x=true ∧ Jump f x e (τ i) := by
  induction n generalizing f with
  | zero => exact ⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
  | succ n ih =>
    change d (f.val 0)=true ∧ 0<(step (wholeMovie f)).1 ∧
      (step (wholeMovie f)).2.2∈colorStop d n at h
    obtain ⟨t,e,first,read⟩:=step_native_of_pos f h.2.1
    have nxt := h.2.2
    rw [read] at nxt
    let F:=timeShift t f
    obtain ⟨τ,inj,parts⟩:=ih F nxt
    have τ0 (i : Fin n) : 0<τ i := (parts i).1
    let s:=(blockClock n (wholeMovie F)).1
    have s0 : 0≤s := (literal_blockClock n d F nxt).1
    have all : (blockClock (n+1) (wholeMovie f)).1=t+s := by rw [blockClock,read];rfl
    refine ⟨Fin.cons t (fun i=>t+τ i),?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · simp
      · simp only [Fin.cons_zero,Fin.cons_succ]
        intro eq
        linarith [τ0 j]
      · simp only [Fin.cons_zero,Fin.cons_succ]
        intro eq
        linarith [τ0 i]
      · simp only [Fin.cons_succ]
        intro eq
        exact congrArg Fin.succ (inj (add_left_cancel eq))
    · intro i
      refine Fin.cases ?_ (fun i=>?_) i
      · simp only [Fin.cons_zero,all]
        exact ⟨first.1.1,by linarith,f.val 0,e,h.1,first_is_jump first⟩
      · simp only [Fin.cons_succ,all]
        obtain ⟨lo,hi,x,z,dx,j⟩:=parts i
        exact ⟨add_pos first.1.1 lo,by change τ i≤s at hi;linarith,x,z,dx,U12B182.jump_shift.mp j⟩

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
open scoped Classical in
/-- The actual complete central visit fits the exact allocation class
used for the stationary hold charge. -/
theorem anchored_visit (d : X → Bool) (n : ℕ) (f : RegularPath X)
    (a H : ℝ) (x e : X) (dx : d x = false) (de : d e = true) (in' : Jump f x e a)
    (stop : wholeMovie (timeShift a f) ∈ colorStop d n)
    (room : (blockClock n (wholeMovie (timeShift a f))).1 ≤ H) :
    Visit d f H a (a+(blockClock n (wholeMovie (timeShift a f))).1) := by
  let s:=(blockClock n (wholeMovie (timeShift a f))).1
  obtain ⟨_,sp,ex,stay,_⟩:=literal_blockClock n d (timeShift a f) stop
  have npos : 0<n := by
    by_contra! h
    have n0 : n=0 := by omega
    subst n
    change d (f.val (0+a))=false at stop
    rw [zero_add,in'.2.1,de] at stop
    exact Bool.noConfusion stop
  have sa : a<a+s := by linarith [sp.mpr npos]
  change d (f.val (s+a))=false at ex
  have exB : d (f.val (a+s))=false := by rwa [add_comm]
  have stay' : Stays d f a (a+s) := by
    intro t ht
    have h := stay (t-a) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
    change d (f.val (t-a+a))=true at h
    rwa [sub_add_cancel] at h
  obtain ⟨l,ls,x',g⟩ := (f.property (a+s)).2
  have xB : d x'=true := by
    let t:=(max a l+(a+s))/2
    have less : max a l<a+s := max_lt sa ls
    have lt : max a l<t := by dsimp [t];linarith
    have rt : t<a+s := by dsimp [t];linarith
    rw [←g t ((le_max_right _ _).trans_lt lt) rt]
    exact stay' t ⟨(le_max_left _ _).trans lt.le,rt⟩
  have ne : x'≠f.val (a+s) := by
    intro eq
    rw [eq,exB] at xB
    exact Bool.noConfusion xB
  exact ⟨⟨x,e,dx,de,in'⟩,⟨x',f.val (a+s),xB,exB,ne,rfl,l,ls,g⟩,sa,
    by linarith,stay'⟩

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem stopped_budget_injection (d : X → Bool) (n : ℕ) (f : RegularPath X)
    (a H : ℝ) (x e : X) (inCell : a ∈ Ico (0 : ℝ) 1)
    (dx : d x = false) (de : d e = true) (in' : Jump f x e a)
    (stop : wholeMovie (timeShift a f) ∈ colorStop d n)
    (room : (blockClock n (wholeMovie (timeShift a f))).1 ≤ H) :
    ∃ F : Fin n→ℝ×ℝ,Function.Injective F ∧
      (∀ i,(F i).1=a) ∧
      (∀ i,∃ x' e',(F i)∈Allocated d univ H 0 1 x' e' f) := by
  obtain ⟨τ,inj,hn⟩:=actual_end_sites d n (timeShift a f) stop
  have V := anchored_visit d n f a H x e dx de in' stop room
  refine ⟨fun i=>(a,a+τ i),fun i j eq=>inj (add_left_cancel (congrArg Prod.snd eq)),fun _=>rfl,?_⟩
  intro i
  obtain ⟨c0,sup,x',e',b,j⟩:=hn i
  exact ⟨x',e',by simpa using inCell,mem_univ _,⟨_,V,by linarith,by dsimp;linarith⟩,b,
    U12B182.jump_shift.mp j⟩

end Actual

end C195.MarkedKL
