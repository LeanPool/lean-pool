/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B303.Clock

/-! Exact Campbell inversion on the literal ideal S2 suspension.
The marked root law and its physical rate come from tiling by the
true holding intervals, not from an assumed renewal law. -/

@[expose] public section
namespace U12B303
open Set Filter Finset MeasureTheory A62U12.Ideal A62U12.Path U12B206 U12B176
noncomputable section



open scoped Classical ENNReal NNReal in
/-- Pay at the selected true-entry edge when its origin-shifted time lies in the unit window,
rerooting the durations there. -/
def nativePay (F : ℝ × Lengths → ℝ≥0∞) (b : Bool) (n : ℤ) (p : OriginSpace) : ℝ≥0∞ :=
  if on b n=true ∧ edge p.1 n-p.2∈Ioc (0:ℝ) 1 then F (edge p.1 n-p.2,reroot n p.1) else 0

open scoped Classical ENNReal NNReal in
/-- Pay at the distinguished edge when the negative origin offset lies in the unit window. -/
def rootPay (F : ℝ × Lengths → ℝ≥0∞) (p : OriginSpace) : ℝ≥0∞ :=
  if -p.2∈Ioc (0:ℝ) 1 then F (-p.2,p.1) else 0

open scoped Classical ENNReal NNReal in
/-- Restrict the distinguished-edge payoff to the strip between the two indicated duration
boundaries. -/
def rootStrip (F : ℝ × Lengths → ℝ≥0∞) (n : ℤ) (p : OriginSpace) : ℝ≥0∞ :=
  if p.2∈Ico (edge p.1 (-n)) (edge p.1 (-n+1)) then rootPay F p else 0

open scoped Classical ENNReal NNReal in
private theorem native_pay_meas {F : ℝ × Lengths → ℝ≥0∞} (mF : Measurable F) (b : Bool) (n : ℤ) :
    Measurable (nativePay F b n) := by
  have mt := ((edge_meas n).comp measurable_fst).sub (measurable_snd (α:=Lengths))
  unfold nativePay
  exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_Ioc.preimage mt))
    (mF.comp (mt.prodMk ((reroot_meas n).comp measurable_fst))) measurable_const

open scoped Classical ENNReal NNReal in
private theorem root_pay_meas {F : ℝ × Lengths → ℝ≥0∞} (mF : Measurable F) :
    Measurable (rootPay F) := by
  unfold rootPay
  exact Measurable.ite (measurableSet_Ioc.preimage (measurable_snd.neg))
    (mF.comp (measurable_snd.neg.prodMk measurable_fst)) measurable_const

open scoped Classical ENNReal NNReal in
private theorem root_strip_meas {F : ℝ × Lengths → ℝ≥0∞} (mF : Measurable F) (n : ℤ) :
    Measurable (rootStrip F n) := by
  unfold rootStrip
  exact Measurable.ite ((measurableSet_le ((edge_meas
    (-n)).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((edge_meas (-n+1)).comp measurable_fst)))
    (root_pay_meas mF) measurable_const

open scoped Classical ENNReal NNReal in
private theorem shifted_strip {F : ℝ × Lengths → ℝ≥0∞} (mF : Measurable F) (b : Bool) (n : ℤ)
    (color : on b n = true) (v : Lengths) :
    (∫⁻ a in Ioo 0 (v 0:ℝ),nativePay F b n (v,a) ∂volume)=
      ∫⁻ a,rootStrip F n (reroot n v,a) ∂volume := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ:=(volume : Measure ℝ))),
    ←lintegral_indicator measurableSet_Ico]
  let G : ℝ→ℝ≥0∞ := (Ico 0 (v 0:ℝ)).indicator (fun a=>nativePay F b n (v,a))
  have gm : Measurable G := ((native_pay_meas mF b n).comp
    measurable_prodMk_left).indicator measurableSet_Ico
  have eq := (measurePreserving_add_right (volume : Measure ℝ) (edge v n)).lintegral_comp gm
  change (∫⁻ a,G a ∂volume)=_
  rw [←eq]
  apply lintegral_congr
  intro a
  have geom : a+edge v n∈Ico 0 (v 0:ℝ) ↔
      a∈Ico (edge (reroot n v) (-n)) (edge (reroot n v) (-n+1)) := by
    rw [edge_reroot,edge_reroot,neg_add_cancel,show -n+1+n=1 by omega,edge_zero,
      show edge v 1=(v 0:ℝ) by rw [show (1:ℤ)=0+1 by norm_num,edge_next,edge_zero,zero_add]]
    constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  simp only [G,indicator_apply,geom,rootStrip]
  split
  · unfold nativePay rootPay
    have tm : edge v n-(a+edge v n)= -a := by ring
    simp [tm,color]
  · rfl

open scoped Classical ENNReal NNReal in
private theorem one_root_term (k c hc) {F : ℝ × Lengths → ℝ≥0∞} (mF : Measurable F) (b : Bool) (n :
    ℤ) :
    (∫⁻ p,nativePay F b n p ∂ordinary k c hc b)=
      if on b n=true then (∫⁻ p,rootStrip F n p ∂(atCross k c hc true).prod volume) else 0 := by
  by_cases color : on b n=true
  · rw [show (if on b n=true then (∫⁻ p,rootStrip F n p ∂(atCross k c hc true).prod volume) else
    0)=_
        from ite_eq_left color]
    unfold ordinary
    rw [←lintegral_indicator inside_meas,lintegral_prod _
      ((native_pay_meas mF b n).indicator inside_meas).aemeasurable]
    have sec (v : Lengths) : (∫⁻ a,inside.indicator (fun p=>nativePay F b n p) (v,a) ∂volume)=
        ∫⁻ a in Ioo 0 (v 0:ℝ),nativePay F b n (v,a) ∂volume := by
      rw [←lintegral_indicator measurableSet_Ioo]
      rfl
    simp_rw [sec,shifted_strip mF b n color]
    rw [lintegral_prod _ (root_strip_meas mF n).aemeasurable]
    have mp : MeasurePreserving (reroot n) (atCross k c hc b) (atCross k c hc true) := by
      rw [←color]
      exact reroot_measured k c hc b n
    exact mp.lintegral_comp (root_strip_meas mF n).lintegral_prod_right'
  · simp [nativePay,color]

open scoped Classical ENNReal NNReal in
private theorem phase_switch (n : ℤ) : on true n= !(on false n) := by
  have color : on false 1=true := by decide
  rw [←color,phase_comp,phase_succ]

open scoped Classical ENNReal NNReal in
/-- The nonnegative marked unit-window sum over the literal upward
edges, with each term carrying its actual re-rooted holding array.
The expected law is precisely half the product of unit Lebesgue time
and the original positive oriented rooted array. -/
theorem ideal_marked_campbell (k c hc) {F : ℝ × Lengths → ℝ≥0∞} (mF : Measurable F) :
    (2:ℝ≥0∞)⁻¹ * ((∫⁻ p,∑' n : ℤ,nativePay F false n p ∂ordinary k c hc false)+
      (∫⁻ p,∑' n : ℤ,nativePay F true n p ∂ordinary k c hc true)) =
    (2:ℝ≥0∞)⁻¹ * ∫⁻ v,∫⁻ t in Ioc (0:ℝ) 1,F (t,v) ∂volume ∂atCross k c hc true := by
  rw [lintegral_tsum (fun n=>(native_pay_meas mF false n).aemeasurable),
    lintegral_tsum (fun n=>(native_pay_meas mF true n).aemeasurable)]
  simp_rw [one_root_term k c hc mF]
  rw [←tsum_add]
  have fold (n : ℤ) :
      ((if on false n=true then (∫⁻ p,rootStrip F n p ∂(atCross k c hc true).prod volume) else 0)+
       (if on true n=true then (∫⁻ p,rootStrip F n p ∂(atCross k c hc true).prod volume) else 0)) =
       ∫⁻ p,rootStrip F n p ∂(atCross k c hc true).prod volume := by
    rw [phase_switch]
    cases h : on false n <;> simp
  simp_rw [fold]
  rw [←lintegral_tsum (fun n=>(root_strip_meas mF n).aemeasurable)]
  congr 1
  have tile (v : Lengths) (goodV : good v) (a : ℝ) :
      (∑' n : ℤ,rootStrip F n (v,a))=rootPay F (v,a) := by
    obtain ⟨i,hi,uniq⟩:=owning_visit goodV a
    rw [tsum_eq_single (-i)]
    · simp [rootStrip,neg_neg,Set.mem_Ico,hi.1,hi.2]
    · intro n ne
      have E : a∉Ico (edge v (-n)) (edge v (-n+1)) := fun h=>ne (by
        have q : -n=i := uniq (-n) h
        omega)
      simp [rootStrip,E]
  have mp : QuasiMeasurePreserving (Prod.fst : OriginSpace→Lengths)
      ((atCross k c hc true).prod (volume : Measure ℝ)) (atCross k c hc true) :=
    Measure.quasiMeasurePreserving_fst
  have ax : ∀ᵐ p : OriginSpace ∂(atCross k c hc true).prod (volume : Measure ℝ),good p.1 :=
    mp.ae (crossing_good k c hc true)
  rw [lintegral_congr_ae (ax.mono fun p hp=>tile _ hp _),
    lintegral_prod _ (root_pay_meas mF).aemeasurable]
  apply lintegral_congr
  intro v
  let H (t : ℝ) := (Ioc (0:ℝ) 1).indicator (fun t=>F (t,v)) t
  have hm : Measurable H := (mF.comp measurable_prodMk_right).indicator measurableSet_Ioc
  have neg : MeasurePreserving (fun a : ℝ=> -a) volume volume := by
    simpa only [zero_sub] using (Measure.measurePreserving_sub_left (volume : Measure ℝ) (0:ℝ))
  rw [←lintegral_indicator measurableSet_Ioc]
  have eq (a : ℝ) : rootPay F (v,a)=H (-a) := by simp [rootPay,H,Set.indicator]
  simp_rw [eq]
  exact neg.lintegral_comp hm

open scoped Classical ENNReal NNReal in
/-- Physically translated movie as a mark, taken at each actual upward
jump and at its true clock time.  No observation of the latent words. -/
def observedPay (G : ℝ × U12B206.Film → ℝ≥0∞) (b : Bool) (n : ℤ) (p : OriginSpace) : ℝ≥0∞ :=
  let t := edge p.1 n-p.2
  if t∈Ioc (0:ℝ) 1 ∧ Jump (filmOf b p) false true t then
    G (t,timeShift t (filmOf b p)) else 0

open scoped Classical ENNReal NNReal in
theorem observed_pay_eq {G : ℝ × U12B206.Film → ℝ≥0∞} (b : Bool) (n : ℤ)
    {p : OriginSpace} (h : good p.1) :
    observedPay G b n p=nativePay (fun x=>G (x.1,filmOf true (x.2,0))) b n p := by
  rcases p with ⟨v,a⟩
  unfold observedPay nativePay
  dsimp only
  have q : Jump (filmOf b (v,a)) false true (edge v n-a) ↔ on b n=true := by
    rw [actual_up_jump h b a]
    constructor
    · rintro ⟨m,hm,e⟩
      have z : n=m := (edge_strict h).injective (by linarith)
      exact z ▸ hm
    · intro hn
      exact ⟨n,hn,rfl⟩
  by_cases z : on b n=true <;> simp [q,z,film_at_crossing h b n a]

open scoped Classical ENNReal NNReal in
/-- Exact Campbell law also for arbitrary nonnegative measurable marks
of the physically observed, translated movie. -/
theorem ideal_observed_campbell (k c hc) {G : ℝ × U12B206.Film → ℝ≥0∞} (mG : Measurable G) :
    (2:ℝ≥0∞)⁻¹ * ((∫⁻ p,∑' n : ℤ,observedPay G false n p ∂ordinary k c hc false)+
      (∫⁻ p,∑' n : ℤ,observedPay G true n p ∂ordinary k c hc true)) =
    (2:ℝ≥0∞)⁻¹ * ∫⁻ v,∫⁻ t in Ioc (0:ℝ) 1,G (t,filmOf true (v,0)) ∂volume ∂atCross k c hc true := by
  let F : ℝ×Lengths→ℝ≥0∞ := fun p=>G (p.1,filmOf true (p.2,0))
  have mF : Measurable F := mG.comp (measurable_fst.prodMk
    ((filmOf_meas true).comp (measurable_snd.prodMk measurable_const)))
  have eq (b : Bool) : (∫⁻ p,∑' n : ℤ,observedPay G b n p ∂ordinary k c hc b)=
      ∫⁻ p,∑' n : ℤ,nativePay F b n p ∂ordinary k c hc b := by
    apply lintegral_congr_ae
    filter_upwards [physical_good k c hc b] with p hp
    exact tsum_congr fun n=>observed_pay_eq b n hp
  rw [eq false,eq true,ideal_marked_campbell k c hc mF]

open scoped Classical ENNReal NNReal in
/-- Indices of actual false-to-true jumps in the unit window, without flanking-run requirements. -/
def upOrdinal (f : U12B206.Film) := U12B209.physicalCenters 0 1 0 0 f

open scoped Classical ENNReal NNReal in
/-- Observable finite sum over the true positive-oriented clock inside
(0,1], whose mark is the observed movie shifted to that crossing. -/
def movieSum (G : ℝ × U12B206.Film → ℝ≥0∞) (f : U12B206.Film) : ℝ≥0∞ :=
  ∑ i ∈ upOrdinal f, G (U12B209.physicalAt 0 1 i f,timeShift (U12B209.physicalAt 0 1 i f) f)

open scoped Classical ENNReal NNReal in
private theorem movie_sum_meas {G : ℝ × U12B206.Film → ℝ≥0∞} (mG : Measurable G) :
    Measurable (movieSum G) := by
  let take (i : ℕ) : Set U12B206.Film :=
      {f | i<U12B209.physicalN 0 1 f ∧ U12B209.physicalAt 0 1 i f∈Ioc (0:ℝ) 1 ∧
    U12B209.physicalAfter 0 1 i f=true}
  have m (i : ℕ) : MeasurableSet (take i) :=
    (measurableSet_lt measurable_const (U12B209.physicalN_measurable 0 1)).inter
      ((measurableSet_Ioc.preimage (U12B209.physicalAt_measurable 0 1 i)).inter
        (measurableSet_eq_fun (U12B209.physicalAfter_measurable 0 1 i) measurable_const))
  unfold movieSum upOrdinal U12B209.physicalCenters
  simp only [zero_le,add_zero,true_and,Finset.sum_filter]
  apply index_meas (g:=fun n f=>∑ i∈Finset.range n,
    if f∈take i then G (U12B209.physicalAt 0 1 i f,timeShift (U12B209.physicalAt 0 1 i f) f) else 0)
    (U12B209.physicalN_measurable 0 1)
  intro n
  exact Finset.measurable_fun_sum _ fun i _=>Measurable.ite (m i)
    (mG.comp ((U12B209.physicalAt_measurable 0 1 i).prodMk
      (A62U12.Path.shift_flow_meas.comp
        ((U12B209.physicalAt_measurable 0 1 i).prodMk measurable_id))))
    measurable_const

open scoped Classical ENNReal NNReal in
private theorem ordinal_image (f : U12B206.Film) :
    (upOrdinal f).image (fun i=>U12B209.physicalAt 0 1 i f)=(upJumps_finite f 0 1).toFinset := by
  classical
  let h := upJumps_finite f 0 1
  ext t
  rw [Finset.mem_image,h.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact U12B209.physical_center_up f 0 1 0 0 hi
  · intro ht
    have it : t∈U12B209.trueTicks f 0 1 := (U12B209.true_ticks_mem ..).mpr
      ⟨by simpa using ht.1,false,true,ht.2⟩
    have vv : t∈U12B209.physicalSort f 0 1 := (Finset.mem_sort _).mpr it
    obtain ⟨i,hi,ei⟩:=(List.exists_mem_iff_getElem (p:=fun x=>x=t)).mp ⟨t,vv,rfl⟩
    have H : U12B209.physicalAt 0 1 i f=t := (List.getD_eq_getElem _ _ hi).trans ei
    have hi' : i<U12B209.physicalN 0 1 f := hi
    refine ⟨i,?_,H⟩
    simp only [upOrdinal,U12B209.physicalCenters,Finset.mem_filter,Finset.mem_range,
        zero_le,add_zero,hi',
          true_and,U12B209.physicalAfter,ite_true,H]
    exact ⟨ht.1,ht.2.2.1⟩

open scoped Classical ENNReal NNReal in
private theorem movie_sum_exact (G : ℝ × U12B206.Film → ℝ≥0∞) (b : Bool)
    {p : OriginSpace} (hp : good p.1) :
    movieSum G (filmOf b p)=∑' n : ℤ,observedPay G b n p := by
  classical
  let f := filmOf b p
  let g (n : ℤ) := edge p.1 n-p.2
  let S : Set ℤ := {n | g n∈Ioc (0:ℝ) 1 ∧ Jump f false true (g n)}
  have inj : Function.Injective g := (show StrictMono g from fun _ _ e=>sub_lt_sub_right
    (edge_strict hp e) _).injective
  have V : g '' S=upJumps f 0 1 := by
    ext t
    constructor
    · rintro ⟨n,h,rfl⟩
      exact h
    · intro ht
      rcases p with ⟨v,a⟩
      obtain ⟨n,_,e⟩:=(actual_up_jump hp b a t).mp ht.2
      have en : g n=t := e.symm
      refine ⟨n,?_,en⟩
      change g n∈Ioc (0:ℝ) 1 ∧ Jump f false true (g n)
      rwa [en]
  have sf : S.Finite := (V ▸ upJumps_finite f 0 1).of_finite_image inj.injOn
  have E : sf.toFinset.image g=(upJumps_finite f 0 1).toFinset := by
    ext t
    rw [(upJumps_finite f 0 1).mem_toFinset,←V,Finset.mem_image]
    simp_rw [sf.mem_toFinset]
    rfl
  let mark (t : ℝ) := G (t,timeShift t f)
  have H : ∀ n∈sf.toFinset,observedPay G b n p=mark (g n) := fun n hn=>
    ite_eq_left (sf.mem_toFinset.mp hn)
  rw [tsum_eq_sum (s:=sf.toFinset)]
  · rw [Finset.sum_congr rfl H,←Finset.sum_image (f:=mark) (fun _ _ _ _ e=>inj e),E]
    change (∑ i∈upOrdinal f,mark (U12B209.physicalAt 0 1 i f))=_
    rw [←Finset.sum_image (f:=mark) (fun i hi j hj e=>?_ ),ordinal_image]
    have hi' : i<(U12B209.physicalSort f 0 1).length := Finset.mem_range.mp (Finset.mem_filter.mp
      hi).1
    have hj' : j<(U12B209.physicalSort f 0 1).length := Finset.mem_range.mp (Finset.mem_filter.mp
      hj).1
    have nodup : (U12B209.physicalSort f 0 1).Nodup :=
      (U12B209.physicalSort_strict f 0 1).imp (fun h=>h.ne)
    unfold U12B209.physicalAt at e
    rw [List.getD_eq_getElem _ _ hi',List.getD_eq_getElem _ _ hj'] at e
    exact (List.Nodup.getElem_inj_iff nodup).mp e
  · intro n hn
    exact ite_eq_right (fun q=>hn (sf.mem_toFinset.mpr q))

open scoped Classical ENNReal NNReal in
/-- Campbell inversion directly on the measured regular movie: the
positive-oriented Palm law is the genuine crossing-rooted movie law. -/
theorem ideal_movie_palm (k c hc) {G : ℝ × U12B206.Film → ℝ≥0∞} (mG : Measurable G) :
    (∫⁻ f,movieSum G f ∂idealPath k c hc)=
    (2:ℝ≥0∞)⁻¹ * ∫⁻ v,∫⁻ t in Ioc (0:ℝ) 1,G (t,filmOf true (v,0)) ∂volume ∂atCross k c hc true := by
  unfold idealPath
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_map (movie_sum_meas mG) (filmOf_meas false),lintegral_map (movie_sum_meas
      mG) (filmOf_meas true)]
  simp only [smul_eq_mul,←mul_add]
  have E (b : Bool) : (∫⁻ p,movieSum G (filmOf b p) ∂ordinary k c hc b)=
     ∫⁻ p,∑' n : ℤ,observedPay G b n p ∂ordinary k c hc b :=
    lintegral_congr_ae ((physical_good k c hc b).mono fun p hp=>movie_sum_exact G b hp)
  rw [E false,E true,ideal_observed_campbell k c hc mG]

open scoped Classical ENNReal NNReal in
/-- Agreement with the inherited true native count at every good
ordinary origin, including its exact (0,1] endpoint convention. -/
theorem native_count_as_edge_sum (b : Bool) {p : OriginSpace} (h : good p.1) :
    ENNReal.ofReal (trueCount (filmOf b p)) =
      ∑' n : ℤ,nativePay (fun _=>1) b n p := by
  let g (n : ℤ) := edge p.1 n-p.2
  let S : Set ℤ := {n | on b n=true ∧ g n∈Ioc (0:ℝ) 1}
  have inj : Function.Injective g := (show StrictMono g from fun _ _ e=>sub_lt_sub_right
    (edge_strict h e) _).injective
  have e : g '' S=upJumps (filmOf b p) 0 1 := by
    ext t
    change t∈g '' S ↔ t∈(Ioc (0:ℝ) 1: Set ℝ) ∧ Jump (filmOf b p) false true t
    rcases p with ⟨v,a⟩
    rw [actual_up_jump h b a t]
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact ⟨hn.2,n,hn.1,rfl⟩
    · rintro ⟨ht,n,c,e⟩
      have v : t=g n := e
      exact ⟨n,⟨c,v ▸ ht⟩,v.symm⟩
  have sf : S.Finite := (e ▸ upJumps_finite (filmOf b p) 0 1).of_finite_image inj.injOn
  have N : (upJumps (filmOf b p) 0 1).ncard=S.ncard :=
    e ▸ ncard_image_of_injective S inj
  change ENNReal.ofReal ((upJumps (filmOf b p) 0 1).ncard:ℝ)=_
  rw [N,Set.ncard_eq_toFinset_card _ sf,ENNReal.ofReal_natCast,tsum_eq_sum (s:=sf.toFinset)]
  · have single (n : ℤ) (hn : n∈sf.toFinset) : nativePay (fun _=>1) b n p=1 :=
      ite_eq_left (sf.mem_toFinset.mp hn)
    rw [Finset.sum_congr rfl single]
    simp
  · intro n hn
    exact ite_eq_right (fun q=>hn (sf.mem_toFinset.mpr q))

open scoped Classical ENNReal NNReal in
/-- Genuine nonvacuity of the original S2 stationary target rate:
the true count is integrable and has strictly positive mean 1/2. -/
theorem ideal_oriented_rate (k c hc) :
    Integrable trueCount (idealPath k c hc) ∧
      (∫ f,trueCount f ∂idealPath k c hc)=1/2 := by
  let W (f : U12B206.Film) := ENNReal.ofReal (trueCount f)
  have mw : Measurable W := trueCount_measurable.ennreal_ofReal
  have L : (∫⁻ f,W f ∂idealPath k c hc)=(2:ℝ≥0∞)⁻¹ := by
    unfold idealPath
    rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
      lintegral_map mw (filmOf_meas false),lintegral_map mw (filmOf_meas true)]
    simp only [smul_eq_mul,←mul_add]
    have eq (b : Bool) : (∫⁻ p,W (filmOf b p) ∂ordinary k c hc b)=
        ∫⁻ p,∑' n : ℤ,nativePay (fun _=>1) b n p ∂ordinary k c hc b := by
      apply lintegral_congr_ae
      exact (physical_good k c hc b).mono fun p hp=>native_count_as_edge_sum b hp
    rw [eq false,eq true,ideal_marked_campbell k c hc measurable_const]
    simp [Real.volume_Ioc]
  have pos : 0≤ᵐ[idealPath k c hc] trueCount :=
    Eventually.of_forall (fun f=>Nat.cast_nonneg ((upJumps f 0 1).ncard))
  have A := trueCount_measurable.aestronglyMeasurable (μ:=idealPath k c hc)
  refine ⟨⟨A,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal pos]
    change (∫⁻ f,W f ∂idealPath k c hc)<⊤
    rw [L]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  · rw [integral_eq_lintegral_of_nonneg_ae pos A]
    change (∫⁻ f,W f ∂idealPath k c hc).toReal=_
    rw [L,ENNReal.toReal_inv]
    norm_num

end
end U12B303
