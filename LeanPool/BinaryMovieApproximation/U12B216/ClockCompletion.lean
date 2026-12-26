/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.CompleteRanks

/-! Conditional observed completion count on the actual finite
clock. Exact stationary read probability applies even though the
central rank itself is sampled by the independent literal epochs. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory U12B206 U12B209 U12B213 U12B136
open A62U12.Ideal (Epochs epochLaw ticks ticks_le ticks_end index_meas)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Clock samples with at least `K` ticks before the window and at least `K` after it. -/
def clockCover (K : ℕ) (T s u : ℝ) : Set Epochs :=
  {ω | K≤ticks T s ω ∧ K≤ω.1-ticks T u ω}

open scoped Classical in
/-- Number of clock ranks falling in the time window. -/
def bandCount (T s u : ℝ) (ω : Epochs) : ℝ := (timedRanks T s u ω).card

open scoped Classical in
/-- Number of window ranks whose translated word has a complete local ingress record. -/
def pickedCount (K l r : ℕ) (T s u : ℝ) (p : GridWord × Epochs) : ℝ :=
  (pickedRanks K l r T s u p.1 p.2).card

open scoped Classical in
theorem picked_section (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    (K l r : ℕ) (T s u : ℝ) (ω : Epochs) :
    ∫ x,pickedCount K l r T s u (x,ω) ∂P=P.real (completeNear K l r)*bandCount T s u ω := by
  let E (j : ℤ) := (translate j)⁻¹' completeNear K l r
  have me (j : ℤ) : MeasurableSet (E j) := (completeNear_measurable ..).preimage (st j).measurable
  have sum (x : GridWord) : pickedCount K l r T s u (x,ω)=
      ∑ j∈timedRanks T s u ω,(E j).indicator (fun _=>(1:ℝ)) x := by
    simp only [pickedCount,pickedRanks,Finset.card_filter,Nat.cast_sum,Set.indicator_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (↑(if translate j x∈completeNear K l r then (1:ℕ) else 0):ℝ)=_
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,E,Set.mem_preimage]
  simp_rw [sum]
  rw [integral_finsetSum _ (fun j _=>(integrable_const (1:ℝ)).indicator (me j))]
  have f (j : ℤ) : (∫ x,(E j).indicator (fun _=>(1:ℝ)) x ∂P)=P.real (completeNear K l r) := by
    rw [integral_indicator_const (1:ℝ) (me j),smul_eq_mul,mul_one]
    exact (st j).measureReal_preimage (completeNear_measurable ..).nullMeasurableSet
  simp_rw [f]
  simp [bandCount,nsmul_eq_mul,mul_comm]

open scoped Classical in
theorem clockCover_measurable (K : ℕ) (T s u : ℝ) : MeasurableSet (clockCover K T s u) := by
  have m : Measurable (fun ω : Epochs=>ω.1-ticks T u ω) :=
    (measurable_of_countable (fun q : ℕ×ℕ=>q.1-q.2)).comp
      (measurable_fst.prodMk (A62U12.Ideal.ticks_meas T u))
  exact (measurableSet_le measurable_const (A62U12.Ideal.ticks_meas T s)).inter
    (measurableSet_le measurable_const m)

open scoped Classical in
theorem bandCount_measurable (T s u : ℝ) : Measurable (bandCount T s u) := by
  have e (ω : Epochs) : bandCount T s u ω=((ticks T u ω-ticks T s ω:ℕ):ℝ) := by
    simp [bandCount,timedRanks_count]
  rw [funext e]
  exact (measurable_of_countable (fun q : ℕ×ℕ=>((q.1-q.2:ℕ):ℝ))).comp
    ((A62U12.Ideal.ticks_meas T u).prodMk (A62U12.Ideal.ticks_meas T s))

open scoped Classical in
theorem pickedCount_measurable (K l r : ℕ) (T s u : ℝ) : Measurable (pickedCount K l r T s u) := by
  let D (j : ℤ) : Set (GridWord×Epochs) :=
    {p | (ticks T s p.2:ℤ)<j ∧ j≤(ticks T u p.2:ℤ) ∧ translate j p.1∈completeNear K l r}
  have a (t : ℝ) : Measurable (fun p : GridWord×Epochs=>(ticks T t p.2:ℤ)) :=
    (measurable_of_countable (fun n :
      ℕ=>(n:ℤ))).comp ((A62U12.Ideal.ticks_meas T t).comp measurable_snd)
  have mD (j : ℤ) : MeasurableSet (D j) := by
    have z : Measurable (fun p : GridWord×Epochs=>translate j p.1) :=
      (Measurable.of_eval (fun i=>measurable_pi_apply (i+j))).comp measurable_fst
    exact (measurableSet_lt (a s) measurable_const).inter
      ((measurableSet_le measurable_const (a u)).inter ((completeNear_measurable ..).preimage z))
  let g (j : ℤ) (p : GridWord×Epochs) : ℝ≥0∞ := if p∈D j then 1 else 0
  have mm : Measurable (fun p=>(∑' j,g j p).toReal) :=
    (Measurable.tsum (fun j=>Measurable.ite
      (mD j) measurable_const measurable_const)).ennreal_toReal
  have e : (fun p=>(∑' j,g j p).toReal)=pickedCount K l r T s u := by
    funext p
    let R := pickedRanks K l r T s u p.1 p.2
    have eq (j : ℤ) : p∈D j↔j∈R := by
      simp [D,R,pickedRanks,timedRanks,and_assoc]
    have S : (∑' j,g j p)=∑ j∈R,g j p := tsum_eq_sum (s:=R) (fun j hj=>by simp [g,eq,hj])
    rw [S]
    have sq : (∑ j∈R,g j p)=(R.card:ℝ≥0∞) := by
      calc
        _=∑ _j∈R,(1:ℝ≥0∞) := Finset.sum_congr rfl (fun j hj=>by simp [g,eq,hj])
        _=_ := by simp
    rw [sq,ENNReal.toReal_natCast]
    rfl
  rwa [e] at mm

open scoped Classical in
theorem bandCount_bounded (T s u : ℝ) (ω : Epochs) : 0≤bandCount T s u ω ∧
    bandCount T s u ω≤clockNumber ω := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  unfold bandCount clockNumber
  rw [timedRanks_count]
  exact_mod_cast (Nat.sub_le _ _ |>.trans (ticks_le _ _ _))

open scoped Classical in
theorem pickedCount_bounded (K l r : ℕ) (T s u : ℝ) (p : GridWord × Epochs) :
    0≤pickedCount K l r T s u p ∧ pickedCount K l r T s u p≤clockNumber p.2 := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  apply le_trans _ (bandCount_bounded T s u p.2).2
  unfold pickedCount bandCount pickedRanks
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _))

open scoped Classical in
theorem fullTimed_le_all_ingress (T s u : ℝ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ))
    (x : GridWord) (ω : Epochs) :
    fullTimed T s u l r G (x,ω)≤pickedCount 0 0 0 T s u (x,ω) := by
  let K := kept x (flips x ω.1) l r T G ω (timeCut T s u ω)
  let R := pickedRanks 0 0 0 T s u x ω
  let f (i : K) : R := ⟨rankAt (flips x ω.1) i.val,by
    obtain ⟨ii,⟨_,_,after,P⟩,cut⟩:=Finset.mem_filter.mp i.property
    let j := rankAt (flips x ω.1) i.val
    have ind := Finset.mem_range.mp ii
    have jp := Finset.mem_Ioc.mp (full_stream_length_valid x ω i.val ind)
    have jj : changes x j := by
      unfold j rankAt
      rw [List.getD_eq_getElem _ _ ind]
      exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.getElem_mem ind))).2
    have b : x (j-1)=false := by
      cases eq : x (j-1)
      · rfl
      · exact (jj (eq.trans after.symm)).elim
    have ge : strictEpochs T ω := (P.1 0).1
    have t : epochAt T ω j∈Ioc s u := cut
    have a : ¬j≤(ticks T s ω:ℤ) := fun p=>t.1.not_ge ((epochAt_threshold ge jp.1 jp.2 s).mpr p)
    have h := (epochAt_threshold ge jp.1 jp.2 u).mp t.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge a,h⟩,?_⟩
    refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
    change x (-1+j)=false ∧ x (0+j)=true
    rw [show -1+j=j-1 by omega,zero_add]
    exact ⟨b,after⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    have v := congrArg Subtype.val e
    change rankAt (flips x ω.1) i.val=rankAt (flips x ω.1) j.val at v
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
    simp only [rankAt,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at v
    exact Subtype.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp v)
  have p := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at p
  change (K.card:ℝ)≤(R.card:ℝ)
  exact_mod_cast p

open scoped Classical in
theorem completed_expectation_sandwich (P : Measure GridWord) [IsProbabilityMeasure P]
    (st : stationaryGrid P) {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) (s u : ℝ) (K l r : ℕ) :
    let ν := epochLaw (T/h).toNNReal
    P.real (completeNear K l r)*(∫ ω,(clockCover K T s u).indicator (bandCount T s u) ω ∂ν)
      ≤(∫ p,fullTimed T s u l r Set.univ p ∂P.prod ν) ∧
    ∀ G : Set (Fin (l+r)→ℝ), MeasurableSet G →
      (∫ p,fullTimed T s u l r G p ∂P.prod ν)≤P.real ingress*(∫ ω,bandCount T s u ω ∂ν) := by
  dsimp only
  let ν := epochLaw (T/h).toNNReal
  have wt : ∀ᵐ p ∂P.prod ν,strictEpochs T p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=ν)).ae (strict_epoch_ae T0 _)
  have I (K l r : ℕ) : Integrable (pickedCount K l r T s u) (P.prod ν) :=
    (jointly_count_integrable P T0 h0).mono' (pickedCount_measurable ..).aestronglyMeasurable
      (Eventually.of_forall (fun p=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (pickedCount_bounded _ _ _ _ _ _ p).1]
        exact (pickedCount_bounded _ _ _ _ _ _ p).2))
  let E := clockCover K T s u
  let g := (Prod.snd ⁻¹' E).indicator (pickedCount K l r T s u)
  have mg : Integrable g (P.prod ν) := (I K l r).indicator ((clockCover_measurable ..).preimage
    measurable_snd)
  have lower : ∀ᵐ p ∂P.prod ν,g p≤fullTimed T s u l r Set.univ p := by
    filter_upwards [wt] with p hp
    by_cases e : p.2∈E
    · rw [show g p=pickedCount K l r T s u p from Set.indicator_of_mem
      (show p∈Prod.snd ⁻¹' E from e) _]
      exact completeCount_lower_pathwise T s u K l r p.1 p.2 hp e.1 e.2
    · rw [show g p=0 from Set.indicator_of_notMem (show p∉Prod.snd ⁻¹' E from e) _]
      exact Nat.cast_nonneg _
  have Eg : (∫ p,g p ∂P.prod ν)=
      P.real (completeNear K l r)*(∫ ω,E.indicator (bandCount T s u) ω ∂ν) := by
    rw [integral_prod_symm _ mg,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>by
      change (∫ x,g (x,ω) ∂P)=P.real (completeNear K l r)*E.indicator (bandCount T s u) ω
      by_cases e : ω∈E
      · have gg : (fun x : GridWord=>g (x,ω))=fun x=>pickedCount K l r T s u (x,ω) :=
          funext (fun x=>Set.indicator_of_mem (show (x,ω)∈Prod.snd ⁻¹' E from e) _)
        rw [gg,Set.indicator_of_mem e]
        exact picked_section P st K l r T s u ω
      · have gg : (fun x : GridWord=>g (x,ω))=fun _=>0 :=
          funext (fun x=>Set.indicator_of_notMem (show (x,ω)∉Prod.snd ⁻¹' E from e) _)
        rw [gg,Set.indicator_of_notMem e,integral_zero,mul_zero]
  constructor
  · rw [←Eg]
    exact integral_mono_ae mg (fullTimed_integrable P T0 h0 s u l r MeasurableSet.univ) lower
  · intro G mG
    have upper := integral_mono (fullTimed_integrable P T0 h0 s u l r mG) (I 0 0 0)
      (fun p=>fullTimed_le_all_ingress T s u l r G p.1 p.2)
    rw [integral_prod_symm _ (I 0 0 0)] at upper
    simp_rw [picked_section P st 0 0 0 T s u,integral_const_mul] at upper
    have eq : completeNear 0 0 0=ingress := by ext x; simp [completeNear]
    rwa [eq] at upper

end
end U12B216
