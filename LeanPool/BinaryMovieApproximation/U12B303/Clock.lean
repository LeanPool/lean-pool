/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzIdealRealization
public import LeanPool.BinaryMovieApproximation.U12B232.BorelLift

/-! Real rerooting of the exact original S2 ideal suspension. The
new phase is the physical label at the crossing, not a sampled bit. -/

@[expose] public section
namespace U12B303
open Set Filter MeasureTheory A62U12.Ideal A62U12.Path U12B172 U12B176 U12B206 U12B209
open scoped ENNReal NNReal
noncomputable section



open scoped Classical in
/-- Shift the bi-infinite duration sequence so that edge `n` becomes the new origin. -/
def reroot (n : ℤ) (v : Lengths) : Lengths := fun j=>v (j+n)

open scoped Classical in
theorem reroot_meas (n : ℤ) : Measurable (reroot n) :=
  Measurable.of_eval fun j=>measurable_pi_apply (j+n)

open scoped Classical in
theorem reroot_comp (m n : ℤ) : reroot m ∘ reroot n=reroot (m+n) := by
  funext v j
  simp only [Function.comp_apply,reroot,add_assoc]

open scoped Classical in
theorem phase_comp (b : Bool) (m n : ℤ) : on (on b n) m = on b (m + n) := by
  have e (z : ℤ) : ((if z % 2 = 1 then 1 else 0) : ℤ) = z % 2 := by split <;> omega
  cases b <;>
        simp only [on, slot, Bool.false_eq_true, ite_false, ite_true, add_zero,
          decide_eq_true_eq] <;>
      rw [e, decide_eq_decide] <;>
    omega

open scoped Classical in
theorem phase_zero (b : Bool) : on b 0=b := by cases b <;> decide
open scoped Classical in
theorem phase_one (b : Bool) : on b 1= !b := by cases b <;> decide

open scoped Classical in
theorem phase_succ (b : Bool) (n : ℤ) : on b (n+1)= !(on b n) := by
  rw [add_comm,←phase_comp,phase_one]

open scoped Classical in
theorem reroot_measured (k c hc b) (n : ℤ) :
    MeasurePreserving (reroot n) (atCross k c hc b) (atCross k c hc (on b n)) := by
  have inv (d : Bool) : MeasurePreserving (reroot (-1)) (atCross k c hc
    (!d)) (atCross k c hc d) := by
    refine ⟨reroot_meas _,?_⟩
    rw [←(crossing_next k c hc d).map_eq,Measure.map_map (reroot_meas _) next_meas]
    have e : reroot (-1) ∘ next=id := by funext v j; change v (j+(-1)+1)=v j; congr 1;omega
    rw [e,Measure.map_id]
  refine Int.inductionOn' (motive:=fun n => MeasurePreserving (reroot n) (atCross k c hc b)
    (atCross k c hc (on b n))) n 0 ?_ ?_ ?_
  · rw [phase_zero]
    have z : reroot 0=id := by funext v j; simp [reroot]
    rw [z]
    exact MeasurePreserving.id _
  · intro n _ ih
    have q := (crossing_next k c hc (on b n)).comp ih
    have e : next=reroot 1 := rfl
    rw [e,reroot_comp,add_comm,←phase_succ] at q
    exact q
  · intro n _ ih
    have p : on b n= !(on b (n-1)) := by
      rw [←phase_succ,show n-1+1=n by omega]
    have q := (inv (on b (n-1))).comp (p ▸ ih)
    rw [reroot_comp,show -1+n=n-1 by omega] at q
    exact q

open scoped Classical in
theorem edge_reroot (v : Lengths) (n j : ℤ) :
    edge (reroot n v) j=edge v (j+n)-edge v n := by
  refine Int.inductionOn' (motive:=fun j=>edge (reroot n v) j=edge v (j+n)-edge v n) j 0 ?_ ?_ ?_
  · simp [edge_zero]
  · intro j _ ih
    rw [edge_next,ih,show j+1+n=j+n+1 by omega,edge_next]
    change edge v (j+n)-edge v n+v (j+n)=edge v (j+n)+v (j+n)-edge v n
    ring
  · intro j _ ih
    have m:=edge_next (reroot n v) (j-1)
    rw [show j-1+1=j by omega,ih] at m
    have e:=edge_next v (j+n-1)
    rw [show j+n-1+1=j+n by omega] at e
    rw [show j-1+n=j+n-1 by omega]
    change edge v (j+n)-edge v n=edge (reroot n v) (j-1)+(v (j-1+n):ℝ) at m
    rw [show j-1+n=j+n-1 by omega] at m
    linarith only [m,e]

open scoped Classical in
theorem paint_reroot (b : Bool) (v : Lengths) (n : ℤ) (a : ℝ) :
    paintAt true (on b n) (reroot n v,a-edge v n)=paintAt true b (v,a) := by
  funext t
  simp only [paintAt,decide_eq_decide,ite_true]
  constructor
  · rintro ⟨j,p,l,r⟩
    rw [phase_comp] at p
    rw [edge_reroot] at l r
    refine ⟨j+n,p,by linarith,?_⟩
    rw [show j+n+1=j+1+n by omega]
    linarith
  · rintro ⟨j,p,l,r⟩
    refine ⟨j-n,?_,?_,?_⟩
    · rwa [phase_comp,show j-n+n=j by omega]
    · rw [edge_reroot,show j-n+n=j by omega]
      linarith
    · rw [edge_reroot,show j-n+1+n=j+1 by omega]
      linarith

open scoped Classical in
private theorem lengths_good_meas : MeasurableSet {v : Lengths | good v} := by
  have eq : {v : Lengths | good v} =
      (⋂ n : ℤ,{v : Lengths | 0<v n}) ∩
      (⋂ m : ℕ,⋃ n : ℕ,{v : Lengths | (m:ℝ)<edge v n}) ∩
      (⋂ m : ℕ,⋃ n : ℤ,{v : Lengths | edge v n< -(m:ℝ)}) := by
    ext v
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨h.1,fun m=>h.2.1 m⟩,fun m=>h.2.2 (-m:ℝ)⟩
    · rintro ⟨⟨p,u⟩,l⟩
      refine ⟨p,fun r=>?_,fun r=>?_⟩
      · obtain ⟨m,hm⟩:=exists_nat_gt r
        obtain ⟨n,hn⟩:=u m
        exact ⟨n,hm.trans hn⟩
      · obtain ⟨m,hm⟩:=exists_nat_gt (-r)
        obtain ⟨n,hn⟩:=l m
        exact ⟨n,hn.trans (by linarith)⟩
  rw [eq]
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · exact MeasurableSet.iInter (fun n=>measurableSet_lt measurable_const (measurable_pi_apply n))
    · exact MeasurableSet.iInter fun m=>MeasurableSet.iUnion fun n=>
        measurableSet_lt measurable_const (edge_meas n)
  · exact MeasurableSet.iInter fun m=>MeasurableSet.iUnion fun n=>
      measurableSet_lt (edge_meas n) measurable_const

open scoped Classical in
/-- Paint the duration intervals on admissible sequences and use a constant false signal
otherwise. -/
def filmValue (b : Bool) (p : OriginSpace) : ℝ→Bool :=
  if good p.1 then paintAt true b p else fun _=>false

open scoped Classical in
/-- The regular Boolean film generated by the alternately painted duration intervals. -/
def filmOf (b : Bool) (p : OriginSpace) : U12B206.Film :=
  ⟨filmValue b p,by
    unfold filmValue
    split <;> rename_i h
    · exact film_regular h b p.2
    · intro t
      exact ⟨⟨t+1,by linarith,fun _ _ _=>rfl⟩,⟨t-1,by linarith,false,fun _ _ _=>rfl⟩⟩⟩

open scoped Classical in
theorem filmOf_meas (b : Bool) : Measurable (filmOf b) := by
  apply Measurable.subtype_mk
  unfold filmValue
  exact Measurable.ite (lengths_good_meas.preimage measurable_fst) (paint_meas _ _) measurable_const

open scoped Classical in
theorem filmOf_true {b : Bool} {p : OriginSpace} (hp : good p.1) :
    (filmOf b p).val=paintAt true b p := by simp [filmOf,filmValue,hp]

open scoped Classical in
/-- The exact ideal suspension on the same native regular movie type
as the inherited count and canonical topology. -/
def idealPath (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) : Measure U12B206.Film :=
  (2:ℝ≥0∞)⁻¹ • ((ordinary k c hc false).map (filmOf false))+
  (2:ℝ≥0∞)⁻¹ • ((ordinary k c hc true).map (filmOf true))

open scoped Classical in
instance idealPath_prob (k c hc) : IsProbabilityMeasure (idealPath k c hc) where
  measure_univ := by
    have P (b : Bool) : IsProbabilityMeasure ((ordinary k c hc b).map (filmOf b)) :=
      (Measure.isProbabilityMeasure_map_iff (filmOf_meas b).aemeasurable).mpr inferInstance
    let _ := P false
    let _ := P true
    simp [idealPath,ENNReal.inv_two_add_inv_two]

open scoped Classical in
theorem idealPath_coordinate (k c hc) :
    (idealPath k c hc).map Subtype.val=idealFilm k c hc := by
  unfold idealPath idealFilm phaseFilm
  rw [Measure.map_add _ _ measurable_subtype_coe,Measure.map_smul,Measure.map_smul,
    Measure.map_map measurable_subtype_coe (filmOf_meas false),
    Measure.map_map measurable_subtype_coe (filmOf_meas true)]
  · congr 2
    all_goals
      apply Measure.map_congr
      filter_upwards [physical_good k c hc _] with p hp
      exact filmOf_true hp
  all_goals exact measurable_subtype_coe.aemeasurable

open scoped Classical in
/-- The original suspension is stationary on the actual native
regular movie, not merely on an auxiliary coordinate type. -/
theorem ideal_native_stationary (k c hc) : U12B206.lineStationary (idealPath k c hc) := by
  intro d
  refine ⟨A62U12.Path.timeShift_meas d,?_⟩
  apply A62U12.Path.regular_law_ext
  rw [Measure.map_map measurable_subtype_coe (A62U12.Path.timeShift_meas d),idealPath_coordinate]
  have e : (Subtype.val ∘ A62U12.Path.timeShift d : U12B206.Film→A62U12.Ideal.Film)=
      A62U12.Ideal.slide d ∘ Subtype.val := rfl
  rw [e,←Measure.map_map (slide_meas _)
    measurable_subtype_coe,idealPath_coordinate,ideal_stationary]

open scoped Classical in
theorem good_reroot {v : Lengths} (h : good v) (n : ℤ) : good (reroot n v) := by
  refine ⟨fun j=>h.1 (j+n),fun r=>?_,fun r=>?_⟩
  · obtain ⟨m,hm⟩:=h.2.1 (r+edge v n)
    refine ⟨((m:ℤ)-n).toNat,?_⟩
    rw [edge_reroot]
    have u : (m:ℤ)≤(((m:ℤ)-n).toNat:ℤ)+n := by omega
    have p := (edge_strict h).monotone u
    linarith only [hm,p]
  · obtain ⟨m,hm⟩:=h.2.2 (r+edge v n)
    refine ⟨m-n,?_⟩
    rw [edge_reroot,sub_add_cancel]
    linarith only [hm]

open scoped Classical in
/-- The physical observed movie seen from the actual crossing is the
native rerooted holding array, at its observed phase and age zero. -/
theorem film_at_crossing {v : Lengths} (h : good v) (b : Bool) (n : ℤ) (a : ℝ) :
    A62U12.Path.timeShift (edge v n-a) (filmOf b (v,a)) =
      filmOf (on b n) (reroot n v,0) := by
  apply Subtype.ext
  change slide (edge v n-a) (filmOf b (v,a)).val=
    (filmOf (on b n) (reroot n v,0)).val
  rw [filmOf_true h,filmOf_true (good_reroot h n),slide_age]
  simp only [show a+(edge v n-a)=edge v n by ring]
  simpa only [sub_self] using (paint_reroot b v n (edge v n)).symm

open scoped Classical in
/-- Both physical jump orientations are exactly the actual edges of
the right-regular painted path. -/
theorem actual_jump_to {v : Lengths} (h : good v) (b e : Bool) (a t : ℝ) :
    U12B176.Jump (filmOf b (v,a)) (!e) e t ↔
      ∃ n : ℤ,on b n=e ∧ t=edge v n-a := by
  have P (s : ℝ) (n : ℤ) (lo : edge v n≤a+s) (hi : a+s<edge v (n+1)) :
      (filmOf b (v,a)).val s=on b n := by
    rw [filmOf_true h]
    exact paint_owns h b a s lo hi
  constructor
  · rintro ⟨_,ft,l,lt,prev⟩
    obtain ⟨n,⟨lo,hi⟩,_⟩:=owning_visit h (a+t)
    have c : on b n=e := (P t n lo hi).symm.trans ft
    refine ⟨n,c,?_⟩
    have E : edge v n=a+t := by
      by_contra eq
      have ne : edge v n<a+t := lt_of_le_of_ne lo eq
      let z := (max l (edge v n-a)+t)/2
      have H : max l (edge v n-a)<t := max_lt lt (by linarith)
      have hh : max l (edge v n-a)<z := by unfold z;linarith only [H]
      have zl : l<z := (le_max_left l (edge v n-a)).trans_lt hh
      have zo : edge v n-a<z := (le_max_right l (edge v n-a)).trans_lt hh
      have zt : z<t := by unfold z;linarith
      have zz := P z n (by linarith) (by linarith)
      rw [prev z zl zt,c] at zz
      cases e <;> contradiction
    linarith
  · rintro ⟨n,c,rfl⟩
    have r : edge v n<edge v (n+1) := edge_strict h (by omega)
    have l : edge v (n-1)<edge v n := edge_strict h (by omega)
    have c' : on b (n-1)= !e := by
      have q := phase_succ b (n-1)
      rw [show n-1+1=n by omega,c] at q
      have u:=congrArg Bool.not q
      simpa only [Bool.not_not] using u.symm
    refine ⟨by cases e <;> decide,(P _ n (by linarith) (by linarith)).trans c,
      edge v (n-1)-a,by linarith,?_⟩
    intro s sl st
    apply (P s (n-1) (by linarith) ?_).trans c'
    rw [show n-1+1=n by omega]
    linarith

open scoped Classical in
theorem actual_up_jump {v : Lengths} (h : good v) (b : Bool) (a t : ℝ) :
    Jump (filmOf b (v,a)) false true t ↔ ∃ n : ℤ,on b n=true ∧ t=edge v n-a :=
  actual_jump_to h b true a t

open scoped Classical in
theorem physical_edges {v : Lengths} (h : good v) (b : Bool) (a t : ℝ) :
    (∃ x e,Jump (filmOf b (v,a)) x e t) ↔ ∃ n : ℤ,t=edge v n-a := by
  constructor
  · rintro ⟨x,e,j⟩
    have u : x= !e := by cases x <;> cases e <;> simp_all [Jump]
    subst x
    obtain ⟨n,_,hn⟩:=(actual_jump_to h b e a t).mp j
    exact ⟨n,hn⟩
  · rintro ⟨n,rfl⟩
    exact ⟨!(on b n),on b n,(actual_jump_to h b (on b n) a _).mpr ⟨n,rfl,rfl⟩⟩

open scoped Classical in
/-- Every true crossing in the actual ideal movie admits every finite
block of consecutive complete visits in the native CP53 packet chart. -/
theorem physical_proper_packets {v : Lengths} (h : good v) (b : Bool) (a : ℝ) (l r : ℕ) :
    U12B216.properPackets (filmOf b (v,a)) l r := by
  intro t ht
  obtain ⟨n,_,et⟩:=(actual_up_jump h b a t).mp ht.2
  let step (i : ℕ) : ℤ := n-(l:ℤ)+(i:ℤ)
  let tm (i : Fin (l+r+1)) := edge v (step i.val)-a
  refine ⟨tm,?_,fun i=>(physical_edges h b a _).mpr ⟨step i.val,rfl⟩,?_⟩
  · change edge v (n-(l:ℤ)+(l:ℤ))-a=t
    simpa only [sub_add_cancel] using et.symm
  · intro i
    have suc : step i.succ.val=step i.castSucc.val+1 := by simp [step]; omega
    refine ⟨sub_lt_sub_right (edge_strict h (by rw [suc];omega)) a,?_⟩
    intro s hs x e j
    obtain ⟨m,em⟩:=(physical_edges h b a s).mp ⟨x,e,j⟩
    have h1 : edge v (step i.castSucc.val)<edge v m := by
      have q := hs.1;change edge v (step i.castSucc.val)-a<s at q
      linarith only [q,em]
    have h2 : edge v m<edge v (step i.succ.val) := by
      have q := hs.2;change s<edge v (step i.succ.val)-a at q
      linarith only [q,em]
    have p := (edge_strict h).lt_iff_lt.mp h1
    have q := (edge_strict h).lt_iff_lt.mp h2
    omega

open scoped Classical in
private theorem physical_center_packet (f : U12B206.Film) (a b : ℤ) (l r i : ℕ)
    (hi : i ∈ U12B209.physicalCenters a b l r f) :
    U12B216.completedAt f l r (U12B209.physicalAt a b i f) := by
  let L := physicalSort f a b
  have G := (Finset.mem_filter.mp hi).2
  have bound (j : Fin (l+r+1)) : i-l+j.val<L.length := by
    have h := j.isLt
    have n : i+r<L.length := G.2.1
    omega
  have eq (j : Fin (l+r+1)) : physicalBlock a b l r i f j=L[i-l+j.val]'(bound j) := by
    exact List.getD_eq_getElem _ _ (bound j)
  have step {p q : ℕ} (hp : p<L.length) (hq : q<L.length) (lt : p<q) :
      L[p]<L[q] := List.pairwise_iff_getElem.mp (physicalSort_strict f a b) _ _ hp hq lt
  refine ⟨physicalBlock a b l r i f,?_ ,?_,?_⟩
  · unfold physicalBlock
    dsimp only
    rw [Nat.sub_add_cancel G.1]
  · intro j
    exact ((true_ticks_mem f a b _).mp (physical_sorted_mem (bound j))).2
  · intro j
    refine ⟨?_,?_⟩
    · rw [eq,eq]
      apply step
      simp
    · intro s hs x e hj
      have seen : s∈L := (Finset.mem_sort _).mpr ((true_ticks_mem f a b _).mpr
        ⟨⟨(centers_block_inside f a b l r hi j.castSucc).1.trans hs.1,
          hs.2.le.trans (centers_block_inside f a b l r hi j.succ).2⟩,x,e,hj⟩)
      obtain ⟨k,hk,ek⟩:=(List.exists_mem_iff_getElem (p:=fun x=>x=s)).mp ⟨s,seen,rfl⟩
      have h₁ := hs.1
      have h₂ := hs.2
      rw [eq,←ek] at h₁
      rw [eq,←ek] at h₂
      have order {p q : ℕ} (hp : p<L.length) (hq : q<L.length) (lt : L[p]<L[q]) : p<q := by
        by_contra! n
        rcases lt_or_eq_of_le n with h|h
        · exact lt.not_gt (step hq hp h)
        · cases h
          exact (lt_irrefl _) lt
      have u := order (bound j.castSucc) hk h₁
      have v := order hk (bound j.succ) h₂
      simp only [Fin.val_castSucc,Fin.val_succ] at u v
      omega

open scoped Classical in
private theorem visible_center_meas (a b : ℤ) (l r i : ℕ) :
    MeasurableSet {f : U12B206.Film | i∈U12B209.physicalCenters a b l r f} := by
  simp only [physicalCenters,Finset.mem_filter,Finset.mem_range,Set.ofPred_and]
  exact (measurableSet_lt measurable_const (physicalN_measurable a b)).inter
    ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const
      (physicalN_measurable a b)).inter
      ((measurableSet_Ioc.preimage (physicalAt_measurable a b i)).inter
        (measurableSet_eq_fun (physicalAfter_measurable a b i) measurable_const))))

open scoped Classical in
private theorem proper_packets_meas (l r : ℕ) :
    MeasurableSet {f : U12B206.Film | U12B216.properPackets f l r} := by
  have eq (f : U12B206.Film) : U12B216.properPackets f l r ↔
      ∀ j : ℕ, j∈physicalCenters 0 1 0 0 f →
        ∃ m i : ℕ, i∈physicalCenters (boxLo m) (boxHi m) l r f ∧
          physicalAt (boxLo m) (boxHi m) i f=physicalAt 0 1 j f := by
    constructor
    · intro p j hj
      have ht := physical_center_up f 0 1 0 0 hj
      exact (U12B216.completed_capture f l r ht (p _ ht)).exists
    · intro p t ht
      have it : t∈trueTicks f 0 1 := (true_ticks_mem ..).mpr
        ⟨by simpa using ht.1,false,true,ht.2⟩
      have vv : t∈physicalSort f 0 1 := (Finset.mem_sort _).mpr it
      obtain ⟨j,hj,ej⟩:=(List.exists_mem_iff_getElem (p:=fun x=>x=t)).mp ⟨t,vv,rfl⟩
      have H : physicalAt 0 1 j f=t := (List.getD_eq_getElem _ _ hj).trans ej
      have J : j∈physicalCenters 0 1 0 0 f := by
        have hj' : j<physicalN 0 1 f := hj
        simp only [physicalCenters,Finset.mem_filter,Finset.mem_range,zero_le,add_zero,hj',
          true_and,physicalAfter,ite_true,H]
        exact ⟨ht.1,ht.2.2.1⟩
      obtain ⟨m,i,hi,e⟩:=p j J
      rw [←H,←e]
      exact physical_center_packet f _ _ l r i hi
  simp_rw [eq,imp_iff_not_or,Set.ofPred_forall,Set.ofPred_or,
    Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iInter (fun j=>(visible_center_meas 0 1 0 0 j).compl.union
    (MeasurableSet.iUnion (fun m=>MeasurableSet.iUnion (fun i=>
      (visible_center_meas (U12B209.boxLo m) (U12B209.boxHi m) l r i).inter
        (measurableSet_eq_fun (U12B209.physicalAt_measurable _ _ _)
          (U12B209.physicalAt_measurable _ _ _))))))

open scoped Classical in
/-- The exact proper-flank hypothesis of the original local J1 theorem
holds almost surely on the *measured native film*, for every depth. -/
theorem ideal_proper_packets (k c hc) (l r : ℕ) :
    ∀ᵐ f ∂idealPath k c hc,U12B216.properPackets f l r := by
  have v (b : Bool) : ∀ᵐ f ∂(ordinary k c hc b).map (filmOf b),U12B216.properPackets f l r := by
    apply (ae_map_iff (filmOf_meas b).aemeasurable (proper_packets_meas l r)).mpr
    filter_upwards [physical_good k c hc b] with p hp
    exact physical_proper_packets hp b p.2 l r
  unfold idealPath
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (v false) _,Measure.ae_smul_measure (v true) _⟩

end
end U12B303
