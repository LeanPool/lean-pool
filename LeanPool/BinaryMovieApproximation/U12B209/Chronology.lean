/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B209.WindowChart
public import Mathlib.Data.List.GetD

/-! Literal physical ordinal jump times and postjump colors are
measurable limits of observed bounded grid words. The readout has
explicit missing-index defaults that are not mistaken for visits. -/

@[expose] public section
namespace U12B209
open Set Filter MeasureTheory U12B206 U12B176
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Increasing list of actual jump times in the specified window. -/
def physicalSort (f : Film) (a b : ℤ) := (trueTicks f a b).sort
open scoped Classical in
/-- Increasing list of grid ranks at which the scan detects a change. -/
def scannedSort (f : Film) (n : ℕ) (a b : ℤ) := (scannedTicks f n a b).sort

open scoped Classical in
theorem sorted_scanning (f : Film) (a b : ℤ) :
    ∀ᶠ n in atTop,scannedSort f n a b=(physicalSort f a b).map (gridIndex n) := by
  filter_upwards [scannedTicks_complete f a b] with n ⟨eq,inj⟩
  let L := physicalSort f a b
  have s : L.toFinset=trueTicks f a b := Finset.sort_toFinset _ _
  have m : (L.map (gridIndex n)).toFinset=scannedTicks f n a b := by
    rw [eq,←s]
    ext j
    simp
  have nd : (L.map (gridIndex n)).Nodup := by
    apply List.Nodup.map_on _ (Finset.sort_nodup _ _)
    intro t ht u hu e
    exact inj ((Finset.mem_sort _).mp ht) ((Finset.mem_sort _).mp hu) e
  have pa : (L.map (gridIndex n)).Pairwise (·≤·) :=
    (Finset.pairwise_sort _ _).map _ (fun _ _ q=>gridIndex_mono n q)
  simpa only [m,scannedSort,L] using (List.toFinset_sort (r:=fun i j : ℤ=>i≤j) nd).mpr pa

open scoped Classical in
theorem physical_sorted_mem {f : Film} {a b : ℤ} {i : ℕ}
    (h : i < (physicalSort f a b).length) :
    (physicalSort f a b).getD i 0∈trueTicks f a b := by
  rw [List.getD_eq_getElem _ _ h,←Finset.mem_sort (r:=fun s t : ℝ=>s≤t)]
  exact List.getElem_mem h

open scoped Classical in
/-- Number of actual jump times in the observation window. -/
def physicalN (a b : ℤ) (f : Film) := (physicalSort f a b).length
open scoped Classical in
/-- Number of change ranks detected by the scan in the observation window. -/
def scanN (n : ℕ) (a b : ℤ) (f : Film) := (scannedSort f n a b).length
open scoped Classical in
/-- Actual time of the indexed jump, or zero when the index is out of range. -/
def physicalAt (a b : ℤ) (i : ℕ) (f : Film) : ℝ := (physicalSort f a b).getD i 0
open scoped Classical in
/-- Grid rank of the indexed scanned change, or zero if there is no such change. -/
def scanRank (n : ℕ) (a b : ℤ) (i : ℕ) (f : Film) : ℤ := (scannedSort f n a b).getD i 0
open scoped Classical in
/-- Convert the indexed scanned change rank to its physical grid time. -/
def scanAt (n : ℕ) (a b : ℤ) (i : ℕ) (f : Film) : ℝ := gridTime n (scanRank n a b i f)

open scoped Classical in
/-- Boolean state at the indexed actual jump time, with false as the out-of-range default. -/
def physicalAfter (a b : ℤ) (i : ℕ) (f : Film) : Bool :=
  if i<physicalN a b f then f.val (physicalAt a b i f) else false
open scoped Classical in
/-- Sampled state at the indexed detected change, with false as the out-of-range default. -/
def scanAfter (n : ℕ) (a b : ℤ) (i : ℕ) (f : Film) : Bool :=
  if i<scanN n a b f then sample (mesh n) f (scanRank n a b i f) else false

open scoped Classical in
theorem chron_count (a b : ℤ) (f : Film) :
    ∀ᶠ n in atTop,scanN n a b f=physicalN a b f :=
  (sorted_scanning f a b).mono fun n h=>by simp only [scanN,physicalN,h,List.length_map]

open scoped Classical in
theorem chron_rank (a b : ℤ) (i : ℕ) (f : Film) :
    ∀ᶠ n in atTop,scanRank n a b i f=gridIndex n (physicalAt a b i f) := by
  filter_upwards [sorted_scanning f a b] with n h
  have z : gridIndex n 0=0 := by simp [gridIndex]
  rw [scanRank,h,←z,List.getD_map]
  simp only [physicalAt]

open scoped Classical in
theorem chron_time (a b : ℤ) (i : ℕ) (f : Film) :
    Tendsto (fun n=>scanAt n a b i f) atTop (𝓝 (physicalAt a b i f)) := by
  apply (round_tendsto (physicalAt a b i f)).congr'
  exact (chron_rank a b i f).mono (fun n hn=>by simp [scanAt,hn,gridRound])

open scoped Classical in
theorem chron_after (a b : ℤ) (i : ℕ) (f : Film) :
    ∀ᶠ n in atTop,scanAfter n a b i f=physicalAfter a b i f := by
  by_cases h : i<physicalN a b f
  · have ht := physical_sorted_mem (f:=f) (a:=a) (b:=b) h
    obtain ⟨_,x,e,J⟩:=(true_ticks_mem f a b _).mp ht
    filter_upwards [chron_rank a b i f,chron_count a b f,actual_jump_seen f J] with n hn hc he
    simp only [physicalAfter,scanAfter,h,hc,ite_true,hn,physicalAt,he.2,J.2.1]
  · filter_upwards [chron_count a b f] with n hc
    simp only [physicalAfter,scanAfter,h,hc,ite_false]

open scoped Classical in
/-- Measurability of every literal finite-window grid functional, as a
factor of a finite binary word, without assuming path regularity for the
word-space distributions. -/
theorem measurable_of_finite_read {Z : Type*} [MeasurableSpace Z] (n : ℕ) (S : Finset ℤ)
    (F : Film → Z) (loc : ∀ f g : Film,(∀ j∈S,sample (mesh n) f j=sample (mesh n) g j)→F f=F g) :
    Measurable F := by
  let read (f : Film) (i : S) := sample (mesh n) f i
  let base : Film := ⟨fun _=>false,fun t=>⟨⟨t+1,by linarith,fun _ _ _=>rfl⟩,t-1,
      by linarith,false,fun _ _ _=>rfl⟩⟩
  let choose (w : S→Bool) : Film := if h : ∃ f : Film,read f=w then Classical.choose h else base
  have h (f : Film) : F f=F (choose (read f)) := by
    have e : ∃ g : Film,read g=read f := ⟨f,rfl⟩
    apply loc
    intro j hj
    have q : read (choose (read f))=read f := by
      simp only [choose,dite_eq_left e,Classical.choose_spec e]
    exact (congrFun q ⟨j,hj⟩).symm
  have r : Measurable read:=Measurable.of_eval (fun i=>(measurable_pi_apply (i:ℤ)).comp
    (sample_measurable _))
  have ex : F=(F ∘ choose) ∘ read := funext h
  rw [ex]
  exact (measurable_of_countable (F ∘ choose)).comp r

open scoped Classical in
theorem scanned_finite_scope (n : ℕ) (a b : ℤ) (f g : Film)
    (eq : ∀ j ∈ Finset.Icc (aligned n a) (aligned n b),
      sample (mesh n) f j = sample (mesh n) g j) :
    scannedSort f n a b=scannedSort g n a b := by
  unfold scannedSort
  congr 1
  ext j
  simp only [scannedTicks,Finset.mem_filter]
  by_cases hj : j∈Finset.Ioc (aligned n a) (aligned n b)
  · rw [and_congr_right_iff]
    intro _
    obtain ⟨l,r⟩:=Finset.mem_Ioc.mp hj
    rw [changes,changes,eq j (Finset.mem_Icc.mpr ⟨l.le,r⟩),
      eq (j-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  · simp [hj]

open scoped Classical in
theorem scanN_measurable (n : ℕ) (a b : ℤ) : Measurable (scanN n a b) :=
  measurable_of_finite_read n (Finset.Icc (aligned n a) (aligned n b)) _
    (fun f g eq=>congrArg List.length (scanned_finite_scope n a b f g eq))

open scoped Classical in
theorem scanRank_measurable (n : ℕ) (a b : ℤ) (i : ℕ) : Measurable (scanRank n a b i) :=
  measurable_of_finite_read n (Finset.Icc (aligned n a) (aligned n b)) _
    (fun f g eq=>congrArg (fun s : List ℤ=>s.getD i 0) (scanned_finite_scope n a b f g eq))

open scoped Classical in
theorem scanAt_measurable (n : ℕ) (a b : ℤ) (i : ℕ) : Measurable (scanAt n a b i) :=
  (measurable_of_countable (gridTime n)).comp (scanRank_measurable n a b i)

open scoped Classical in
theorem scanAfter_measurable (n : ℕ) (a b : ℤ) (i : ℕ) : Measurable (scanAfter n a b i) := by
  apply measurable_of_finite_read n (Finset.Icc (aligned n a) (aligned n b))
  intro f g eq
  have h:=scanned_finite_scope n a b f g eq
  unfold scanAfter scanRank scanN
  rw [h]
  split_ifs with hi
  · apply eq
    have j : (scannedSort g n a b).getD i 0∈scannedTicks g n a b := by
      rw [List.getD_eq_getElem _ _ hi,←Finset.mem_sort (r:=fun s t : ℤ=>s≤t)]
      exact List.getElem_mem hi
    obtain ⟨l,r⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp j).1
    exact Finset.mem_Icc.mpr ⟨l.le,r⟩
  · rfl

open scoped Classical in
theorem physicalN_measurable (a b : ℤ) : Measurable (physicalN a b) := by
  apply measurable_of_tendsto_metrizable (fun n=>scanN_measurable n a b)
  apply tendsto_pi_nhds.mpr
  intro f
  have ev : (fun n=>scanN n a b f)=ᶠ[atTop](fun _=>physicalN a b f) := chron_count a b f
  exact tendsto_const_nhds.congr' ev.symm

open scoped Classical in
theorem physicalAt_measurable (a b : ℤ) (i : ℕ) : Measurable (physicalAt a b i) :=
  measurable_of_tendsto_metrizable (fun n=>scanAt_measurable n a b i)
    (tendsto_pi_nhds.mpr (chron_time a b i))

open scoped Classical in
theorem physicalAfter_measurable (a b : ℤ) (i : ℕ) : Measurable (physicalAfter a b i) := by
  have E : ∀ n,MeasurableSet {f : Film | scanAfter n a b i f=true} :=
    fun n=>measurableSet_eq_fun (scanAfter_measurable n a b i) measurable_const
  have eq : {f : Film | physicalAfter a b i f=true}=
      ⋃ N : ℕ,⋂ n : ℕ,⋂ (_ : N≤n),{f : Film | scanAfter n a b i f=true} := by
    ext f
    simp only [Set.mem_ofPred_eq,mem_iUnion,mem_iInter,←eventually_atTop]
    constructor
    · intro t
      exact (chron_after a b i f).mono (fun n hn=>hn.trans t)
    · intro q
      obtain ⟨n,p,s⟩:=((chron_after a b i f).and q).exists
      exact p.symm.trans s
  have m : MeasurableSet {f : Film | physicalAfter a b i f=true} := by
    rw [eq];exact MeasurableSet.iUnion (fun _=>MeasurableSet.iInter (fun n=>MeasurableSet.iInter
        (fun _=>E n)))
  have same : physicalAfter a b i=(fun f=>if f∈{f :
    Film | physicalAfter a b i f=true} then true else false) := by
    funext f
    split_ifs with h
    · exact h
    · exact Bool.eq_false_of_not_eq_true h
  rw [same]
  exact measurable_const.ite m measurable_const

end
end U12B209
