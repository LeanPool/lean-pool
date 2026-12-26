/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.LiteralFilm

/-! Exact physically timed gate as a measurable read of the genuine
retimed regular movie on the enclosing window. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B176 A62U12.Path
open A62U12.Ideal (Epochs epochLaw ticks)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Shift the clock-played film so its playback origin is at the specified anchor. -/
def anchoredPlayback (a T : ℝ) (p : GridWord × Epochs) : Film :=
  timeShift (-a) (playbackLine T p)

open scoped Classical in
theorem anchoredPlayback_measurable (a T : ℝ) : Measurable (anchoredPlayback a T) :=
  (timeShift_meas _).comp (playbackLine_measurable T)

open scoped Classical in
theorem jump_linear_shift (f : Film) (a t : ℝ) (x e : Bool) :
    Jump (timeShift (-a) f) x e t ↔ Jump f x e (t-a) := by
  constructor
  · rintro ⟨n,ce,l,lt,pre⟩
    change f.val (t+ -a)=e at ce
    refine ⟨n,by simpa only [sub_eq_add_neg] using ce,l-a,sub_lt_sub_right lt _,?_⟩
    intro s ls st
    have e := pre (s+a) (by linarith) (by linarith)
    change f.val (s+a + -a)=x at e
    simpa only [add_neg_cancel_right] using e
  · rintro ⟨n,ce,l,lt,pre⟩
    refine ⟨n,?_ ,l+a,by linarith,fun s ls st=>by
      change f.val (s + -a)=x
      exact pre _ (by linarith) (by linarith)⟩
    change f.val (t+ -a)=e
    simpa only [sub_eq_add_neg] using ce

open scoped Classical in
theorem rankToFin {ω : Epochs} {j : ℤ} (lo : 0 < j) (hi : j ≤ ω.1) :
    ∃ q : Fin ω.1,((q.val+1:ℕ):ℤ)=j := by
  let q : Nat := j.toNat-1
  have upper := Int.toNat_le.mpr hi
  have qt : q<ω.1 := by dsimp [q];omega
  have eq : ((q+1:ℕ):ℤ)=j := by dsimp [q];omega
  exact ⟨⟨q,qt⟩,eq⟩

open scoped Classical in
theorem anchored_jump_ticks (x : GridWord) (ω : Epochs) {a b : ℤ}
    (g : strictEpochs ((b : ℝ) - (a : ℝ)) ω) :
    trueTicks (anchoredPlayback (a:ℝ) ((b:ℝ)-(a:ℝ)) (x,ω)) a b=
      (Windowed x 0 ω.1).image (fun j=>(a:ℝ)+epochAt ((b:ℝ)-(a:ℝ)) ω j) := by
  let T := (b:ℝ)-(a:ℝ)
  ext t
  rw [true_ticks_mem,Finset.mem_image]
  constructor
  · rintro ⟨_,u,v,J⟩
    have step : Jump (playbackLine T (x,ω)) u v (t-(a:ℝ)) :=
      (jump_linear_shift _ _ _ _ _).mp J
    obtain ⟨j,eq,jump⟩:=literal_jump_rank_exists g x step
    refine ⟨((j.val+1:ℕ):ℤ),Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by positivity,by exact_mod_cast j.isLt⟩,jump⟩,?_⟩
    rw [sorted_epochAt g j,eq]
    ring
  · rintro ⟨j,hj,rfl⟩
    have dif := (Finset.mem_filter.mp hj).2
    obtain ⟨lo,hi⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
    obtain ⟨q,eq⟩:=rankToFin (ω:=ω) lo hi
    have H := sortedTick_inside T ω g q
    rw [←eq] at dif ⊢
    rw [sorted_epochAt g q]
    refine ⟨⟨by linarith [H.1],by dsimp [T] at H;linarith [H.2]⟩,x q.val,x (q.val+1:ℕ),?_⟩
    apply (jump_linear_shift _ _ _ _ _).mpr
    have Q := literal_jump_at_rank g x q dif
    rwa [add_sub_cancel_left]

open scoped Classical in
theorem anchored_ordered_chart (x : GridWord) (ω : Epochs) {a b : ℤ}
    (g : strictEpochs ((b : ℝ) - (a : ℝ)) ω) :
    physicalSort (anchoredPlayback (a:ℝ) ((b:ℝ)-(a:ℝ)) (x,ω)) a b=
      (flips x ω.1).map (fun j=>(a:ℝ)+epochAt ((b:ℝ)-(a:ℝ)) ω j) := by
  let T := (b:ℝ)-(a:ℝ)
  let F (j : ℤ) := (a:ℝ)+epochAt T ω j
  let S := Windowed x 0 ω.1
  let L := (flips x ω.1).map F
  have so (i j : ℤ) (hi : i∈S) (hj : j∈S) (ij : i<j) : F i<F j := by
    have il := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
    have jl := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
    obtain ⟨p,pe⟩:=rankToFin (ω:=ω) il.1 il.2
    obtain ⟨q,qe⟩:=rankToFin (ω:=ω) jl.1 jl.2
    unfold F
    rw [←pe,←qe,sorted_epochAt g p,sorted_epochAt g q]
    apply add_lt_add_right
    apply sortedTick_increasing _ _ g
    change p.val<q.val
    omega
  have pw : L.Pairwise (·≤·) := by
    let K := flips x ω.1
    have base : K.Pairwise (·≤·) := Finset.pairwise_sort _ _
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have i0 : i<K.length := by simpa only [L,List.length_map] using hi
    have j0 : j<K.length := by simpa only [L,List.length_map] using hj
    have il := (Finset.mem_sort _).mp (List.getElem_mem (l:=K) i0)
    have jl := (Finset.mem_sort _).mp (List.getElem_mem (l:=K) j0)
    have le := List.pairwise_iff_getElem.mp base i j i0 j0 ij
    change (K.map F)[i]≤(K.map F)[j]
    simp only [List.getElem_map]
    exact le.eq_or_lt.elim (fun h=>by rw [h]) (fun h=>(so _ _ il jl h).le)
  have nd : L.Nodup := by
    apply List.Nodup.map_on _ (Finset.sort_nodup _ _)
    intro i hi j hj e
    have m := (Finset.mem_sort _).mp hi
    have v := (Finset.mem_sort _).mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((so i j m v h).ne e).elim
    · exact h
    · exact ((so j i v m h).ne e.symm).elim
  have eq : L.toFinset=trueTicks (anchoredPlayback (a:ℝ) T (x,ω)) a b := by
    rw [anchored_jump_ticks x ω g]
    ext j
    simp [L,F,flips,T]
  have R := (List.toFinset_sort (r:=fun x y : ℝ=>x≤y) nd).mpr pw
  rw [eq] at R
  exact R

open scoped Classical in
theorem anchored_after_epoch (x : GridWord) (ω : Epochs) {a T : ℝ} {j : ℤ}
    (g : strictEpochs T ω) (lo : 0 < j) (hi : j ≤ ω.1) :
    (anchoredPlayback a T (x,ω)).val (a+epochAt T ω j)=x j := by
  obtain ⟨q,eq⟩:=rankToFin (ω:=ω) lo hi
  change x (ticks T (a+epochAt T ω j+-a) ω)=x j
  rw [add_right_comm,add_neg_cancel,zero_add,←eq,sorted_epochAt g q,ticks_at_sorted]

open scoped Classical in
/-- Full timed mark is not an ancillary rank statistic. At the
actual strict native epochs it is exactly the measurable genuine
physical complete-visit read on the visible playback film. -/
theorem fullTimed_is_physical_read (x : GridWord) (ω : Epochs) {a b : ℤ}
    (g : strictEpochs ((b : ℝ) - (a : ℝ)) ω) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) :
    fullTimed ((b:ℝ)-(a:ℝ)) (-(a:ℝ)) (1-(a:ℝ)) l r G (x,ω)=
      nativeMarks a b l r G (anchoredPlayback (a:ℝ) ((b:ℝ)-(a:ℝ)) (x,ω)) := by
  let T := (b:ℝ)-(a:ℝ)
  let f := anchoredPlayback (a:ℝ) T (x,ω)
  let L := flips x ω.1
  let F (j : ℤ) := (a:ℝ)+epochAt T ω j
  have eq : physicalSort f a b=L.map F := anchored_ordered_chart x ω g
  have len : physicalN a b f=L.length := by unfold physicalN;rw [eq,List.length_map]
  have at' (i : ℕ) (hi : i<L.length) : physicalAt a b i f=F (rankAt L i) := by
    unfold physicalAt rankAt
    rw [eq,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,
        List.getD_eq_getElem _ _ hi]
  have avail (i : ℕ) (hi : i<L.length) : rankAt L i∈Finset.Ioc 0 (ω.1:ℤ) := by
    rw [rankAt,List.getD_eq_getElem _ _ hi]
    exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.getElem_mem hi))).1
  change packets x L l r T G ω (timeCut T (-(a:ℝ)) (1-(a:ℝ)) ω)=nativeMarks a b l r G f
  unfold packets nativeMarks physicalCenters kept
  simp_rw [Finset.card_filter,Nat.cast_sum,Finset.sum_filter,len]
  apply Finset.sum_congr rfl
  intro i im
  have hi := Finset.mem_range.mp im
  have hidx := Finset.mem_Ioc.mp (avail i hi)
  have after : physicalAfter a b i f=x (rankAt L i) := by
    unfold physicalAfter
    rw [ite_eq_left (len.symm ▸ hi),at' i hi]
    exact anchored_after_epoch x ω g hidx.1 hidx.2
  have cut : timeCut T (-(a:ℝ)) (1-(a:ℝ)) ω (rankAt L i)↔physicalAt a b i f∈Ioc 0 1 := by
    rw [at' i hi]
    change epochAt T ω (rankAt L i)∈Ioc (-(a:ℝ)) (1-(a:ℝ))↔F (rankAt L i)∈Ioc 0 1
    simp only [Set.mem_Ioc,F]
    constructor <;> rintro ⟨lo,up⟩ <;> exact ⟨by linarith,by linarith⟩
  have P (il : l ≤ i) (ir : i+r<L.length) :
      ω∈packetEvent T G (rankBlock L l r i)↔
        blockDurations (physicalBlock a b l r i f)∈G := by
    have ix (j : Fin (l+r+1)) : i-l+j.val<L.length := by have z:=j.isLt;omega
    have sub (j : Fin (l+r+1)) :
        physicalBlock a b l r i f j=F (rankBlock L l r i j) := at' _ (ix j)
    have E : rankDurations T (rankBlock L l r i) ω=
        blockDurations (physicalBlock a b l r i f) := by
      funext j
      unfold rankDurations blockDurations
      rw [sub,sub]
      dsimp only [F]
      ring
    have vv (j : Fin (l+r+1)) : ω∈rankValid T (rankBlock L l r i j) := by
      have e := Finset.mem_Ioc.mp (avail _ (ix j))
      exact ⟨g,e.1,e.2⟩
    change ((∀ j,ω∈rankValid T (rankBlock L l r i j))∧
      rankDurations T (rankBlock L l r i) ω∈G)↔_
    rw [E]
    exact ⟨And.right,fun p=>⟨vv,p⟩⟩
  by_cases il : l ≤ i <;> by_cases ir : i+r<L.length
  · simp only [packetClaim,il,ir,true_and,P il
    ir,←after,cut,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    by_cases C : physicalAt a b i f∈Ioc 0 1 <;>
      by_cases A : physicalAfter a b i f=true <;>
      by_cases V : blockDurations (physicalBlock a b l r i f)∈G <;> simp [C,A,V]
  · simp [packetClaim,il,ir]
  · simp [packetClaim,il]
  · simp [packetClaim,il]

open scoped Classical in
/-- Original timed selected observable is determined by the full
literal regularized movie, with no unseen true microscopic marks. -/
theorem observed_timed_measure_identity (P : Measure GridWord)
    {a b : ℤ} (ab : a < b) {h : ℝ} (_h0 : 0 < h) (l r : ℕ)
    {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let T := (b:ℝ)-(a:ℝ)
    let μ := P.prod (epochLaw (T/h).toNNReal)
    ∫ p,fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G p ∂μ=
      ∫ f,nativeMarks a b l r G f ∂μ.map (anchoredPlayback (a:ℝ) T) := by
  dsimp only
  let T := (b:ℝ)-(a:ℝ)
  have T0 : 0<T := sub_pos.mpr (by exact_mod_cast ab)
  rw [integral_map (anchoredPlayback_measurable _ _).aemeasurable
    (nativeMarks_measurable a b l r mG).aestronglyMeasurable]
  have strict := (Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=epochLaw (T/h).toNNReal)).ae
    (strict_epoch_ae T0 (T/h).toNNReal)
  exact integral_congr_ae (strict.mono (fun p hp=>fullTimed_is_physical_read p.1 p.2 hp l r G))

end
end U12B213
