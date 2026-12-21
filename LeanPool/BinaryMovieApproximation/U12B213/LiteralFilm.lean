/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.SwapBound

/-! The literal count-plus-epoch movie as an actual regular binary
film. On its full-probability distinct interior epochs, its physical
jumps are exactly the sampled color flips at sorted available ranks. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B176 A62U12.Path
open A62U12.Ideal (Epochs epochLaw ticks ticks_end index_meas fullPlay)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem countLocallyStep (T t : ℝ) (ω : Epochs) :
    ∃ d>0,
      (∀ s∈Ico t (t+d),ticks T s ω=ticks T t ω) ∧
      ∀ s∈Ioo (t-d) t,ticks T s ω=ticks T (t-d/2) ω := by
  let F := (Set.range (epochTime T ω)) \ {t}
  have fc : IsClosed F := ((Set.finite_range (epochTime T ω)).subset
    (show F⊆Set.range (epochTime T ω) from sdiff_subset)).isClosed
  have nt : t∈Fᶜ := by simp [F]
  obtain ⟨d,dp,box⟩ := Metric.mem_nhds_iff.mp (fc.isOpen_compl.mem_nhds nt)
  have no (u : ℝ) (hu : u∈Ioo (t-d) (t+d)) (j : ℕ) (hj : j<ω.1)
      (eq : T*(ω.2 j:ℝ)=u) : u=t := by
    by_contra ne
    have mb : u∈Metric.ball t d := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact box mb ⟨⟨⟨j,hj⟩,eq⟩,by simpa using ne⟩
  have same {v w : ℝ} (vv : v∈Ioo (t-d) (t+d)) (ww : w∈Ioo (t-d) (t+d))
      (side : (t≤v ∧ t≤w) ∨ (v<t ∧ w<t)) : ticks T v ω=ticks T w ω := by
    unfold ticks
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    have H : T*(ω.2 j:ℝ)≤v ↔ T*(ω.2 j:ℝ)≤w := by
      constructor
      · intro h
        by_contra! h'
        have id := no _ ⟨ww.1.trans h',h.trans_lt vv.2⟩ j jn rfl
        rcases side with s|s
        · exact h'.not_ge (id ▸ s.2)
        · exact s.1.not_ge (id ▸ h)
      · intro h
        by_contra! h'
        have id := no _ ⟨vv.1.trans h',h.trans_lt ww.2⟩ j jn rfl
        rcases side with s|s
        · exact h'.not_ge (id ▸ s.1)
        · exact s.2.not_ge (id ▸ h)
    simp [H]
  refine ⟨d,dp,?_,?_⟩
  · intro s hs
    exact same ⟨by linarith [hs.1],hs.2⟩ ⟨by linarith,by linarith⟩ (Or.inl ⟨hs.1,le_rfl⟩)
  · intro s hs
    exact same ⟨hs.1,by linarith [hs.2]⟩ ⟨by linarith,by linarith⟩ (Or.inr ⟨hs.2,by linarith⟩)

open scoped Classical in
/-- Turn a word into a real-time film by reading it at the number of clock ticks elapsed. -/
def playbackLine (T : ℝ) (p : GridWord × Epochs) : Film :=
  ⟨fun t=>p.1 (ticks T t p.2),fun t=>by
    obtain ⟨d,dp,R,L⟩:=countLocallyStep T t p.2
    exact ⟨⟨t+d,by linarith,fun s lo hi=>congrArg (fun q : ℕ=>p.1 q) (R s ⟨lo,hi⟩)⟩,
      t-d,by linarith,p.1 (ticks T (t-d/2) p.2),fun s lo hi=>
        congrArg (fun q : ℕ=>p.1 q) (L s ⟨lo,hi⟩)⟩⟩

open scoped Classical in
theorem playbackLine_measurable (T : ℝ) : Measurable (playbackLine T) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact index_meas (g:=fun (j : ℕ) (p : GridWord×Epochs)=>p.1 j)
    ((A62U12.Ideal.ticks_meas T t).comp measurable_snd)
    (fun j=>(measurable_pi_apply (j:ℤ)).comp measurable_fst)

open scoped Classical in
theorem sorted_epochAt {T : ℝ} {ω : Epochs} (g : strictEpochs T ω) (j : Fin ω.1) :
    epochAt T ω ((j.val+1:ℕ):ℤ)=sortedTick T ω g j := by
  have p : 0<((j.val+1:ℕ):ℤ) := by positivity
  have b : ((j.val+1:ℕ):ℤ)≤ω.1 := by exact_mod_cast j.isLt
  unfold epochAt
  rw [dite_eq_left ⟨g,p,b⟩]
  congr 1

open scoped Classical in
theorem predecessor_clock_left {T : ℝ} {ω : Epochs} (g : strictEpochs T ω) (j : Fin ω.1) :
    ∃ v<sortedTick T ω g j,∀ s∈Ioo v (sortedTick T ω g j),ticks T s ω=j.val := by
  let t := sortedTick T ω g j
  by_cases h : j.val=0
  · refine ⟨0,(sortedTick_inside T ω g j).1,?_⟩
    intro s hs
    have up : ticks T s ω<j.val+1 := by
      by_contra! q
      exact hs.2.not_ge ((ticks_sorted_threshold T s ω g j).mpr q)
    omega
  · let pre : Fin ω.1 := ⟨j.val-1,by have v:=j.isLt;omega⟩
    refine ⟨sortedTick T ω g pre,(sortedTick_increasing T ω g) (by
      change j.val-1<j.val;omega),?_⟩
    intro s hs
    have lo := (ticks_sorted_threshold T s ω g pre).mp hs.1.le
    have up : ticks T s ω<j.val+1 := by
      by_contra! q
      exact hs.2.not_ge ((ticks_sorted_threshold T s ω g j).mpr q)
    change j.val-1+1≤ticks T s ω at lo
    omega

open scoped Classical in
theorem literal_jump_at_rank {T : ℝ} {ω : Epochs} (g : strictEpochs T ω)
    (x : GridWord) (j : Fin ω.1) :
    changes x ((j.val+1:ℕ):ℤ) →
    Jump (playbackLine T (x,ω)) (x j.val) (x (j.val+1:ℕ)) (sortedTick T ω g j) := by
  intro ne
  have zo : (((j.val+1:ℕ):ℤ)-1)=(j.val:ℤ) := by push_cast;ring
  have dif : x (j.val:ℤ)≠x (((j.val+1:ℕ):ℤ)) := by simpa only [changes,zo] using ne
  obtain ⟨v,hv,e⟩:=predecessor_clock_left g j
  refine ⟨dif,?_ ,v,hv,?_⟩
  · change x (ticks T (sortedTick T ω g j) ω)=x (j.val+1:ℕ)
    rw [ticks_at_sorted]
  · intro s vs st
    change x (ticks T s ω)=x (j.val:ℤ)
    rw [e s ⟨vs,st⟩]

open scoped Classical in
theorem literal_jump_rank_exists {T : ℝ} {ω : Epochs} (g : strictEpochs T ω)
    (x : GridWord) {t : ℝ} {u v : Bool} (jump : Jump (playbackLine T (x, ω)) u v t) :
    ∃ j : Fin ω.1, sortedTick T ω g j=t ∧ changes x ((j.val+1:ℕ):ℤ) := by
  have atEpoch : ∃ j : Fin ω.1,epochTime T ω j=t := by
    by_contra! hn
    let F := Set.range (epochTime T ω)
    have cl : IsClosed F := (Set.finite_range _).isClosed
    obtain ⟨d,dp,D⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds
      (show t∈Fᶜ from fun ⟨j,e⟩=>hn j e))
    obtain ⟨ne,right,l,lt,pre⟩:=jump
    let s := (max l (t-d)+t)/2
    have q : max l (t-d)<t := max_lt lt (by linarith)
    have lo : max l (t-d)<s := by dsimp [s];linarith
    have hi : s<t := by dsimp [s];linarith
    have bits : ticks T s ω=ticks T t ω := by
      unfold ticks
      apply Finset.sum_congr rfl
      intro j hj
      have e : T*(ω.2 j:ℝ)≤s ↔ T*(ω.2 j:ℝ)≤t := by
        refine ⟨fun p=>p.trans hi.le,?_⟩
        intro p
        by_contra! np
        have mb : T*(ω.2 j:ℝ)∈Metric.ball t d := by
          rw [Metric.mem_ball,Real.dist_eq,abs_lt]
          exact ⟨by linarith [(le_max_right l (t-d)).trans_lt lo,np],by linarith⟩
        exact D mb ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
      simp [e]
    apply ne
    exact (pre s ((le_max_left l (t-d)).trans_lt lo) hi).symm.trans
      ((congrArg (fun q : ℕ=>x q) bits).trans right)
  obtain ⟨k,eq⟩:=atEpoch
  have mem : t∈epochSet T ω :=
    Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq⟩
  rw [←Finset.image_orderEmbOfFin_univ _ (epoch_card T ω g)] at mem
  obtain ⟨j,_,je⟩:=Finset.mem_image.mp mem
  change sortedTick T ω g j=t at je
  refine ⟨j,je,?_⟩
  obtain ⟨l,lt,e⟩:=predecessor_clock_left g j
  obtain ⟨ne,right,a,at',pre⟩:=jump
  let s := (max a l+t)/2
  have jl : l<t := je ▸ lt
  have q : max a l<t := max_lt at' jl
  have sl : max a l<s := by dsimp [s];linarith
  have st : s<t := by dsimp [s];linarith
  have e' := e s ⟨(le_max_right ..).trans_lt sl,je.symm ▸ st⟩
  have left := pre s ((le_max_left a l).trans_lt sl) st
  change x (ticks T s ω)=u at left
  rw [e'] at left
  change x (ticks T t ω)=v at right
  rw [←je,ticks_at_sorted] at right
  have right' : x ((j.val:ℤ)+1)=v := by
    simpa only [Nat.cast_add,Nat.cast_one] using right
  unfold changes
  push_cast
  simpa only [add_sub_cancel_right,left,right'] using ne

end
end U12B213
