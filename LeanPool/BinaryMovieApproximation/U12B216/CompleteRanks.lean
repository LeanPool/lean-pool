/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.GridCompletion
public import LeanPool.BinaryMovieApproximation.U12B213.LiteralFilm

/-! A qualified grid ingress at a physically central clock rank is
a genuinely complete observed packet when there are enough exterior
actual clock ranks. This is a literal order/count argument. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory U12B206 U12B209 U12B213 U12B136
open A62U12.Ideal (Epochs epochLaw ticks ticks_end index_meas)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem translated_changes (x : GridWord) (j i : ℤ) :
    changes (translate j x) i ↔ changes x (i+j) := by
  unfold changes translate
  rw [show i-1+j=i+j-1 by omega]

open scoped Classical in
theorem shifted_window_card (x : GridWord) (j a b : ℤ) :
    (Windowed (translate j x) a b).card=(Windowed x (a+j) (b+j)).card := by
  let p (i : ℤ) := i+j
  have hi : Function.Injective p := fun _ _ h=>add_right_cancel h
  have e : (Windowed (translate j x) a b).image p=Windowed x (a+j) (b+j) := by
    ext i
    simp only [Finset.mem_image,Windowed,Finset.mem_Ioc,Finset.mem_filter]
    constructor
    · rintro ⟨k,⟨⟨ka,kb⟩,f⟩,rfl⟩
      exact ⟨⟨by dsimp [p];omega,by dsimp [p];omega⟩,(translated_changes x j k).mp f⟩
    · rintro ⟨⟨lo,up⟩,f⟩
      refine ⟨i-j,⟨⟨by omega,by omega⟩,?_⟩,by simp [p]⟩
      exact (translated_changes x j (i-j)).mpr (by simpa using f)
  rw [←e,Finset.card_image_of_injective _ hi]

open scoped Classical in
theorem center_flip_singleton (x : GridWord) (j : ℤ) (f : changes x j) :
    Windowed x (j-1) j={j} := by
  ext i
  simp only [Windowed,Finset.mem_Ioc,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩,_⟩
    omega
  · intro e
    subst i
    exact ⟨⟨by omega,le_rfl⟩,f⟩

open scoped Classical in
theorem full_stream_length_valid (x : GridWord) (ω : Epochs) (i : ℕ)
    (il : i < (flips x ω.1).length) :
    rankAt (flips x ω.1) i∈Finset.Ioc 0 (ω.1:ℤ) := by
  rw [rankAt,List.getD_eq_getElem _ _ il]
  exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.getElem_mem il))).1

open scoped Classical in
/-- The native completed packet center at literal clock rank j. -/
theorem complete_epoch_rank (x : GridWord) (ω : Epochs) (T s u : ℝ) (strict : strictEpochs T ω)
    {l r K : ℕ} {j : ℤ} (left : (K : ℤ) < j) (right : j + K ≤ (ω.1 : ℤ))
    (inwin : epochAt T ω j ∈ Ioc s u) (qual : translate j x ∈ completeNear K l r) :
    ∃ i∈kept x (flips x ω.1) l r T Set.univ ω (timeCut T s u ω),rankAt (flips x ω.1) i=j := by
  let N : ℤ := ω.1
  let L := (Windowed x 0 (j-1)).sort (fun i j : ℤ=>i≤j)
  let R := (Windowed x j N).sort (fun i j : ℤ=>i≤j)
  have j0 : 0<j := by omega
  have jN : j≤N := by dsimp [N];omega
  have clr : x (j-1)=false ∧ x j=true := by
    have q := qual.1
    change x (-1+j)=false ∧ x (0+j)=true at q
    rw [zero_add,show -1+j=j-1 by omega] at q
    exact q
  have ff : changes x j := by unfold changes; rw [clr.1,clr.2]; decide
  have eq : flips x ω.1=L++([j]++R) := by
    have h := flip_chunks x (show (0:ℤ)≤j-1 by omega) (show j-1≤N by omega)
    rw [flip_chunks x (show j-1≤j by omega) jN,center_flip_singleton x j ff,
        Finset.sort_singleton] at h
    exact h
  have cl : l≤L.length := by
    have D := qual.2.1
    rw [shifted_window_card] at D
    simp only [L,Finset.length_sort]
    exact D.trans (Finset.card_le_card (windowed_sub (by omega) (by omega)))
  have cr : r≤R.length := by
    have D := qual.2.2
    rw [shifted_window_card] at D
    simp only [R,Finset.length_sort]
    exact D.trans (Finset.card_le_card (windowed_sub (by omega) (by dsimp [N];omega)))
  have loc : rankAt (flips x ω.1) L.length=j := by
    unfold rankAt
    rw [eq,List.getD_append_right L ([j]++R) 0 _ le_rfl,Nat.sub_self]
    rfl
  have sz : L.length+r<(flips x ω.1).length := by
    simp only [eq,List.length_append,List.length_cons,List.length_nil,zero_add]
    omega
  refine ⟨L.length,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ⟨cl,sz,loc.symm ▸ clr.2,?_⟩,?_⟩,loc⟩
  · refine ⟨fun k=>?_ ,mem_univ _⟩
    have ix : L.length-l+k.val<(flips x ω.1).length := by have v:=k.isLt;omega
    have p := Finset.mem_Ioc.mp (full_stream_length_valid x ω _ ix)
    exact ⟨strict,p.1,p.2⟩
  · change epochAt T ω (rankAt (flips x ω.1) L.length)∈Ioc s u
    rw [loc]
    exact inwin

open scoped Classical in
/-- Integer rank interval between the clock counts at the two time boundaries. -/
def timedRanks (T s u : ℝ) (ω : Epochs) : Finset ℤ :=
  Finset.Ioc (ticks T s ω:ℤ) (ticks T u ω:ℤ)

open scoped Classical in
/-- Clock ranks in the window at which the word presents a sufficiently complete local ingress. -/
def pickedRanks (K l r : ℕ) (T s u : ℝ) (x : GridWord) (ω : Epochs) : Finset ℤ :=
  (timedRanks T s u ω).filter (fun j=>translate j x∈completeNear K l r)

open scoped Classical in
theorem timedRanks_count (T s u : ℝ) (ω : Epochs) :
    (timedRanks T s u ω).card=ticks T u ω-ticks T s ω := by
  simp only [timedRanks,Int.card_Ioc]
  omega

open scoped Classical in
theorem enough_central_neighbors (T s u : ℝ) (ω : Epochs) (K : ℕ)
    (lo : K ≤ ticks T s ω) (hi : K ≤ ω.1 - ticks T u ω) {j : ℤ} (jT : j ∈ timedRanks T s u ω) :
    (K:ℤ)<j ∧ j+(K:ℤ)≤ω.1 := by
  have mm := Finset.mem_Ioc.mp jT
  have hm : ticks T u ω≤ω.1 := A62U12.Ideal.ticks_le _ _ _
  omega

open scoped Classical in
theorem completeCount_lower_pathwise (T s u : ℝ) (K l r : ℕ) (x : GridWord) (ω : Epochs)
    (strict : strictEpochs T ω) (lo : K ≤ ticks T s ω) (hi : K ≤ ω.1 - ticks T u ω) :
    (pickedRanks K l r T s u x ω).card≤fullTimed T s u l r Set.univ (x,ω) := by
  let U := pickedRanks K l r T s u x ω
  let V := kept x (flips x ω.1) l r T Set.univ ω (timeCut T s u ω)
  have reach (j : U) : ∃ i∈V,rankAt (flips x ω.1) i=j.val := by
    obtain ⟨m,t⟩:=Finset.mem_filter.mp j.property
    obtain ⟨lq,rq⟩:=enough_central_neighbors T s u ω K lo hi m
    have lp : 0<j.val := by omega
    have rp : j.val≤ω.1 := by omega
    have v := Finset.mem_Ioc.mp m
    have em : epochAt T ω j.val∈Ioc s u :=
      ⟨lt_of_not_ge (fun h=>v.1.not_ge ((epochAt_threshold strict lp rp s).mp h)),
       (epochAt_threshold strict lp rp u).mpr v.2⟩
    exact complete_epoch_rank x ω T s u strict lq rq em t
  let send (j : U) : V := ⟨Classical.choose (reach j),(Classical.choose_spec (reach j)).1⟩
  have ss : Function.Injective send := by
    intro a b e
    have h : Classical.choose (reach a)=Classical.choose (reach b) := congrArg Subtype.val e
    apply Subtype.ext
    rw [←(Classical.choose_spec (reach a)).2,←(Classical.choose_spec (reach b)).2,h]
  have card := Fintype.card_le_of_injective send ss
  simp only [Fintype.card_coe] at card
  change ((U.card:ℝ)) ≤ (V.card:ℝ)
  exact_mod_cast card

end
end U12B216
