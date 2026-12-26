/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B209.Chronology

/-! Exact finite physical-window center anchors and their observed grid
counterparts. The first left and right neighbors are taken by ordinal
chronology, not by an oracle supplying hidden jump times. -/

@[expose] public section
namespace U12B209
open Set Filter MeasureTheory U12B206 U12B176 A62U12.Path
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- The central A-to-B mark is in the half-open unit interval.
Neighbors counted to its left and right all lie in the enclosing
physical window. This includes the full original 4k-1 visit block
when l=2k-1 and r=2k. -/
def physicalCenters (a b : ℤ) (l r : ℕ) (f : Film) : Finset ℕ :=
  (Finset.range (physicalN a b f)).filter fun i=>
    l ≤ i ∧ i+r < physicalN a b f ∧ physicalAt a b i f∈Ioc 0 1 ∧ physicalAfter a b i f=true

open scoped Classical in
/-- Scanned true-entry centers in the unit window that leave enough observed jumps on both
sides. -/
def gridCenters (n : ℕ) (a b : ℤ) (l r : ℕ) (f : Film) : Finset ℕ :=
  (Finset.range (scanN n a b f)).filter fun i=>
    l ≤ i ∧ i+r < scanN n a b f ∧
      scanRank n a b i f∈Finset.Ioc (aligned n 0) (aligned n 1) ∧
      scanAfter n a b i f=true

open scoped Classical in
/-- Actual jump times in the block with the requested left and right margins around a center. -/
def physicalBlock (a b : ℤ) (l r i : ℕ) (f : Film) (j : Fin (l + r + 1)) : ℝ :=
  physicalAt a b (i-l+j.val) f

open scoped Classical in
/-- Integer grid ranks in the scanned block with the requested margins around a center. -/
def gridBlock (n : ℕ) (a b : ℤ) (l r i : ℕ) (f : Film) (j : Fin (l + r + 1)) : ℤ :=
  scanRank n a b (i-l+j.val) f

open scoped Classical in
theorem center_ordinals_eventually (f : Film) (a b : ℤ) (l r : ℕ) :
    ∀ᶠ n in atTop,gridCenters n a b l r f=physicalCenters a b l r f := by
  let R := Finset.range (physicalN a b f)
  have ee (i : ℕ) (_ : i∈R) :
      ∀ᶠ n in atTop,scanRank n a b i f=gridIndex n (physicalAt a b i f) ∧
        scanAfter n a b i f=physicalAfter a b i f := (chron_rank a b i f).and (chron_after a b i f)
  filter_upwards [chron_count a b f,(eventually_all_finite R.finite_toSet).mpr ee] with n hn E
  ext i
  simp only [physicalCenters,gridCenters,Finset.mem_filter,hn]
  by_cases hi : i∈R
  · rw [(E i hi).1,(E i hi).2,rank_inside_aligned]
    norm_num
  · simp [R,Finset.mem_range] at hi
    simp [Finset.mem_range,hi]

open scoped Classical in
theorem blocks_scan_exactly (f : Film) (a b : ℤ) (l r i : ℕ) :
    ∀ᶠ n in atTop,∀ j : Fin (l+r+1), gridBlock n a b l r i f j=gridIndex n (physicalBlock a b l r i
      f j) :=
  Filter.eventually_all.mpr fun j=>chron_rank a b (i-l+j.val) f

open scoped Classical in
theorem centers_block_inside (f : Film) (a b : ℤ) (l r : ℕ) {i : ℕ}
    (hi : i ∈ physicalCenters a b l r f) (j : Fin (l + r + 1)) :
    physicalBlock a b l r i f j∈Ioc (a:ℝ) (b:ℝ) := by
  have v := (Finset.mem_filter.mp hi).2
  have g : i-l+j.val<physicalN a b f := by have h:=j.isLt;have h' := v.2.1;omega
  exact ((true_ticks_mem f a b _).mp (physical_sorted_mem g)).1

open scoped Classical in
theorem physical_center_up (f : Film) (a b : ℤ) (l r : ℕ) {i : ℕ}
    (hi : i ∈ physicalCenters a b l r f) : physicalAt a b i f∈upJumps f 0 1 := by
  obtain ⟨ir,_,_,h,ht⟩:=Finset.mem_filter.mp hi
  have il := Finset.mem_range.mp ir
  have hv : f.val (physicalAt a b i f)=true := by
    simpa only [physicalAfter,il,ite_true] using ht
  obtain ⟨_,x,e,j⟩ := (true_ticks_mem f a b _).mp (physical_sorted_mem il)
  have q : e=true := j.2.1.symm.trans hv
  subst e
  have xe : x=false := by cases x <;> simp_all [Jump]
  exact ⟨h,xe ▸ j⟩

open scoped Classical in
theorem scan_center_in_cell (f : Film) (n : ℕ) (a b : ℤ) (l r : ℕ) {i : ℕ}
    (hi : i ∈ gridCenters n a b l r f) :
    ∃ t∈upJumps f 0 1,t∈Ioc
      (gridTime n (scanRank n a b i f-1)) (gridTime n (scanRank n a b i f)) := by
  obtain ⟨ir,_,_,hr,htr⟩ := Finset.mem_filter.mp hi
  have il := Finset.mem_range.mp ir
  let j := scanRank n a b i f
  have mem : j∈scannedTicks f n a b := by
    unfold j scanRank
    rw [List.getD_eq_getElem _ _ il,←Finset.mem_sort (r:=fun s t : ℤ=>s≤t)]
    exact List.getElem_mem il
  have flip := (Finset.mem_filter.mp mem).2
  have after : sample (mesh n) f j=true := by
    simpa only [scanAfter,il,ite_true,j] using htr
  have before : sample (mesh n) f (j-1)=false := by
    cases h : sample (mesh n) f (j-1)
    · rfl
    · exact (flip (h.trans after.symm)).elim
  have dif : f.val (gridTime n j)≠f.val (gridTime n (j-1)) := by
    change sample (mesh n) f j≠sample (mesh n) f (j-1)
    simp [after,before]
  obtain ⟨t,ht,hj⟩:=first_change_Ioc (gridTime_strict n (show j-1<j by omega)) dif
  change Jump f (sample (mesh n) f (j-1)) (sample (mesh n) f j) t at hj
  have hl : t∈Ioc ((0:ℤ):ℝ) ((1:ℤ):ℝ) := window_contains_cell hr ht
  exact ⟨t,⟨by norm_num at hl ⊢;exact hl,by simpa only [←before,←after] using hj⟩,ht⟩

open scoped Classical in
theorem distinct_scanned_ordinals (f : Film) (n : ℕ) (a b : ℤ) {i j : ℕ}
    (hi : i < scanN n a b f) (hj : j < scanN n a b f)
    (e : scanRank n a b i f = scanRank n a b j f) : i=j := by
  by_contra h
  have N := Finset.sort_nodup (scannedTicks f n a b) (fun s t : ℤ=>s≤t)
  have q : (scannedSort f n a b)[i]=(scannedSort f n a b)[j] := by
    rwa [scanRank,scanRank,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at e
  exact h (List.Nodup.getElem_inj_iff N |>.mp q)

open scoped Classical in
theorem gridCenters_card_bound (f : Film) (n : ℕ) (a b : ℤ) (l r : ℕ) :
    (gridCenters n a b l r f).card≤(upJumps f 0 1).ncard := by
  let E := gridCenters n a b l r f
  let J := upJumps f 0 1
  have H (i : E) := scan_center_in_cell f n a b l r i.property
  let k (i : E) : J := ⟨Classical.choose (H i),(Classical.choose_spec (H i)).1⟩
  have inj : Function.Injective k := by
    intro i j h
    have ei := (Classical.choose_spec (H i)).2
    have ej := (Classical.choose_spec (H j)).2
    have x : Classical.choose (H i)=Classical.choose (H j) := congrArg Subtype.val h
    rw [←x] at ej
    apply Subtype.ext
    apply distinct_scanned_ordinals f n a b
      (Finset.mem_range.mp (Finset.mem_filter.mp i.property).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp j.property).1)
    exact (gridIndex_at_cell ei).symm.trans (gridIndex_at_cell ej)
  let := (upJumps_finite f 0 1).fintype
  have L := Fintype.card_le_of_injective k inj
  have Hc : Fintype.card J=J.ncard :=
    (Set.ncard_eq_toFinset_card _ (upJumps_finite f 0 1) |>.trans (Set.Finite.card_toFinset _)).symm
  rw [Hc,Fintype.card_coe] at L
  exact L

open scoped Classical in
theorem physicalCenters_card_bound (f : Film) (a b : ℤ) (l r : ℕ) :
    (physicalCenters a b l r f).card≤(upJumps f 0 1).ncard := by
  obtain ⟨n,eq⟩:=(center_ordinals_eventually f a b l r).exists
  rw [←eq]
  exact gridCenters_card_bound f n a b l r

end
end U12B209
