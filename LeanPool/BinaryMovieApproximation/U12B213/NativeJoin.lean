/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.SwapLimit

/-! Exact identification of the CP51 already measured grid-anchored
packet count with the clipped algorithm on the same independent grid
and literal epochs. Only true observed flips are used. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B143 U12B176
open A62U12.Ideal (Epochs epochLaw)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Number of grid ranks between the aligned endpoints of an integer box. -/
def boxRanksN (n : ℕ) (a b : ℤ) : ℕ := (aligned n b-aligned n a).toNat

open scoped Classical in
theorem boxRanksN_coe (n : ℕ) {a b : ℤ} (ab : a ≤ b) :
    (boxRanksN n a b:ℤ)=aligned n b-aligned n a := by
  unfold boxRanksN
  rw [Int.toNat_of_nonneg]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ab (by positivity))

open scoped Classical in
theorem gridTime_sub_anchor (n : ℕ) (a j : ℤ) :
    gridTime n (j-aligned n a)=gridTime n j-(a:ℝ) := by
  rw [←aligned_time n a]
  simp only [gridTime,Int.cast_sub,sub_mul]

open scoped Classical in
theorem boxRanksN_time (n : ℕ) {a b : ℤ} (ab : a ≤ b) :
    (boxRanksN n a b:ℝ)*mesh n=(b:ℝ)-(a:ℝ) := by
  change gridTime n (boxRanksN n a b:ℤ)=_
  rw [boxRanksN_coe n ab,gridTime_sub_anchor,aligned_time]

open scoped Classical in
theorem shifted_changes (n : ℕ) (a : ℤ) (f : Film) (j : ℤ) :
    changes (shiftedTape n a f) (j-aligned n a) ↔ changes (sample (mesh n) f) j := by
  unfold changes shiftedTape
  rw [show j-aligned n a-1+aligned n a=j-1 by omega,sub_add_cancel]

open scoped Classical in
theorem boxed_sorted_eq (n : ℕ) {a b : ℤ} (ab : a ≤ b) (f : Film) :
    (scannedSort f n a b).map (fun j=>j-aligned n a)=
      flips (shiftedTape n a f) (boxRanksN n a b) := by
  let p (j : ℤ) := j-aligned n a
  let L := (scannedSort f n a b).map p
  have eq : L.toFinset=Windowed (shiftedTape n a f) 0 (boxRanksN n a b) := by
    ext j
    rw [List.mem_toFinset]
    simp only [L,List.mem_map,scannedSort,Finset.mem_sort,scannedTicks,Windowed,Finset.mem_filter,
      boxRanksN_coe n ab,Finset.mem_Ioc]
    constructor
    · rintro ⟨i,⟨⟨lo,hi⟩,f'⟩,rfl⟩
      exact ⟨⟨by dsimp [p];omega,by dsimp [p];omega⟩,(shifted_changes n a f i).mpr f'⟩
    · rintro ⟨⟨lo,hi⟩,f'⟩
      let k := j+aligned n a
      have eq : p k=j := by simp [p,k]
      refine ⟨k,⟨⟨by dsimp [k];omega,by dsimp [k];omega⟩,?_⟩,eq⟩
      apply (shifted_changes n a f k).mp
      rwa [show k-aligned n a=j from eq]
  have pn : Function.Injective p := fun i j h=>by dsimp [p] at h;omega
  have nd : L.Nodup := (Finset.sort_nodup _ _).map pn
  have pw : L.Pairwise (·≤·) :=
    (Finset.pairwise_sort _ _).map _ (fun _ _ h=>sub_le_sub_right h _)
  have s := (List.toFinset_sort (r:=fun i j : ℤ=>i≤j) nd).mpr pw
  rw [eq] at s
  exact s.symm

open scoped Classical in
theorem cutoff_coordinates (n : ℕ) (a j : ℤ) :
    gridCut (mesh n) (-(a:ℝ)) (1-(a:ℝ)) (j-aligned n a) ↔
      j∈Finset.Ioc (aligned n 0) (aligned n 1) := by
  change gridTime n (j-aligned n a)∈Ioc (-(a:ℝ)) (1-(a:ℝ))↔_
  rw [gridTime_sub_anchor]
  simp only [Set.mem_Ioc,Finset.mem_Ioc]
  have g0 := gridTime_strict n
  rw [←g0.lt_iff_lt,←g0.le_iff_le,aligned_time,aligned_time,Int.cast_zero,Int.cast_one]
  constructor <;> rintro ⟨lo,hi⟩ <;> exact ⟨by linarith,by linarith⟩

open scoped Classical in
theorem cap_before_clockEnd (x : GridWord) (m l r : ℕ) (T : ℝ)
    (G : Set (Fin (l + r) → ℝ)) (ω : Epochs) (cut : ℤ → Prop) :
    packets x (flips x m) l r T G ω cut=
    packets x (flips x (min m ω.1)) l r T G ω cut := by
  rcases le_total m ω.1 with hm|hm
  · rw [min_eq_left hm]
  rw [min_eq_right hm]
  let L := flips x ω.1
  let R := (Windowed x ω.1 m).sort (fun a b : ℤ=>a≤b)
  have eq : flips x m=L++R := flip_chunks x (Int.natCast_nonneg _) (by exact_mod_cast hm)
  rw [eq]
  unfold packets
  apply congrArg (fun w : Finset ℕ=>(w.card:ℝ))
  apply Finset.Subset.antisymm _ (keeps_old_prefix ..)
  intro i hi
  obtain ⟨il,⟨lc,rc,col,gate⟩,mark⟩:=Finset.mem_filter.mp hi
  have e : rankBlock (L++R) l r i (Fin.last (l+r))=rankAt (L++R) (i+r) := by
    unfold rankBlock
    congr 1
    simp only [Fin.val_last]
    omega
  have rankB := (gate.1 (Fin.last (l+r))).2.2
  rw [e] at rankB
  have inL : i+r<L.length := by
    by_contra! bad
    have M : i+r-L.length<R.length := by rw [List.length_append] at rc;omega
    have z := List.getD_append_right L R 0 (i+r) bad
    rw [List.getD_eq_getElem _ _ M] at z
    have g : R[i+r-L.length]∈Windowed x ω.1 m :=
      (Finset.mem_sort _).mp (List.getElem_mem M)
    have outside := (Finset.mem_Ioc.mp (Finset.mem_filter.mp g).1).1
    change (L++R).getD (i+r) 0≤ω.1 at rankB
    rw [z] at rankB
    exact outside.not_ge rankB
  have ci : i<L.length := by omega
  have er : rankAt (L++R) i=rankAt L i := List.getD_append _ _ _ _ ci
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ci,
    ⟨lc,inL,er ▸ col,(validOldBlock lc inL) ▸ gate⟩,er ▸ mark⟩

open scoped Classical in
theorem boxedGrid_is_CP51 (n : ℕ) {a b : ℤ} (ab : a ≤ b) (l r : ℕ)
    (G : Set (Fin (l + r) → ℝ)) (p : Film × Epochs) :
    boxedGrid (mesh n) ((b:ℝ)-(a:ℝ)) (-(a:ℝ)) (1-(a:ℝ))
      (boxRanksN n a b) l r G (shiftedTape n a p.1,p.2)=realizedMarks n a b l r G p := by
  let L := scannedSort p.1 n a b
  let S := flips (shiftedTape n a p.1) (boxRanksN n a b)
  have eq : S=L.map (fun j=>j-aligned n a) := (boxed_sorted_eq n ab p.1).symm
  have len : S.length=scanN n a b p.1 := by rw [eq,List.length_map];rfl
  have idx (i : ℕ) (i0 : i<scanN n a b p.1) :
      rankAt S i=scanRank n a b i p.1-aligned n a := by
    unfold rankAt scanRank
    have j0 : i<L.length := i0
    rw [eq, List.getD_eq_getElem _ _ (by simpa using j0), List.getElem_map,
      List.getD_eq_getElem _ _ i0]
    rfl
  unfold boxedGrid
  rw [←cap_before_clockEnd (shiftedTape n a p.1) (boxRanksN n a b)]
  unfold packets realizedMarks gridCenters kept
  simp only [Finset.sum_filter, Finset.card_filter, Nat.cast_sum]
  rw [show (flips (shiftedTape n a p.1) (boxRanksN n a b)).length=scanN n a b p.1 from len]
  apply Finset.sum_congr rfl
  intro i hi
  have ib := Finset.mem_range.mp hi
  have qside :
      (packetClaim (shiftedTape n a p.1) S l r ((b:ℝ)-(a:ℝ)) G p.2 i ∧
        gridCut (mesh n) (-(a:ℝ)) (1-(a:ℝ)) (rankAt S i)) ↔
      ((l ≤ i ∧ i+r < scanN n a b p.1 ∧
          scanRank n a b i p.1∈Finset.Ioc (aligned n 0) (aligned n 1) ∧
          scanAfter n a b i p.1=true) ∧
        p.2∈packetEvent ((b:ℝ)-(a:ℝ)) G (boxedRanks n a b l r i p.1)) := by
    have anc : shiftedTape n a p.1 (rankAt S i)=scanAfter n a b i p.1 := by
      rw [idx i ib,shiftedTape,sub_add_cancel,scanAfter,ite_eq_left ib]
    have cut := cutoff_coordinates n a (scanRank n a b i p.1)
    have block (li : l ≤ i) (ri : i+r<scanN n a b p.1) :
        rankBlock S l r i=boxedRanks n a b l r i p.1 := by
      funext j
      unfold rankBlock boxedRanks gridBlock
      apply idx
      have w := j.isLt
      omega
    unfold packetClaim
    constructor
    · rintro ⟨⟨li,ri,t,e⟩,c⟩
      rw [len] at ri
      exact ⟨⟨li,ri,cut.mp (idx i ib ▸ c),anc ▸ t⟩,block li ri ▸ e⟩
    · rintro ⟨⟨li,ri,c,t⟩,e⟩
      exact ⟨⟨li,len.symm ▸ ri,anc.symm ▸ t,(block li ri).symm ▸ e⟩,idx i ib ▸ cut.mpr c⟩
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  change (if packetClaim (shiftedTape n a p.1) S l r ((b:ℝ)-(a:ℝ)) G p.2 i ∧
        gridCut (mesh n) (-(a:ℝ)) (1-(a:ℝ)) (rankAt S i) then (1:ℝ) else 0)=
      (if l ≤ i ∧ i+r < scanN n a b p.1 ∧
          scanRank n a b i p.1∈Finset.Ioc (aligned n 0) (aligned n 1) ∧
          scanAfter n a b i p.1=true then
        (if p.2∈packetEvent ((b:ℝ)-(a:ℝ)) G (boxedRanks n a b l r i p.1) then (1:ℝ) else 0)
        else 0)
  simp only [qside]
  by_cases c : l ≤ i ∧ i+r < scanN n a b p.1 ∧
      scanRank n a b i p.1∈Finset.Ioc (aligned n 0) (aligned n 1) ∧ scanAfter n a b i p.1=true <;>
    by_cases e : p.2∈packetEvent ((b:ℝ)-(a:ℝ)) G (boxedRanks n a b l r i p.1) <;>
    simp [c,e]

open scoped Classical in
theorem shiftedTapeLaw (P : Measure Film) (st : lineStationary P) (n : ℕ) (a : ℤ) :
    P.map (shiftedTape n a)=P.map (sample (mesh n)) := by
  have eq : shiftedTape n a=translate (aligned n a) ∘ sample (mesh n) := rfl
  rw [eq,←Measure.map_map (grid_stationary_of_line P st
    (mesh n) _).measurable (sample_measurable _),
    (grid_stationary_of_line P st (mesh n) _).map_eq]

open scoped Classical in
theorem shiftedTape_measurable (n : ℕ) (a : ℤ) : Measurable (shiftedTape n a) :=
  Measurable.of_eval fun j=>(measurable_pi_apply (j+aligned n a)).comp (sample_measurable _)

end
end U12B213
