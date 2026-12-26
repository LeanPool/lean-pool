/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.WholeTransfer

/-! The proper-complete-visit premise of the original target means
every actual oriented unit-window crossing has a finite consecutive
packet. Deterministic window exhaustion then keeps the whole true
crossing count at gate univ. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory U12B206 U12B209 U12B176
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- A sequence of consecutive genuine jump times has the specified left and right margins around
`t`. -/
def completedAt (f : Film) (l r : ℕ) (t : ℝ) : Prop :=
  ∃ v : Fin (l+r+1)→ℝ, v ⟨l,by omega⟩=t ∧
    (∀ i,∃ x e,Jump f x e (v i)) ∧
    (∀ i : Fin (l+r),v i.castSucc<v i.succ ∧
      ∀ s∈Ioo (v i.castSucc) (v i.succ),∀ x e,¬Jump f x e s)

open scoped Classical in
/-- Every false-to-true jump in the unit window belongs to a complete packet of consecutive
jumps. -/
def properPackets (f : Film) (l r : ℕ) : Prop :=
  ∀ t∈upJumps f 0 1,completedAt f l r t

open scoped Classical in
theorem completed_capture (f : Film) (l r : ℕ) {t : ℝ}
    (tJ : t ∈ upJumps f 0 1) (done : completedAt f l r t) :
    ∀ᶠ m in atTop,∃ i∈physicalCenters (boxLo m) (boxHi m) l r f,
      physicalAt (boxLo m) (boxHi m) i f=t := by
  obtain ⟨v,cv,jump,next⟩:=done
  let A := Finset.univ.sup' (Finset.univ_nonempty (α:=Fin (l+r+1))) (fun i=>|v i|)
  obtain ⟨m,h⟩:=exists_nat_gt A
  refine eventually_atTop.mpr ⟨m,fun n hn=>?_⟩
  have le : (m:ℝ)≤n := by exact_mod_cast hn
  have H (i : Fin (l+r+1)) : v i∈trueTicks f (boxLo n) (boxHi n) := by
    have vv : |v i|≤A := Finset.le_sup' (fun i=>|v i|) (Finset.mem_univ i)
    rw [true_ticks_mem]
    refine ⟨⟨?_,?_⟩,jump i⟩
    · simp only [boxLo,Int.cast_neg,Int.cast_natCast]
      have a := (abs_le.mp vv).1
      linarith
    · simp only [boxHi,Int.cast_add,Int.cast_natCast,Int.cast_one]
      have a := (abs_le.mp vv).2
      linarith
  obtain ⟨b,bb,e⟩:=actual_complete_segment_captured f (boxLo n) (boxHi n) v H
    (fun i=>(next i).1) (fun i=>(next i).2)
  let i := b+l
  have inN : i<physicalN (boxLo n) (boxHi n) f := by dsimp [i];omega
  have et : physicalAt (boxLo n) (boxHi n) i f=t := (e ⟨l,by omega⟩).trans cv
  have aft : physicalAfter (boxLo n) (boxHi n) i f=true := by
    simp only [physicalAfter,inN,ite_true,et]
    exact tJ.2.2.1
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inN,by dsimp [i];omega,
    by dsimp [i];omega,et.symm ▸ tJ.1,aft⟩,et⟩

open scoped Classical in
theorem proper_unselected_count (f : Film) (l r : ℕ) (proper : properPackets f l r) :
    fullNativeMarks l r Set.univ f=trueCount f := by
  let J := upJumps f 0 1
  have fin : J.Finite := upJumps_finite f 0 1
  have all := (eventually_all_finite fin).mpr (fun t ht=>completed_capture f l r ht (proper t ht))
  obtain ⟨m,hm⟩:=all.exists
  let U := physicalCenters (boxLo m) (boxHi m) l r f
  have H (t : J) := hm t t.property
  let g (t : J) : U := ⟨Classical.choose (H t),(Classical.choose_spec (H t)).1⟩
  have in' : Function.Injective g := by
    intro t s e
    have h : Classical.choose (H t)=Classical.choose (H s) := congrArg Subtype.val e
    apply Subtype.ext
    rw [←(Classical.choose_spec (H t)).2,←(Classical.choose_spec (H s)).2,h]
  let := fin.fintype
  have ge := Fintype.card_le_of_injective g in'
  have jN : Fintype.card J=J.ncard :=
    (Set.ncard_eq_toFinset_card _ fin |>.trans (Set.Finite.card_toFinset _)).symm
  rw [jN,Fintype.card_coe] at ge
  have c : trueCount f≤nativeMarks (boxLo m) (boxHi m) l r Set.univ f := by
    simpa only [nativeMarks,trueCount,Set.mem_univ,ite_true,Finset.sum_const,nsmul_eq_mul,mul_one]
      using (show (J.ncard:ℝ)≤(U.card:ℝ) by exact_mod_cast ge)
  exact le_antisymm (fullNativeMarks_bounds l r Set.univ f).2
    (c.trans (box_mark_le_full l r Set.univ f m))

open scoped Classical in
theorem proper_unselected_mean (P : Measure Film) (l r : ℕ)
    (proper : ∀ᵐ f ∂P, properPackets f l r) :
    wholeMean P l r Set.univ=∫ f,trueCount f ∂P :=
  integral_congr_ae (proper.mono (fun f p=>proper_unselected_count f l r p))

end
end U12B216
