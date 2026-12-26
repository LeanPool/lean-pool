/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.TargetCompletion

/-! Whole count of actual centrings from their consecutive physical
packets. This compares the two observed ordinal charts pathwise. -/

@[expose] public section
namespace U12B220
open Set Filter MeasureTheory U12B206 U12B209 U12B176
open A62U12.Path
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Consecutive jump times around the given central jump, with the requested number of neighbors
on each side. -/
structure Packet (f : Film) (l r : ℕ) (t : ℝ) where
  /-- Chronologically ordered actual jump times of this packet. -/
  time : Fin (l+r+1)→ℝ
  center : time ⟨l,by omega⟩=t
  realJump : ∀ j,∃ x e,Jump f x e (time j)
  consecutive : ∀ j : Fin (l+r),time j.castSucc<time j.succ
  noIntervening : ∀ j : Fin (l+r),∀ s∈Ioo (time j.castSucc) (time j.succ),∀ x e,¬Jump f x e s

open scoped Classical in
theorem packet_capture (f : Film) (l r : ℕ) {t : ℝ} (up : t ∈ upJumps f 0 1) (P : Packet f l r t) :
    ∀ᶠ m in atTop,∃ i∈physicalCenters (boxLo m) (boxHi m) l r f,
      physicalAt (boxLo m) (boxHi m) i f=t ∧
        physicalBlock (boxLo m) (boxHi m) l r i f=P.time := by
  let A := Finset.univ.sup' (Finset.univ_nonempty (α:=Fin (l+r+1))) (fun j=>|P.time j|)
  obtain ⟨m,h⟩:=exists_nat_gt A
  refine eventually_atTop.mpr ⟨m,fun n hn=>?_⟩
  have le : (m:ℝ)≤n := by exact_mod_cast hn
  have H (j : Fin (l+r+1)) : P.time j∈trueTicks f (boxLo n) (boxHi n) := by
    have vv : |P.time j|≤A := Finset.le_sup' (fun j=>|P.time j|) (Finset.mem_univ j)
    rw [true_ticks_mem]
    refine ⟨⟨?_,?_⟩,P.realJump j⟩
    · simp only [boxLo,Int.cast_neg,Int.cast_natCast]
      have a := (abs_le.mp vv).1
      linarith
    · simp only [boxHi,Int.cast_add,Int.cast_natCast,Int.cast_one]
      have a := (abs_le.mp vv).2
      linarith
  obtain ⟨b,bb,e⟩:=actual_complete_segment_captured f (boxLo n) (boxHi n) P.time H
    P.consecutive P.noIntervening
  let i := b+l
  have inN : i<physicalN (boxLo n) (boxHi n) f := by dsimp [i];omega
  have et : physicalAt (boxLo n) (boxHi n) i f=t := (e ⟨l,by omega⟩).trans P.center
  have aft : physicalAfter (boxLo n) (boxHi n) i f=true := by
    simp only [physicalAfter,inN,ite_true,et]
    exact up.2.2.1
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inN,by dsimp [i];omega,
    by dsimp [i];omega,et.symm ▸ up.1,aft⟩,et,?_⟩
  funext j
  unfold physicalBlock
  rw [show i-l+j.val=b+j.val by dsimp [i];omega]
  exact e j

open scoped Classical in
theorem physicalAt_inj (f : Film) (a b : ℤ) {i j : ℕ}
    (hi : i < physicalN a b f) (hj : j < physicalN a b f)
    (e : physicalAt a b i f = physicalAt a b j f) : i=j := by
  have strict (u v : ℕ) (hu : u<physicalN a b f) (hv : v<physicalN a b f) (uv : u<v) :
      physicalAt a b u f<physicalAt a b v f := by
    unfold physicalAt
    rw [List.getD_eq_getElem _ _ hu,List.getD_eq_getElem _ _ hv]
    exact List.pairwise_iff_getElem.mp (physicalSort_strict f a b) u v hu hv uv
  rcases lt_trichotomy i j with r|r|r
  · exact ((strict i j hi hj r).ne e).elim
  · exact r
  · exact ((strict j i hj hi r).ne e.symm).elim

open scoped Classical in
theorem eventual_whole_packet_card (f : Film) (l r : ℕ) (G : Set (Fin (l + r) → ℝ))
    (Q : ℝ → Prop)
    (pack : ∀ t ∈ upJumps f 0 1, ∃ P : Packet f l r t, blockDurations P.time ∈ G ↔ Q t) :
    ∀ᶠ m in atTop,
      nativeMarks (boxLo m) (boxHi m) l r G f =
        (({t | t ∈ upJumps f 0 1 ∧ Q t} : Set ℝ).ncard : ℝ) := by
  let J := upJumps f 0 1
  let S : Set ℝ := {t | t ∈ J ∧ Q t}
  have fin := upJumps_finite f 0 1
  have sf : S.Finite := fin.subset fun _ h => h.1
  have event (t : ℝ) (jt : t ∈ J) :
    ∀ᶠ m in atTop,
      ∃ i ∈ physicalCenters (boxLo m) (boxHi m) l r f,
        physicalAt (boxLo m) (boxHi m) i f = t ∧
          (blockDurations (physicalBlock (boxLo m) (boxHi m) l r i f) ∈ G ↔ Q t) := by
    obtain ⟨P, eq⟩ := pack t jt
    filter_upwards [packet_capture f l r jt P] with m h
    obtain ⟨i, im, ti, bi⟩ := h
    exact ⟨i, im, ti, by rwa [bi]⟩
  filter_upwards [(eventually_all_finite fin).mpr event] with m E
  let a := boxLo m
  let b := boxHi m
  let U := physicalCenters a b l r f
  let L := U.filter (fun i => blockDurations (physicalBlock a b l r i f) ∈ G)
  have good (i : ℕ) (hi : i ∈ U) :
    blockDurations (physicalBlock a b l r i f) ∈ G ↔ Q (physicalAt a b i f) := by
    have h := physical_center_up f a b l r hi
    obtain ⟨j, hj, eq, p⟩ := E _ h
    have e : j = i :=
      physicalAt_inj f a b (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) eq
    exact e ▸ p
  let g (i : L) : S :=
    ⟨physicalAt a b i f, physical_center_up f a b l r (Finset.mem_filter.mp i.property).1,
      (good _ (Finset.mem_filter.mp i.property).1).mp (Finset.mem_filter.mp i.property).2⟩
  have inj : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    exact
      physicalAt_inj f a b
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp j.property).1).1)
        (congrArg Subtype.val h)
  have surj : Function.Surjective g := by
    intro t
    obtain ⟨i, im, eq, p⟩ := E _ t.property.1
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨im, p.mpr t.property.2⟩⟩, Subtype.ext eq⟩
  let _ : Fintype S := sf.fintype
  have h := Fintype.card_congr (Equiv.ofBijective g ⟨inj, surj⟩)
  rw [Fintype.card_coe, ← Set.Finite.card_toFinset sf, ← Set.ncard_eq_toFinset_card _ sf] at h
  change nativeMarks a b l r G f = (S.ncard : ℝ)
  unfold nativeMarks
  rw [← Finset.sum_filter]
  change (∑ _i ∈ L, (1 : ℝ)) = (S.ncard : ℝ)
  simp [h]

open scoped Classical in
theorem whole_packet_card (f : Film) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (Q : ℝ → Prop)
    (pack : ∀ t ∈ upJumps f 0 1, ∃ P : Packet f l r t, blockDurations P.time ∈ G ↔ Q t) :
    fullNativeMarks l r G f=(({t | t∈upJumps f 0 1 ∧ Q t} : Set ℝ).ncard:ℝ) := by
  have lim := physical_exhaustion l r G f
  have con := (tendsto_const_nhds (x:=(({t | t∈upJumps f 0 1 ∧ Q t} : Set ℝ).ncard:ℝ))
    (f:=atTop)).congr'
    ((eventual_whole_packet_card f l r G Q pack).mono (fun _ e=>e.symm))
  exact tendsto_nhds_unique lim con

end
end U12B220
