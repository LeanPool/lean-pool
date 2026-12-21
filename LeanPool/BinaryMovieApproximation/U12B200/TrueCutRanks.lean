/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.ReflectedFiber

/-! At the exact admissible phase count, the central-color
coordinates have a unique contiguous rank interval. Hence no
fixed cut stratum can describe the same true central boundaries
twice. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory A62U12.Ideal U12B169
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rank_zero {n : ℕ} (d : X → Bool) (z : Trace X n) : runIndex d z 0=0 := by
  simp [runIndex]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rank_last {n : ℕ} (d : X → Bool) (z : Trace X n) :
    runIndex d z (Fin.last n)=phases d z := by
  simp [runIndex,phases]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rank_mono {n : ℕ} (d : X → Bool) (z : Trace X n) : Monotone (runIndex d z) := by
  intro i j ij
  unfold runIndex
  apply Finset.sum_le_sum
  intro s _
  have p : i.val ≤ j.val := ij
  by_cases x : s.val < i.val
  · simp [x,x.trans_le p]
  · simp [x]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rank_next {n : ℕ} (d : X → Bool) (z : Trace X n) (i : Fin n) :
    runIndex d z i.succ=runIndex d z i.castSucc+edgeEval (colorEdge d) z i := by
  let f := edgeEval (colorEdge d) z
  change (∑ j : Fin n,if j.val < i.val+1 then f j else 0)=
    (∑ j : Fin n,if j.val < i.val then f j else 0)+f i
  have h (j : Fin n) : (if j.val < i.val+1 then f j else 0)=
      (if j.val < i.val then f j else 0)+(if j=i then f i else 0) := by
    by_cases e : j=i
    · subst j
      simp
    · have w : j.val≠i.val := fun e' => e (Fin.ext e')
      have eq : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [eq,e]
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem rank_parity [Finite X] {n : ℕ} (d : X → Bool) (z : Trace X n) (start : d (z 0).1 = true)
    (i : Fin (n + 1)) : (runIndex d z i+(d (z i).1).toNat)%2=1 := by
  let : Fintype X := Fintype.ofFinite X
  refine Fin.induction ?_ (fun j ih=>?_) i
  · simp [rank_zero,start]
  · rw [rank_next]
    unfold edgeEval colorEdge
    cases a : d (z j.castSucc).1 <;> cases b : d (z j.succ).1 <;>
      simp [a] at ih ⊢ <;> omega

/-- Clamp a natural index to the last available trace slot. -/
def padSlot (n i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩

/-- Phase rank at a natural index, held constant after the last trace slot. -/
def paddedRank {n : ℕ} (d : X → Bool) (z : Trace X n) (i : ℕ) :=
  runIndex d z (padSlot n i)

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem padded_zero [Finite X] {n : ℕ} (d : X → Bool) (z : Trace X n) : paddedRank d z 0=0 := by
  let : Fintype X := Fintype.ofFinite X
  have e : padSlot n 0=0 := Fin.ext (by simp [padSlot])
  rw [paddedRank,e,rank_zero]

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem padded_last {n : ℕ} (d : X → Bool) (z : Trace X n) : paddedRank d z n=phases d z := by
  have e : padSlot n n=Fin.last n := Fin.ext (by simp [padSlot])
  rw [paddedRank,e,rank_last]

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem padded_mono [Finite X]
    {n : ℕ} (d : X → Bool) (z : Trace X n) : Monotone (paddedRank d z) := by
  let : Fintype X := Fintype.ofFinite X
  intro i j h
  exact rank_mono d z (show min i n ≤ min j n from min_le_min h le_rfl)

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem padded_next [Finite X] {n : ℕ} (d : X → Bool) (z : Trace X n) (i : ℕ) (hi : i < n) :
    paddedRank d z (i+1)=paddedRank d z i+edgeEval (colorEdge d) z ⟨i,hi⟩ := by
  let : Fintype X := Fintype.ofFinite X
  have a : padSlot n i=(⟨i,hi⟩ : Fin n).castSucc := Fin.ext (by simp [padSlot,min_eq_left hi.le])
  have b : padSlot n (i+1)=(⟨i,hi⟩ : Fin n).succ := Fin.ext (by
    simp [padSlot,min_eq_left (Nat.succ_le_of_lt hi)])
  rw [paddedRank,paddedRank,a,b,rank_next]

/-- First slot at which the phase rank reaches the specified attainable threshold. -/
def firstRank {n : ℕ} (d : X → Bool) (z : Trace X n) (r : ℕ) (hr : r ≤ phases d z) :=
  Nat.find (show ∃ i,r ≤ paddedRank d z i from ⟨n,(padded_last d z).symm ▸ hr⟩)

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_rank_le {n : ℕ} (d : X → Bool) (z : Trace X n) (r : ℕ) (hr : r ≤ phases d z) :
    firstRank d z r hr ≤ n := by
  apply Nat.find_min'
  rw [padded_last]
  exact hr

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem prior_rank_lt {n : ℕ} (d : X → Bool) (z : Trace X n) (r : ℕ) (hr : r ≤ phases d z)
    {i : ℕ} (lt : i < firstRank d z r hr) : paddedRank d z i < r := by
  have H : ∃ j : ℕ,r≤paddedRank d z j := ⟨n,(padded_last d z).symm ▸ hr⟩
  have u : i<Nat.find H := lt
  exact lt_of_not_ge (Nat.find_min H u)

omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_rank_exact [Finite X] {n : ℕ} (d : X → Bool) (z : Trace X n) (r : ℕ)
    (hr : r ≤ phases d z) :
    paddedRank d z (firstRank d z r hr)=r := by
  classical
  let := Fintype.ofFinite X
  let a := firstRank d z r hr
  have H : ∃ j : ℕ,r ≤ paddedRank d z j := ⟨n,(padded_last d z).symm ▸ hr⟩
  have l : r ≤ paddedRank d z a := Nat.find_spec H
  have hn : a ≤ n := first_rank_le d z r hr
  rcases Nat.eq_zero_or_pos a with ez|ep
  · change paddedRank d z a=r
    rw [ez,padded_zero] at l ⊢
    omega
  · obtain ⟨i,eq0⟩:=Nat.exists_eq_succ_of_ne_zero ep.ne'
    have ei : a=i+1 := eq0
    have ti : i < n := by omega
    have z0 := prior_rank_lt d z r hr (show i < firstRank d z r hr from by change i < a;omega)
    have bb : edgeEval (colorEdge d) z ⟨i,ti⟩≤1 := by
      unfold edgeEval colorEdge
      split <;> omega
    change paddedRank d z a=r
    rw [ei,padded_next d z i ti] at l ⊢
    omega

omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem exact_rank_band [Finite X] {n : ℕ} (d : X → Bool) (z : Trace X n) (r : ℕ)
    (hr : r + 1 ≤ phases d z) (i : ℕ) :
    paddedRank d z i=r↔firstRank d z r (by omega) ≤ i ∧ i < firstRank d z (r+1) hr := by
  classical
  let := Fintype.ofFinite X
  constructor
  · intro h
    constructor
    · by_contra! bad
      have t := prior_rank_lt d z r (by omega) bad
      omega
    · by_contra! bad
      have u := padded_mono d z bad
      rw [first_rank_exact,h] at u
      omega
  · rintro ⟨ge,lt⟩
    have h := padded_mono d z ge
    rw [first_rank_exact] at h
    have t := prior_rank_lt d z (r+1) hr lt
    omega

omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The center of every true accepted three-cut chart consists of
exactly the indices of phase l. This distinguishes its two cuts
intrinsically in the original chronology. -/
theorem layout_center_band [Finite X] (d : X → Bool) {l a m b : ℕ} {u : Trace X
    a} {v : Trace X m} {w :
    Trace X b}
    (lp : 0 < l) (H : Layout d l u v w) (i : Fin (joined (joined a m) b + 1)) :
    runIndex d (joinThree u v w) i=l↔a+1 ≤ i.val ∧ i.val < (a+1)+(m+1) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨h0,h1,_⟩ := layout_offsets d lp H
  have centerRank (j : Fin (m+1)) : runIndex d v j=0 := by
    have p := rank_le_phases d v j
    rw [core_mono_phase d v H.middle] at p
    omega
  unfold joinThree
  refine Fin.addCases (m:=joined a m+1) (n:=b+1) (fun j=>?_) (fun j=>?_) i
  · rw [rank_join_left d (join u v) w]
    simp only [Fin.val_castAdd]
    refine Fin.addCases (m:=a+1) (n:=m+1) (fun j=>?_) (fun j=>?_) j
    · rw [rank_join_left d u v]
      simp only [Fin.val_castAdd]
      have p := rank_le_phases d u j
      rw [H.countLeft] at p
      have tb := j.isLt
      omega
    · rw [rank_join_right d u v,h0,centerRank,add_zero]
      simp only [Fin.val_natAdd]
      have tb := j.isLt
      constructor
      · intro _
        exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left tb _⟩
      · intro _
        trivial
  · rw [rank_join_right d (join u v) w,h1]
    simp only [Fin.val_natAdd,joined]
    omega

end
end U12B200
