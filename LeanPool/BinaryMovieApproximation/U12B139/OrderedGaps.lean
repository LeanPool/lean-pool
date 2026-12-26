/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B139.MarkLaw
public import Mathlib.Data.Fin.Tuple.Basic

/-! Partition the literal finite epochs into successive physical time gaps.
Unlike an independent model of the clock, this uses the exact same samples
that define the clipped and full playback. -/

@[expose] public section
namespace U12B139
open Finset Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Bridge
  A62U12.Window U12B136
open scoped NNReal ENNReal
noncomputable section


/-- Monotone finite time partition with prescribed endpoints zero and `T`. -/
structure Partition (m : ℕ) (T : ℝ) where
  /-- Ordered list of partition endpoints, including zero and the terminal time. -/
  time : Fin (m+2) → ℝ
  monotone : Monotone time
  zero : time 0=0
  last : time (Fin.last (m+1))=T

variable {m : ℕ} {T : ℝ} (a : Partition m T)

/-- Upper endpoint of the indicated partition cell. -/
def right (i : Fin (m + 1)) := a.time i.succ
/-- Lower endpoint of the indicated partition cell. -/
def left (i : Fin (m + 1)) := a.time i.castSucc
/-- Length of one partition cell. -/
def width (i : Fin (m + 1)) := right a i-left a i

theorem width_nonneg (i : Fin (m + 1)) : 0≤width a i :=
  sub_nonneg.mpr (a.monotone (by exact Nat.le_succ _))

theorem horizon_nonneg (a : Partition m T) : 0≤T :=
  a.zero.symm.le.trans ((a.monotone (Fin.zero_le _)).trans_eq a.last)

theorem slot_exists (x : Fraction) : ∃ i : Fin (m+1), T*(x:ℝ)≤right a i := by
  refine ⟨Fin.last m,?_⟩
  have s : (Fin.last m).succ=Fin.last (m+1) := rfl
  rw [right,s,a.last]
  exact mul_le_of_le_one_right (horizon_nonneg a) x.property.2

/-- First partition cell whose right endpoint reaches the fractional epoch scaled by `T`. -/
def slot (x : Fraction) : Fin (m+1) :=
  Fin.find (fun i=>T*(x:ℝ)≤right a i) (slot_exists a x)

theorem slot_through (x : Fraction) (i : Fin (m + 1)) :
    slot a x ≤ i ↔ T*(x:ℝ)≤right a i := by
  constructor
  · intro s
    apply (Fin.find_spec (slot_exists a x)).trans
    exact a.monotone (Fin.succ_le_succ_iff.mpr s)
  · exact Fin.find_le_of_pos (slot_exists a x)

theorem slot_eq (x : Fraction) (i : Fin (m + 1)) :
    slot a x=i ↔ T*(x:ℝ)≤right a i ∧ (i=0 ∨ left a i<T*(x:ℝ)) := by
  by_cases i0 : i=0
  · subst i
    simpa only [Fin.le_zero_iff,or_true,true_or, and_true] using slot_through a x 0
  · let p : Fin (m+1) := ⟨i.val-1,by have h:=i.isLt;omega⟩
    have pos : 0 < i.val := by
      by_contra! n
      exact i0 (Fin.ext (Nat.eq_zero_of_le_zero n))
    have suc : p.succ=i.castSucc := Fin.ext (by dsimp [p];omega)
    have l : right a p=left a i := by rw [right,left,suc]
    have rel (j : Fin (m+1)) : j=i ↔ j ≤ i ∧ ¬ j ≤ p := by
      change _ ↔ j.val ≤ i.val ∧ ¬j.val ≤ i.val-1
      rw [Fin.ext_iff]
      omega
    rw [rel,slot_through,slot_through,l,not_le]
    simp [i0]

theorem slot_meas : Measurable (slot a) := by
  apply measurable_to_countable'
  intro i
  have mt : Measurable (fun x : Fraction=>T*(x:ℝ)) := measurable_const.mul measurable_subtypeVal
  have A := measurableSet_le mt (measurable_const (a:=right a i))
  have B := measurableSet_lt (measurable_const (a:=left a i)) mt
  by_cases i0 : i=0
  · convert A using 1
    ext x; simp [slot_eq,i0]
  · convert A.inter B using 1
    ext x; simp [slot_eq,i0]

theorem slot_weight {h : ℝ} (T0 : 0 < T) (i : Fin (m + 1)) :
    ((T/h).toNNReal)*cellWeight (slot a) i=((width a i)/h).toNNReal := by
  have le (j : Fin (m+2)) : 0≤a.time j ∧ a.time j≤T :=
    ⟨by rw [←a.zero]; exact a.monotone (Fin.zero_le _),
      (a.monotone (Fin.le_last _)).trans_eq a.last⟩
  have emb : MeasurableEmbedding (Subtype.val :
    Fraction→ℝ) := MeasurableEmbedding.subtypeVal measurableSet_Icc
  have lo (x : ℝ) : left a i<T*x ↔ left a i/T<x := by
    rw [div_lt_iff₀ T0,mul_comm]
  have hi (x : ℝ) : T*x≤right a i ↔ x≤right a i/T := by
    rw [le_div_iff₀ T0,mul_comm]
  have lo0 : 0≤left a i/T := div_nonneg (le i.castSucc).1 T0.le
  have hi1 : right a i/T≤1 := (div_le_one T0).mpr (le i.succ).2
  have e0 : i=0→left a i=0 := by rintro rfl;exact a.zero
  have vol : uniformFraction (slot a ⁻¹' {i})=ENNReal.ofReal (width a i/T) := by
    rw [uniformFraction,emb.comap_apply]
    by_cases i0 : i=0
    · have e : (Subtype.val : Fraction→ℝ) '' (slot a ⁻¹' {i})=Icc 0 (right a i/T) := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          rw [Set.mem_preimage,Set.mem_singleton_iff,slot_eq] at hy
          exact ⟨y.property.1,(hi _).mp hy.1⟩
        · intro hx
          refine ⟨⟨x,⟨hx.1,hx.2.trans hi1⟩⟩,?_ ,rfl⟩
          exact (slot_eq ..).mpr ⟨(hi _).mpr hx.2,Or.inl i0⟩
      rw [e,Real.volume_Icc,sub_zero,width,e0 i0,sub_zero]
    · have e : (Subtype.val : Fraction→ℝ) '' (slot a ⁻¹' {i})=Ioc (left a i/T) (right a i/T) := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          rw [Set.mem_preimage,Set.mem_singleton_iff,slot_eq] at hy
          exact ⟨(lo _).mp (hy.2.resolve_left i0),(hi _).mp hy.1⟩
        · intro hx
          refine ⟨⟨x,⟨lo0.trans hx.1.le,hx.2.trans hi1⟩⟩,?_ ,rfl⟩
          exact (slot_eq ..).mpr ⟨(hi _).mpr hx.2,Or.inr ((lo _).mpr hx.1)⟩
      rw [e,Real.volume_Ioc,width,sub_div]
  rw [cellWeight,vol]
  simp only [ENNReal.ofReal,ENNReal.toNNReal_coe]
  rw [mul_comm,←Real.toNNReal_mul (div_nonneg (width_nonneg a i) T0.le)]
  congr 1
  by_cases e : h=0
  · simp [e]
  · field_simp

/-- Number of ticks between the left and right endpoints of one cell. -/
def gaps (ω : Epochs) (i : Fin (m + 1)) : ℕ :=
  ticks T (right a i) ω-ticks T (left a i) ω

theorem gaps_meas : Measurable (gaps a) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun x : ℕ×ℕ=>x.1-x.2)).comp
    ((ticks_meas T (right a i)).prodMk (ticks_meas T (left a i)))

theorem ticks_start {ω : Epochs} (ok : strictEpochs T ω) : ticks T 0 ω=0 := by
  unfold ticks
  apply Finset.sum_eq_zero
  intro j hj
  have h := (ok.2 ⟨j,mem_range.mp hj⟩).1
  change 0<T*(ω.2 j:ℝ) at h
  exact ite_eq_right (not_le_of_gt h)

theorem actual_gap_count (ω : Epochs) (ok : strictEpochs T ω) :
    markCount (slot a) ω=gaps a ω := by
  funext i
  simp only [markCount, counts, sum_apply, Finsupp.single_apply, eq_comm (a := i)]
  -- At zero the first interval includes the endpoint; the literal clock
  -- has no epoch at that endpoint almost surely.
  unfold gaps
  have f (j : Fin ω.1) : (if gridWord (slot a) ω.1 ω.2 j=i then 1 else 0 : ℕ) =
      (if T*(ω.2 j.val:ℝ)≤right a i then 1 else 0) -
      (if T*(ω.2 j.val:ℝ)≤left a i then 1 else 0) := by
    have lim := a.monotone (show i.castSucc ≤ i.succ by exact Nat.le_succ _)
    have a0 : i=0→left a i=0 := by rintro rfl;exact a.zero
    have x0 := (ok.2 j).1
    change 0<T*(ω.2 j.val:ℝ) at x0
    unfold gridWord
    simp only [slot_eq]
    by_cases rr : T*(ω.2 j.val:ℝ)≤right a i
    · by_cases ll : T*(ω.2 j.val:ℝ)≤left a i
      · have i0 : i≠0 := fun z=>not_le_of_gt x0 ((a0 z) ▸ ll)
        simp [rr,ll,i0,not_lt_of_ge ll]
      · simp [rr,ll,lt_of_not_ge ll]
    · have no : ¬T*(ω.2 j.val:ℝ)≤left a i := fun l=>rr (l.trans lim)
      simp [rr,no]
  simp_rw [f]
  rw [Finset.sum_tsub_distrib]
  · have e (t : ℝ) : (∑ j : Fin ω.1, if T*(ω.2 j.val:ℝ)≤t then (1:ℕ) else 0)=ticks T t ω :=
      Fin.sum_univ_eq_sum_range (fun j=>if T*(ω.2 j:ℝ)≤t then (1:ℕ) else 0) ω.1
    rw [e,e]
  · intro j _
    have lim := a.monotone (show i.castSucc ≤ i.succ by exact Nat.le_succ _)
    by_cases ll : T*(ω.2 j.val:ℝ)≤left a i
    · have rr : T*(ω.2 j.val:ℝ)≤right a i := ll.trans lim
      simp [ll,rr]
    · simp [ll]

/-- Exact independent increments of the literal finite epoch law on any
ordered partition covering the observation window, including the terminal
leftover from the last sample to the horizon. -/
theorem ordered_gaps_law (T0 : 0 < T) (h : ℝ) :
    (epochLaw (T/h).toNNReal).map (gaps a)=
      Measure.pi (fun i=>poissonMeasure ((width a i)/h).toNNReal) := by
  rw [←Measure.map_congr ((strict_epoch_ae T0 (T/h).toNNReal).mono
    (fun ω ok=>actual_gap_count a ω ok)),markCount_law _ (slot_meas a)]
  congr 1
  funext i
  rw [slot_weight a T0]

theorem leftover_exact (ω : Epochs) :
    gaps a ω (Fin.last m)=ω.1-ticks T (left a (Fin.last m)) ω := by
  have e : right a (Fin.last m)=T := a.last
  rw [gaps,e,ticks_end (horizon_nonneg a)]

end
end U12B139
