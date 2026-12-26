/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B206.LocalWords
public import LeanPool.BinaryMovieApproximation.U12B206.RetainedRuns
public import Mathlib.Data.Int.Interval

/-! Bounded actual physical jump chart: every half-open integer-aligned
window of the stationary film has an eventual bijection with its
ordinary endpoint-grid flips. Rank is not a hidden jump oracle. -/

@[expose] public section
namespace U12B209
open Set Filter MeasureTheory U12B176 U12B206
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Integer dyadic-grid index of an integer time at resolution `n`. -/
def aligned (n : ℕ) (a : ℤ) : ℤ := a*(2:ℤ)^n

open scoped Classical in
theorem aligned_time (n : ℕ) (a : ℤ) : gridTime n (aligned n a)=a := by
  simp only [gridTime,aligned,mesh,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  field_simp

open scoped Classical in
theorem aligned_index (n : ℕ) (a : ℤ) : gridIndex n (a:ℝ)=aligned n a := by
  have p := mesh_pos n
  have en : (a:ℝ)/mesh n=(aligned n a:ℝ) := (div_eq_iff p.ne').mpr (aligned_time n a).symm
  simp [gridIndex,en]

open scoped Classical in
theorem gridIndex_at_cell {n : ℕ} {t : ℝ} {j : ℤ}
    (ht : t ∈ Ioc (gridTime n (j - 1)) (gridTime n j)) : gridIndex n t=j := by
  have q := round_cell n t
  rcases lt_trichotomy (gridIndex n t) j with l|e|r
  · exact (ht.1.not_ge (q.2.1.trans ((gridTime_strict n).monotone
      (show gridIndex n t≤j-1 by omega)))).elim
  · exact e
  · exact (q.1.not_ge (ht.2.trans ((gridTime_strict n).monotone
      (show j≤gridIndex n t-1 by omega)))).elim

open scoped Classical in
theorem gridIndex_window {n : ℕ} {t : ℝ} {a b : ℤ} (ht : t ∈ Ioc (a : ℝ) (b : ℝ)) :
    gridIndex n t∈Finset.Ioc (aligned n a) (aligned n b) := by
  apply Finset.mem_Ioc.mpr
  refine ⟨?_,?_⟩
  · by_contra h
    have g := (gridTime_strict n).monotone (le_of_not_gt h)
    rw [aligned_time] at g
    exact ht.1.not_ge ((round_cell n t).2.1.trans g)
  · simpa only [aligned_index] using gridIndex_mono n ht.2

open scoped Classical in
theorem window_contains_cell {n : ℕ} {j a b : ℤ}
    (hj : j ∈ Finset.Ioc (aligned n a) (aligned n b)) :
    Ioc (gridTime n (j-1)) (gridTime n j)⊆Ioc (a:ℝ) (b:ℝ) := by
  obtain ⟨l,r⟩:=Finset.mem_Ioc.mp hj
  have ax := (gridTime_strict n).monotone (show aligned n a≤j-1 by omega)
  have bx := (gridTime_strict n).monotone r
  rw [aligned_time] at ax bx
  exact fun t ht=>⟨ax.trans_lt ht.1,ht.2.trans bx⟩

open scoped Classical in
/-- Finite set of actual jump times in the half-open box. -/
def trueTicks (f : Film) (a b : ℤ) : Finset ℝ := (allJumps_finite f a b).toFinset

open scoped Classical in
/-- Integer grid sites in the half-open box where the sampled film changes value. -/
def scannedTicks (f : Film) (n : ℕ) (a b : ℤ) : Finset ℤ :=
  (Finset.Ioc (aligned n a) (aligned n b)).filter (changes (sample (mesh n) f))

open scoped Classical in
theorem true_ticks_mem (f : Film) (a b : ℤ) (t : ℝ) :
    t∈trueTicks f a b ↔ t∈Ioc (a:ℝ) (b:ℝ) ∧ ∃ x e,Jump f x e t :=
  Set.Finite.mem_toFinset _

open scoped Classical in
theorem scanned_tick_physical (f : Film) (n : ℕ) (a b : ℤ) {j : ℤ}
    (js : j ∈ scannedTicks f n a b) :
    ∃ t∈trueTicks f a b, t∈Ioc (gridTime n (j-1)) (gridTime n j) := by
  obtain ⟨ind,jump⟩:=Finset.mem_filter.mp js
  have pos := gridTime_strict n (show j-1<j by omega)
  obtain ⟨t,ht,hh⟩:=first_change_Ioc (f:=f) pos (Ne.symm jump)
  exact ⟨t,(true_ticks_mem ..).mpr ⟨window_contains_cell ind ht,_,_,hh⟩,ht⟩

open scoped Classical in
theorem scannedTicks_complete (f : Film) (a b : ℤ) :
    ∀ᶠ n in atTop, scannedTicks f n a b=(trueTicks f a b).image (gridIndex n) ∧
      (Set.InjOn (gridIndex n) (↑(trueTicks f a b):Set ℝ)) := by
  let F := (↑(trueTicks f a b):Set ℝ)
  have ev (t : ℝ) (ht : t∈F) : ∀ᶠ n in atTop,∀ l r : ℝ, l < t → t ≤ r → r-l ≤ mesh n →
      f.val l≠f.val r ∧ ∀ s∈Ioc l r,∀ u v,Jump f u v s→s=t := by
    obtain ⟨_,x,e,j⟩:=(true_ticks_mem f a b t).mp ht
    exact (resolved_tick f j).mono (fun n hn l r lt le ln=>by
      obtain ⟨g,h,i⟩:=hn l r lt le ln
      exact ⟨by rw [g,h];exact j.1,i⟩)
  filter_upwards [(eventually_all_finite (trueTicks f a b).finite_toSet).mpr ev] with n hn
  have cell (t : ℝ) : gridRound n t-gridTime n (gridIndex n t-1)≤mesh n := by
    simp only [gridRound,gridTime,Int.cast_sub,Int.cast_one,sub_mul,one_mul]
    linarith
  constructor
  · ext j
    constructor
    · intro hj
      obtain ⟨t,ht,hj⟩:=scanned_tick_physical f n a b hj
      exact Finset.mem_image.mpr ⟨t,ht,gridIndex_at_cell hj⟩
    · intro hj
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hj
      obtain ⟨p,_⟩:=(true_ticks_mem f a b t).mp ht
      have r := round_cell n t
      exact Finset.mem_filter.mpr ⟨gridIndex_window p,
        (hn t ht _ _ r.1 r.2.1 (cell t)).1⟩
  · intro t ht u hu eq
    obtain ⟨_,x,e,ju⟩:=(true_ticks_mem f a b u).mp hu
    have rt:=round_cell n t
    have ru:=round_cell n u
    exact ((hn t ht _ _ rt.1 rt.2.1 (cell t)).2 u
      ⟨by rw [eq];exact ru.1,by simpa only [gridRound,eq] using ru.2.1⟩ x e ju).symm

open scoped Classical in
/-- Exact center direction in the physical-to-grid pairing. -/
theorem crossing_colors_at_rank (f : Film) (a b : ℤ) :
    ∀ᶠ n in atTop,∀ t∈trueTicks f a b,∀ x e,Jump f x e t →
      sample (mesh n) f (gridIndex n t-1)=x ∧ sample (mesh n) f (gridIndex n t)=e := by
  have E (t : ℝ) (ht : t∈trueTicks f a b) :
      ∀ᶠ n in atTop,∀ x e,Jump f x e t →
        sample (mesh n) f (gridIndex n t-1)=x ∧ sample (mesh n) f (gridIndex n t)=e := by
    exact Filter.eventually_all.mpr fun x=>Filter.eventually_all.mpr fun e=>by
      by_cases h : Jump f x e t
      · exact (actual_jump_seen f h).mono (fun _ hn _=>hn)
      · exact Eventually.of_forall (fun _ q=>(h q).elim)
  exact (eventually_all_finite (trueTicks f a b).finite_toSet).mpr E

open scoped Classical in
theorem rank_inside_aligned {n : ℕ} {t : ℝ} {a b : ℤ} :
    gridIndex n t∈Finset.Ioc (aligned n a) (aligned n b) ↔ t∈Ioc (a:ℝ) (b:ℝ) := by
  refine ⟨fun q=>?_,gridIndex_window⟩
  exact window_contains_cell q ⟨(round_cell n t).1,(round_cell n t).2.1⟩

end
end U12B209
