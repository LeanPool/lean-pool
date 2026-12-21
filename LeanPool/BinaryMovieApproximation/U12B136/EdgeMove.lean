/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B136.EpochOrder

/-! Actual crossing times under the measured epoch playback. Interior true
edges travel to their literal grid rank, the left tail stays put and the
right tail is translated. This preserves all owner labels on the window. -/

@[expose] public section
namespace U12B136
noncomputable section

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- First integer mesh rank at or after edge position `e`. -/
def gridRank (h e : ℝ) : ℤ := ⌈e/h⌉

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem rank_exact {h : ℝ} (hh : 0 < h) (e : ℝ) (n : ℤ) :
    gridRank h e≤n ↔ e≤(n:ℝ)*h := by
  rw [gridRank,Int.ceil_le,div_le_iff₀ hh]

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem rank_error {h : ℝ} (hh : 0 < h) (e : ℝ) :
    e≤(gridRank h e:ℝ)*h ∧ (gridRank h e:ℝ)*h<e+h := by
  constructor
  · exact (rank_exact hh e _).mp le_rfl
  · have p := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (e/h)) hh
    rwa [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at p

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem rank_index {h e : ℝ} (hh : 0 < h) (ep : 0 < e) {n : ℕ} (fit : e ≤ (n : ℝ) * h) :
    0<gridRank h e ∧ gridRank h e≤(n:ℤ) := by
  constructor
  · by_contra! no
    have p := (rank_exact hh e 0).mp no
    norm_num at p
    exact (not_lt_of_ge p) ep
  · apply (rank_exact hh e (n:ℤ)).mpr
    exact_mod_cast fit

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- Sorted epoch time corresponding to the fitted positive edge’s grid rank. -/
def atRank {h e T : ℝ} (hh : 0 < h) (ω : Epochs) (ok : strictEpochs T ω)
    (ep : 0 < e) (fit : e ≤ (ω.1 : ℝ) * h) : ℝ :=
  sortedTick T ω ok ⟨(gridRank h e).toNat-1,by
    obtain ⟨a,b⟩ := rank_index hh ep fit
    omega⟩

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem rank_time_inside {h e T : ℝ} (hh : 0 < h) (ω : Epochs) (ok : strictEpochs T ω)
    (ep : 0 < e) (fit : e ≤ (ω.1 : ℝ) * h) :
    atRank hh ω ok ep fit∈Ioo 0 T := sortedTick_inside T ω ok _

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- Retiming map for a boundary, with explicit continuation outside the sampled epoch range. -/
def move {h T : ℝ} (hh : 0 < h) (ω : Epochs) (ok : strictEpochs T ω) (e : ℝ) : ℝ :=
  if pos : 0<e then
    if fit : e≤(ω.1:ℝ)*h then atRank hh ω ok pos fit
    else e+(T-(ω.1:ℝ)*h)
  else e

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem moved_atRank {h e T t : ℝ} (hh : 0 < h) (ω : Epochs) (ok : strictEpochs T ω)
    (ep : 0 < e) (fit : e ≤ (ω.1 : ℝ) * h) :
    atRank hh ω ok ep fit≤t ↔ e≤(ticks T t ω:ℝ)*h := by
  obtain ⟨q,r⟩ := rank_index hh ep fit
  unfold atRank
  rw [ticks_sorted_threshold]
  have eq : (gridRank h e).toNat-1+1=(gridRank h e).toNat := by omega
  simp only [eq]
  have a := rank_exact hh e (ticks T t ω:ℤ)
  simp only [Int.cast_natCast] at a
  rw [←a]
  omega

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem moved_threshold {h T t e : ℝ} (hh : 0 < h) (ω : Epochs) (ok : strictEpochs T ω)
    (ht : t ∈ Icc 0 T) :
    move hh ω ok e≤t ↔ e≤(ticks T t ω:ℝ)*h := by
  unfold move
  by_cases ep : 0<e
  · rw [dite_eq_left ep]
    by_cases fit : e≤(ω.1:ℝ)*h
    · rw [dite_eq_left fit]
      exact moved_atRank hh ω ok ep fit
    · rw [dite_eq_right fit]
      have st : (ticks T t ω:ℝ)≤(ω.1:ℝ) := by exact_mod_cast ticks_le T t ω
      have x : ¬e+(T-(ω.1:ℝ)*h)≤t := by linarith only [lt_of_not_ge fit,ht.2]
      have nr : ¬e≤(ticks T t ω:ℝ)*h := fun le=>fit (le.trans (mul_le_mul_of_nonneg_right st hh.le))
      simp [x,nr]
  · rw [dite_eq_right ep]
    have l : e≤0 := le_of_not_gt ep
    have r : (0:ℝ)≤(ticks T t ω:ℝ)*h := by positivity
    simp [l.trans ht.1,l.trans r]

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem moved_error {h T δ : ℝ} (hh : 0 < h) (T0 : 0 ≤ T) (ω : Epochs) (ok : strictEpochs T ω)
    (dev : ∀ t ∈ Icc 0 T, |(ticks T t ω : ℝ) * h - t| ≤ δ) (e : ℝ) :
    |move hh ω ok e - e| ≤ h + δ := by
  have d0 : 0 ≤ δ := (abs_nonneg _).trans (dev T ⟨T0, le_rfl⟩)
  unfold move
  by_cases ep : 0 < e
  · rw [dite_eq_left ep]
    by_cases fit : e ≤ (ω.1 : ℝ) * h
    · rw [dite_eq_left fit]
      obtain ⟨q, r⟩ := rank_index hh ep fit
      let j : Fin ω.1 := ⟨(gridRank h e).toNat - 1, by omega⟩
      let p := sortedTick T ω ok j
      have d := dev p (Ioo_subset_Icc_self (sortedTick_inside T ω ok j))
      have c : ticks T p ω = j.val + 1 := ticks_at_sorted T ω ok j
      have c' : (ticks T p ω : ℤ) = gridRank h e := by rw [c]; dsimp [j]; omega
      have cc : (ticks T p ω : ℝ) = (gridRank h e : ℝ) := by exact_mod_cast c'
      rw [cc] at d
      have rr := rank_error hh e
      change |p - e| ≤ h + δ
      rw [abs_le] at d ⊢
      constructor <;> linarith only [d.1, d.2, rr.1, rr.2]
    · rw [dite_eq_right fit]
      have d := dev T ⟨T0, le_rfl⟩
      rw [ticks_end T0] at d
      rw [show e + (T - (ω.1 : ℝ) * h) - e = -((ω.1 : ℝ) * h - T) by ring, abs_neg]
      exact d.trans (by linarith only [hh])
  · rw [dite_eq_right ep, sub_self, abs_zero]
    linarith only [hh, d0]

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem moved_step_strict {h T a b : ℝ} (hh : 0 < h) (T0 : 0 ≤ T) (ω : Epochs)
    (ok : strictEpochs T ω) (ab : a < b) (gap : 0 < a → b ≤ (ω.1 : ℝ) * h → h ≤ b - a) :
    move hh ω ok a<move hh ω ok b := by
  let S := (ω.1:ℝ)*h
  have S0 : 0≤S := by dsimp [S];positivity
  unfold move
  by_cases ap : 0<a
  · have bp := ap.trans ab
    rw [dite_eq_left ap,dite_eq_left bp]
    by_cases bfit : b≤S
    · have afit := ab.le.trans bfit
      rw [dite_eq_left afit,dite_eq_left bfit]
      have rr : gridRank h a<gridRank h b := by
        have h₁ := (rank_error hh a).2
        have h₂ := (rank_error hh b).1
        have z : (gridRank h a:ℝ)*h<(gridRank h b:ℝ)*h := by
          linarith only [h₁,h₂,gap ap bfit]
        exact_mod_cast (lt_of_mul_lt_mul_right z hh.le)
      have pa := (rank_index hh ap afit).1
      have pb := (rank_index hh bp bfit).1
      unfold atRank
      apply sortedTick_increasing
      change (gridRank h a).toNat-1<(gridRank h b).toNat-1
      omega
    · rw [dite_eq_right bfit]
      by_cases afit : a≤S
      · rw [dite_eq_left afit]
        have h := (rank_time_inside hh ω ok ap afit).2
        linarith only [h,lt_of_not_ge bfit]
      · rw [dite_eq_right afit]
        exact add_lt_add_left ab _
  · rw [dite_eq_right ap]
    by_cases bp : 0<b
    · rw [dite_eq_left bp]
      by_cases bfit : b≤S
      · rw [dite_eq_left bfit]
        have h := (rank_time_inside hh ω ok bp bfit).1
        exact (le_of_not_gt ap).trans_lt h
      · rw [dite_eq_right bfit]
        linarith only [le_of_not_gt ap,T0,lt_of_not_ge bfit]
    · rw [dite_eq_right bp]
      exact ab

end
end U12B136
