/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzhGridCrossings
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-! Literal ordered epochs of the already measured finite Poisson playback.
The threshold equivalence handles crossings exactly at an observed tick. -/

@[expose] public section
namespace U12B136
noncomputable section

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- Absolute time of a sampled fractional epoch. -/
def epochTime (T : ℝ) (ω : Epochs) (j : Fin ω.1) : ℝ := T*(ω.2 j.val:ℝ)

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- All epoch times are distinct and strictly inside the observation window. -/
def strictEpochs (T : ℝ) (ω : Epochs) : Prop :=
  Function.Injective (epochTime T ω) ∧ ∀ j,epochTime T ω j∈Ioo 0 T

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- Finite set of sampled epoch times in physical units. -/
def epochSet (T : ℝ) (ω : Epochs) : Finset ℝ := Finset.univ.image (epochTime T ω)

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem epoch_card (T : ℝ) (ω : Epochs) (good : strictEpochs T ω) :
    (epochSet T ω).card=ω.1 := by
  rw [epochSet,card_image_of_injective _ good.1,card_univ,Fintype.card_fin]

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- Chronological ordering of distinct interior epoch times. -/
def sortedTick (T : ℝ) (ω : Epochs) (good : strictEpochs T ω) : Fin ω.1→ℝ :=
  (epochSet T ω).orderEmbOfFin (epoch_card T ω good)

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem sortedTick_increasing (T : ℝ) (ω : Epochs) (good : strictEpochs T ω) :
    StrictMono (sortedTick T ω good) := (Finset.orderEmbOfFin _ _).strictMono

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem sortedTick_inside (T : ℝ) (ω : Epochs) (good : strictEpochs T ω) (j : Fin ω.1) :
    sortedTick T ω good j∈Ioo 0 T := by
  obtain ⟨i,_,e⟩ := mem_image.mp (Finset.orderEmbOfFin_mem (epochSet T ω) (epoch_card T ω good) j)
  change epochTime T ω i=sortedTick T ω good j at e
  rw [←e]
  exact good.2 i

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem ticks_sorted (T t : ℝ) (ω : Epochs) (good : strictEpochs T ω) :
    ticks T t ω=∑ j : Fin ω.1,if sortedTick T ω good j≤t then 1 else 0 := by
  let F : ℝ→ℕ := fun s=>if s≤t then 1 else 0
  have u : (Finset.univ.image (sortedTick T ω good))=epochSet T ω :=
    Finset.image_orderEmbOfFin_univ _ _
  calc
    _ = ∑ j : Fin ω.1,F (epochTime T ω j) := by
      change ticks T t ω=∑ j : Fin ω.1,F (T*(ω.2 j.val:ℝ))
      rw [Fin.sum_univ_eq_sum_range (fun n=>F (T*(ω.2 n:ℝ)))]
      rfl
    _ = ∑ x ∈ epochSet T ω,F x := by
      rw [epochSet,Finset.sum_image (fun i _ j _ e=>good.1 e)]
    _ = ∑ j : Fin ω.1,F (sortedTick T ω good j) := by
      rw [←u,Finset.sum_image (fun i _ j _ e=>(sortedTick_increasing T ω good).injective e)]

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem ticks_sorted_threshold (T t : ℝ) (ω : Epochs) (good : strictEpochs T ω) (j : Fin ω.1) :
    sortedTick T ω good j≤t ↔ j.val+1≤ticks T t ω := by
  let e := sortedTick T ω good
  let U := (univ : Finset (Fin ω.1)).filter (fun v=>e v≤t)
  have hs : StrictMono e := sortedTick_increasing _ _ _
  have r : ticks T t ω=U.card := by rw [ticks_sorted T t ω good]; exact Finset.sum_boole _ _
  rw [r]
  constructor
  · intro yes
    have inside : Finset.Iic j⊆U := fun v hv=>mem_filter.mpr
      ⟨mem_univ _,(hs.monotone (Finset.mem_Iic.mp hv)).trans yes⟩
    simpa [Fin.card_Iic] using Finset.card_le_card inside
  · intro n
    by_contra! no
    have inside : U⊆Finset.Iio j := by
      intro v hv
      apply Finset.mem_Iio.mpr
      by_contra! h
      exact (not_le_of_gt no) ((hs.monotone h).trans (mem_filter.mp hv).2)
    have le := Finset.card_le_card inside
    simp only [Fin.card_Iio] at le
    omega

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem ticks_at_sorted (T : ℝ) (ω : Epochs) (good : strictEpochs T ω) (j : Fin ω.1) :
    ticks T (sortedTick T ω good j) ω=j.val+1 := by
  rw [ticks_sorted T _ ω good]
  have e (i : Fin ω.1) : sortedTick T ω good i≤sortedTick T ω good j ↔ i≤j :=
    (sortedTick_increasing T ω good).le_iff_le
  simp_rw [e]
  rw [Finset.sum_boole]
  have s : ((univ : Finset (Fin ω.1)).filter (fun i=>i≤j))=Finset.Iic j := by ext i; simp
  simp [s,Fin.card_Iic]

end
end U12B136
