/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.SwapLimit
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Actual two-sided grid completion near an oriented center. The
truncation parameter is a number of visible grid ticks, not a
microscopic activity bound or an independence assumption. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory U12B206 U12B213
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Ingress words with the requested left and right change counts within the bounded
neighborhoods. -/
def completeNear (K l r : ℕ) : Set GridWord :=
  {x | x∈ingress ∧ l ≤ (Windowed x (-(K:ℤ)-1) (-1)).card ∧
    r ≤ (Windowed x 0 (K:ℤ)).card}

open scoped Classical in
theorem windowed_sub {x : GridWord} {a b c d : ℤ} (lo : c ≤ a) (hi : b ≤ d) :
    Windowed x a b⊆Windowed x c d := by
  intro j hj
  obtain ⟨g,p⟩:=Finset.mem_filter.mp hj
  obtain ⟨s,t⟩:=Finset.mem_Ioc.mp g
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lo.trans_lt s,t.trans hi⟩,p⟩

open scoped Classical in
theorem completeNear_mono (l r : ℕ) : Monotone (fun K=>completeNear K l r) := by
  intro K L h x hx
  have h' : (K:ℤ)≤L := by exact_mod_cast h
  exact ⟨hx.1,hx.2.1.trans (Finset.card_le_card (windowed_sub (by omega) le_rfl)),
    hx.2.2.trans (Finset.card_le_card (windowed_sub le_rfl h'))⟩

open scoped Classical in
theorem completeNear_measurable (K l r : ℕ) : MeasurableSet (completeNear K l r) := by
  have w (a b : ℤ) : Measurable (fun x : GridWord=>(Windowed x a b).card) := by
    simp only [Windowed,Finset.card_filter]
    apply Finset.measurable_fun_sum
    intro j _
    exact Measurable.ite (changes_measurable j) measurable_const measurable_const
  exact ingress_measurable.inter ((measurableSet_le measurable_const (w _ _)).inter
    (measurableSet_le measurable_const (w _ _)))

open scoped Classical in
theorem hits_fill_left (x : GridWord) (l : ℕ)
    (inf : ∃ᶠ j in atTop, hit x true j) :
    ∃ K : ℕ,l≤(Windowed x (-(K:ℤ)-1) (-1)).card := by
  obtain ⟨s,hs⟩:=initial_hits_exist inf l
  let K := s.sup id+1
  have e (j : ℕ) (hj : j∈s) : sideTime true j∈Windowed x (-(K:ℤ)-1) (-1) := by
    have k : j+1≤K := Nat.succ_le_succ (Finset.le_sup (f:=id) hj)
    have k' : (j:ℤ)+1≤(K:ℤ) := by exact_mod_cast k
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,hs.2.1 _ hj⟩
    · simp only [sideTime,ite_true];omega
    · simp only [sideTime,ite_true];omega
  let g (j : s) : Windowed x (-(K:ℤ)-1) (-1) := ⟨sideTime true j.val,e j.val j.property⟩
  have inj : Function.Injective g := by
    intro a b h
    have q := congrArg Subtype.val h
    change sideTime true a.val=sideTime true b.val at q
    simp only [sideTime,ite_true] at q
    exact Subtype.ext (by omega)
  have h := Fintype.card_le_of_injective g inj
  exact ⟨K,by simpa only [Fintype.card_coe,hs.1] using h⟩

open scoped Classical in
theorem hits_fill_right (x : GridWord) (r : ℕ)
    (inf : ∃ᶠ j in atTop, hit x false j) :
    ∃ K : ℕ,r≤(Windowed x 0 (K:ℤ)).card := by
  obtain ⟨s,hs⟩:=initial_hits_exist inf r
  let K := s.sup id+1
  have e (j : ℕ) (hj : j∈s) : sideTime false j∈Windowed x 0 (K:ℤ) := by
    have k : j+1≤K := Nat.succ_le_succ (Finset.le_sup (f:=id) hj)
    have k' : (j:ℤ)+1≤(K:ℤ) := by exact_mod_cast k
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,hs.2.1 _ hj⟩
    · simp only [sideTime,Bool.false_eq_true,ite_false];omega
    · simpa only [sideTime,Bool.false_eq_true,ite_false] using k'
  let g (j : s) : Windowed x 0 (K:ℤ) := ⟨sideTime false j.val,e j.val j.property⟩
  have inj : Function.Injective g := by
    intro a b h
    have q := congrArg Subtype.val h
    change sideTime false a.val=sideTime false b.val at q
    simp only [sideTime,Bool.false_eq_true,ite_false] at q
    exact Subtype.ext (by omega)
  have h := Fintype.card_le_of_injective g inj
  exact ⟨K,by simpa only [Fintype.card_coe,hs.1] using h⟩

open scoped Classical in
theorem completeNear_exhaustion (P : Measure GridWord) [IsFiniteMeasure P]
    (st : stationaryGrid P) (l r : ℕ) : (⋃ K,completeNear K l r)=ᵐ[P] ingress := by
  filter_upwards [recurrent_on_ingress P st true,recurrent_on_ingress P st false] with x prev next
  constructor
  · intro h
    obtain ⟨k,hk⟩:=mem_iUnion.mp h
    exact hk.1
  · intro ing
    obtain ⟨n,hn⟩:=hits_fill_left x l (prev ing)
    obtain ⟨m,hm⟩:=hits_fill_right x r (next ing)
    let K := max n m
    have n0 : (n:ℤ)≤K := by exact_mod_cast le_max_left n m
    have m0 : (m:ℤ)≤K := by exact_mod_cast le_max_right n m
    exact mem_iUnion.mpr ⟨K,ing,hn.trans (Finset.card_le_card
      (windowed_sub (by omega) le_rfl)),hm.trans (Finset.card_le_card (windowed_sub le_rfl m0))⟩

open scoped Classical in
/-- q_K→q without conditioning by a potentially zero entrance mass. -/
theorem grid_completion_probability (P : Measure GridWord) [IsFiniteMeasure P]
    (st : stationaryGrid P) (l r : ℕ) :
    Tendsto (fun K=>P.real (completeNear K l r)) atTop (𝓝 (P.real ingress)) := by
  have h := tendsto_measure_iUnion_atTop (μ:=P) (completeNear_mono l r)
  rw [measure_congr (completeNear_exhaustion P st l r)] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

end
end U12B216
