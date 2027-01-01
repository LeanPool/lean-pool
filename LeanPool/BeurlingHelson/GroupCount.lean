/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.GroupedCancellation
public import LeanPool.BeurlingHelson.HitCover
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! # Counting bounds for grouped subsets and scans -/

@[expose] public section
namespace FourierBank
open Finset BigOperators
namespace FourierGroupCount

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem bounded_subsets_count (U : Finset α) (h : ℕ) :
    (U.powerset.filter (fun A=>A.card≤h)).card≤(h+1)*(U.card+1)^h := by
  classical
  classical
  have he : U.powerset.filter (fun A=>A.card≤h) =
      (Finset.range (h+1)).biUnion (fun k=>U.powersetCard k) := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_biUnion,Finset.mem_range,
        Finset.mem_powersetCard]
    constructor
    · rintro ⟨hA,hcard⟩
      exact ⟨A.card,by omega,hA,rfl⟩
    · rintro ⟨k,hk,hA,he⟩
      exact ⟨hA,by omega⟩
  rw [he]
  apply Finset.card_biUnion_le.trans
  calc
    (∑ k∈Finset.range (h+1),(U.powersetCard k).card) ≤
        ∑ k∈Finset.range (h+1),(U.card+1)^h := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.card_powersetCard]
      have hk' : k≤h := by simpa [Finset.mem_range] using hk
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) hk'))
    _=(h+1)*(U.card+1)^h := by simp

omit [DecidableEq α] in
theorem grouped_alt_bound (U : Finset α) (f : Finset α → β) (v : β → ℝ) (C : ℝ)
    (hc : ∀ y ∈ U.powerset.image f,
      |∑ A ∈ U.powerset.filter (fun A => f A = y), (-1 : ℤ) ^ A.card| ≤ 1)
    (hv : ∀ y ∈ U.powerset.image f, |v y| ≤ C) :
    |∑ A∈U.powerset,(-1:ℝ)^A.card*v (f A)|≤(U.powerset.image f).card*C := by
  let V := U.powerset.image f
  have hm : ∀ A∈U.powerset,f A∈V := fun A hA=>Finset.mem_image_of_mem f hA
  rw [←Finset.sum_fiberwise_of_maps_to hm (fun A=>(-1:ℝ)^A.card*v (f A))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ y∈V,|∑ A∈U.powerset.filter (fun A=>f A=y),(-1:ℝ)^A.card*v (f A)|)≤∑ y∈V,C := by
      apply Finset.sum_le_sum
      intro y hy
      have he : (∑ A∈U.powerset.filter (fun A=>f A=y),(-1:ℝ)^A.card*v (f A)) =
          (∑ A∈U.powerset.filter (fun A=>f A=y),(-1:ℝ)^A.card)*v y := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro A hA
        rw [(Finset.mem_filter.mp hA).2]
      rw [he,abs_mul]
      have hcoeff : |(∑ A∈U.powerset.filter (fun A=>f A=y),(-1:ℝ)^A.card)|≤1 := by
        exact_mod_cast hc y hy
      calc
        |∑ A∈U.powerset.filter (fun A=>f A=y),(-1:ℝ)^A.card| * |v y| ≤ 1*|v y| :=
          mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
        _≤C := by simpa using hv y hy
    _=((V.card : ℝ))*C := by simp

theorem scan_subset_union (test : Finset α → α → Bool) (L : List α) (A K : Finset α) :
    FourierGrouped.scan test L A K⊆K∪L.toFinset := by
  induction L generalizing K with
  | nil => simp [FourierGrouped.scan]
  | cons i L ih =>
    simp only [FourierGrouped.scan,List.toFinset_cons]
    split
    · apply (ih _).trans
      intro x hx
      simp only [Finset.mem_union,Finset.mem_insert] at hx ⊢
      tauto
    · apply (ih _).trans
      intro x hx
      simp only [Finset.mem_union,Finset.mem_insert] at hx ⊢
      tauto

theorem scan_subset_universe (test : Finset α → α → Bool) (L : List α) (A : Finset α) :
    FourierGrouped.scan test L A ∅⊆L.toFinset := by
  simpa using scan_subset_union test L A ∅

/-- Actual paired correction sums: the count is polynomial in universe size
with exponent twice the maximum accepted rank. -/
theorem actual_paired_correction_bound (test : Finset α → α → Bool) (L : List α)
    (hL : L.Nodup) (b : α) (hb : b ∈ L.toFinset)
    (h : ℕ) (hcard : ∀ A ⊆ L.toFinset, (FourierGrouped.scan test L A ∅).card ≤ h)
    (v : Finset α × Finset α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ A ⊆ L.toFinset.erase b,
      |v (FourierGrouped.scan test L A ∅, FourierGrouped.scan test L (insert b A) ∅)| ≤ C) :
    |∑ A∈(L.toFinset.erase b).powerset,(-1:ℝ)^A.card*
      v (FourierGrouped.scan test L A ∅, FourierGrouped.scan test L (insert b A) ∅)|
      ≤ (((h+1)*(L.toFinset.card+1)^h)^2:ℕ)*C := by
  classical
  let U := L.toFinset.erase b
  let f : Finset α→Finset α×Finset α := fun A=>
    (FourierGrouped.scan test L A ∅, FourierGrouped.scan test L (insert b A) ∅)
  let V := L.toFinset.powerset.filter (fun A=>A.card≤h)
  have hU : U⊆L.toFinset := Finset.erase_subset _ _
  have hmaps : U.powerset.image f ⊆ V×ˢV := by
    intro y hy
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hy
    have hsub := (Finset.mem_powerset.mp hA).trans hU
    have hins : insert b A⊆L.toFinset := Finset.insert_subset_iff.mpr ⟨hb,hsub⟩
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_filter.mpr
    · exact ⟨Finset.mem_powerset.mpr (scan_subset_universe test L A),hcard A hsub⟩
    · exact ⟨Finset.mem_powerset.mpr (scan_subset_universe test L (insert b A)),hcard _ hins⟩
  have hcount : (U.powerset.image f).card ≤ ((h+1)*(L.toFinset.card+1)^h)^2 := by
    have hh := Finset.card_le_card hmaps
    rw [Finset.card_product,←sq] at hh
    exact hh.trans (Nat.pow_le_pow_left (bounded_subsets_count L.toFinset h) 2)
  have hcoeff : ∀ y∈U.powerset.image f,
      |∑ A∈U.powerset.filter (fun A=>f A=y),(-1:ℤ)^A.card|≤1 := by
    intro y hy
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hy
    have hsub := (Finset.mem_powerset.mp hA).trans hU
    have hh := FourierGrouped.paired_scan_alternating_coeff test L hL A hsub b hb
    have he : U.powerset.filter (fun B=>f B=f A) =
        U.powerset.filter (fun B=> FourierGrouped.scan test L A ∅=FourierGrouped.scan test L B ∅ ∧
          FourierGrouped.scan test L (insert b A) ∅=FourierGrouped.scan test L (insert b B) ∅) := by
      apply Finset.filter_congr
      intro B hB
      simp [f,Prod.mk.injEq,eq_comm]
    rw [he]
    exact hh
  have hbnd : ∀ y∈U.powerset.image f,|v y|≤C := by
    intro y hy
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hy
    exact hv A (Finset.mem_powerset.mp hA)
  apply (grouped_alt_bound U f v C hcoeff hbnd).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hC

theorem actual_scan_residual_bound (test : Finset α → α → Bool) (L : List α) (hL : L.Nodup)
    (hfirst : ∀ i, test ∅ i = true) (h : ℕ)
    (hcard : ∀ A ⊆ L.toFinset, (FourierGrouped.scan test L A ∅).card ≤ h)
    (v : Finset α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ A ⊆ L.toFinset, FourierGrouped.scan test L A ∅ ≠ ∅ →
      |v (FourierGrouped.scan test L A ∅)| ≤ C) :
    |(∑ A∈L.toFinset.powerset,(-1:ℝ)^A.card*v (FourierGrouped.scan test L A ∅))-v ∅|
    ≤ ((h+1)*(L.toFinset.card+1)^h:ℕ)*C := by
  classical
  let U := L.toFinset
  let f : Finset α→Finset α := fun A=>FourierGrouped.scan test L A ∅
  let V := U.powerset.filter (fun A=>A.card≤h)
  have hmaps : U.powerset.image f⊆V := by
    intro y hy
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (scan_subset_universe test L A),
      hcard A (Finset.mem_powerset.mp hA)⟩
  have hcount : (U.powerset.image f).card≤(h+1)*(U.card+1)^h :=
    (Finset.card_le_card hmaps).trans (bounded_subsets_count U h)
  have hcoeff : ∀ y∈U.powerset.image f,
      |∑ A∈U.powerset.filter (fun A=>f A=y),(-1:ℤ)^A.card|≤1 := by
    intro y hy
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hy
    have hres := FourierGrouped.actual_scan_fiber_coeff test L hL A (Finset.mem_powerset.mp hA)
    simpa only [f,U,eq_comm] using hres
  let v₀ : Finset α→ℝ := fun A=>if A=∅ then 0 else v A
  have hv₀ : ∀ y∈U.powerset.image f,|v₀ y|≤C := by
    intro y hy
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hy
    by_cases he : f A=∅
    · simp [v₀,he,hC]
    · simpa [v₀,he,f] using hv A (Finset.mem_powerset.mp hA) he
  have hsum := grouped_alt_bound U f v₀ C hcoeff hv₀
  have hsplit : (∑ A∈U.powerset,(-1:ℝ)^A.card*v (f A)) =
      (∑ A∈U.powerset,(-1:ℝ)^A.card*v₀ (f A))+
      ∑ A∈U.powerset, if f A=∅ then (-1:ℝ)^A.card*v ∅ else 0 := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases he : f A=∅ <;> simp [v₀,he]
  have hfilter : (∑ A∈U.powerset,if f A=∅ then (-1:ℝ)^A.card*v ∅ else 0)=v ∅ := by
    rw [←Finset.sum_filter,←Finset.sum_mul]
    have hh : (∑ A∈U.powerset.filter (fun A=>f A=∅),(-1:ℝ)^A.card)=1 := by
      exact_mod_cast FourierGrouped.empty_fiber_coefficient test L hfirst
    rw [hh,one_mul]
  rw [hfilter] at hsplit
  change |(∑ A∈U.powerset,(-1:ℝ)^A.card*v (f A))-v ∅|≤_
  rw [hsplit,add_sub_cancel_right]
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hC)

open FourierHitCover

theorem defect_transfer_of_pairs (p q : ℝ → ℝ) (hp : UniformContinuous p) (hq : UniformContinuous q)
    (t E : ℝ)
    (hpair : ∀ x y, |(incr q t x - incr q t y) - (incr p t x - incr p t y)| ≤ E) :
    |phaseDefect q t-phaseDefect p t|≤E := by
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply defect_le_of_pair
    intro x y
    have h := hpair x y
    have ht := abs_sub_le (incr q t x-incr q t y) (incr p t x-incr p t y) 0
    rw [sub_zero,sub_zero] at ht
    linarith [defect_pair_le p hp t x y]
  · apply sub_le_iff_le_add.mpr
    apply defect_le_of_pair
    intro x y
    have h := hpair x y
    have ht := abs_sub_le (incr p t x-incr p t y) (incr q t x-incr q t y) 0
    rw [sub_zero,sub_zero,abs_sub_comm (incr p t x-incr p t y) (incr q t x-incr q t y)] at ht
    linarith [defect_pair_le q hq t x y]

theorem grouped_phase_defect_transfer (test : Finset α → α → Bool) (L : List α)
    (hL : L.Nodup) (hfirst : ∀ i, test ∅ i = true)
    (h : ℕ) (hcard : ∀ A ⊆ L.toFinset, (FourierGrouped.scan test L A ∅).card ≤ h)
    (p : Finset α → ℝ → ℝ) (hp : ∀ A, UniformContinuous (p A)) (C : ℝ)
    (hC : 0 ≤ C)
    (hdef : ∀ A ⊆ L.toFinset, FourierGrouped.scan test L A ∅ ≠ ∅ →
      ∀ t, phaseDefect (p (FourierGrouped.scan test L A ∅)) t ≤ C)
    (t : ℝ) :
    |phaseDefect (fun x=>∑ A∈L.toFinset.powerset,(-1:ℝ)^A.card*p (FourierGrouped.scan test L A ∅)
        x) t
      -phaseDefect (p ∅) t|≤((h+1)*(L.toFinset.card+1)^h:ℕ)*C := by
  let q : ℝ→ℝ := fun x=>∑ A∈L.toFinset.powerset,(-1:ℝ)^A.card*p (FourierGrouped.scan test L A ∅) x
  have hq : UniformContinuous q := by
    classical
    have haux : ∀ S : Finset (Finset α), UniformContinuous
        (fun x=>∑ A∈S,(-1:ℝ)^A.card*p (FourierGrouped.scan test L A ∅) x) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using (uniformContinuous_const : UniformContinuous (fun _ : ℝ=>(0:ℝ)))
      | insert a S ha ih =>
        simpa only [Finset.sum_insert ha,Pi.smul_apply,smul_eq_mul] using
          ((hp (FourierGrouped.scan test L a ∅)).const_smul ((-1:ℝ)^a.card)).add ih
    exact haux _
  apply defect_transfer_of_pairs (p ∅) q (hp ∅) hq t
  intro x y
  let v : Finset α→ℝ := fun A=>incr (p A) t x-incr (p A) t y
  have hv : ∀ A⊆L.toFinset,FourierGrouped.scan test L A ∅≠∅ →
      |v (FourierGrouped.scan test L A ∅)|≤C := fun A hA hne =>
    (defect_pair_le _ (hp _) t x y).trans (hdef A hA hne t)
  have hh := actual_scan_residual_bound test L hL hfirst h hcard v C hC hv
  have he : incr q t x-incr q t y =
      ∑ A∈L.toFinset.powerset,(-1:ℝ)^A.card*v (FourierGrouped.scan test L A ∅) := by
    dsimp [incr,q,v]
    simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [he]
  exact hh

theorem transferred_hit_cover (p q : ℝ → ℝ) (hq : UniformContinuous q)
    (H : Set ℝ) (hH : IsClosed H) (n : ℕ) (hn : 0 < n) (centers : Fin n → ℝ)
    (B E b₀ : ℝ) (hB : 0 < B) (hBE : b₀ + E ≤ B)
    (hdef : ∀ t, |phaseDefect q t - phaseDefect p t| ≤ E)
    (gap : ∀ a b : ℝ,a≤b → (∀ z∈Set.Icc a b,z∉H) → |q b-q a|≤B)
    (cover : ∀ z∈H,∃ i,phaseDefect p (z-centers i)≤b₀) :
    ∀ t,phaseDefect p t≤32*(n:ℝ)*(n+2)*B+E := by
  have hc : ∀ z∈H,∃ i,phaseDefect q (z-centers i)≤B := by
    intro z hz
    obtain ⟨i,hi⟩ := cover z hz
    have hh := (abs_sub_le_iff.mp (hdef (z-centers i))).1
    exact ⟨i,by linarith⟩
  intro t
  have hb := actual_hit_cover_bound q hq H hH n hn centers B hB gap hc t
  have hh := (abs_sub_le_iff.mp (hdef t)).2
  linarith

end FourierGroupCount

end FourierBank
