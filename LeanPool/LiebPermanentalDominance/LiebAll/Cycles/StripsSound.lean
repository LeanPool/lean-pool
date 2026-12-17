/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Strips
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Tiny
import Mathlib.Tactic.FieldSimp

/-! # From an interval cover to a geometric tail for every order -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Tableau Real Finset

variable {n l : ℕ} {t : Tier} {μ : Nat.Partition n}

/-- The order, width-related moment and dimension bounds for a partition in an infinite tier. -/
structure Tier.Bounds (t : Tier) (μ : Nat.Partition n) : Prop where
  hn : 961 ≤ n
  hlo : t.lo ≤ n
  hA : coeff t.A ≤ 17
  hU : 1/6 ≤ coeff t.U
  cap : ∀ x ∈ (YoungDiagram.ofPartition μ).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ coeff t.A * n
  square : contentSq μ ≤ coeff t.U * (n : ℝ) ^ 2
  hook : moment μ le_rfl ≤ exp (coeff t.Z*n)

private theorem order_bound {a : Strip} (h : t.Bounds μ)
    (hl' : 220 ≤ l) (hq : (l : ℝ) ≤ fraction a.q * n)
    (hb : a.N ≤ t.lo ∨ a.N * a.q ≤ 220000) : a.N ≤ n := by
  rcases hb with hb | hb
  · exact hb.trans h.hlo
  have hn : 0 < n := by have := h.hn; omega
  have hq' : (220:ℝ) ≤ fraction a.q*n := (show (220:ℝ) ≤ l by exact_mod_cast hl').trans hq
  have hp : 0 < fraction a.q := pos_of_mul_pos_left (by linarith only [hq']) (Nat.cast_nonneg n)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_left _ hp
  apply le_trans _ hq'
  unfold fraction
  linarith only [show (a.N:ℝ)*a.q ≤ 220000 by exact_mod_cast hb]

private theorem drop_pos {q s : ℕ} (h : q < s) (r : ℕ) : 0 < ratio (dropCost q s r) := by
  rw [dropCost_eq h]
  apply prod_pos
  intro j hj
  apply floorRate_pos (by unfold fraction; positivity) _ (mem_range.mp hj)
  unfold fraction
  gcongr

theorem Strip.paid (a : Strip) (h : t.Bounds μ)
    (hl : l ≤ n) (hl' : 220 ≤ l) (hp : fraction a.p * n ≤ l)
    (hq : (l : ℝ) ≤ fraction a.q * n)
    (ha : Strip.test t a = true) : Paid μ hl (slope a.b) (cost a.b) := by
  simp only [Strip.test, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hp₀,hN,hr,hb⟩,ht⟩ := ha
  have hNn := order_bound h hl' hq hb
  have hq₀ : 0 ≤ fraction a.q := by unfold fraction; positivity
  have hZ : 0 ≤ coeff t.Z := by unfold coeff; positivity
  have hp' : 0 < fraction a.p := by unfold fraction; positivity
  split at ht
  · rename_i hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hqs : fraction a.q < fraction a.s := by unfold fraction; gcongr; exact ht.1.1
    have hs' : fraction a.s ≤ 1 := by
      unfold fraction
      rw [div_le_one (by norm_num)]
      exact_mod_cast hs.le
    have h₁ := growth_checked μ hl hl' hN hNn hp' hp hq hq₀ hqs hs' hr h.hU h.cap h.square ht.1.2
    refine paid_checked (G := coeff a.g*(fraction a.s / fraction a.p +
      1/220)) μ hl hl' h.hn hN hNn hp₀ hp hq hr (drop_pos ht.1.1 _) ?_ ?_ ht.2
    · rw [dropCost_eq ht.1.1]
      exact h₁
    unfold coeff fraction
    push_cast
    field_simp
    ring
  split at ht
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hqs : fraction a.q < 1 := by
      unfold fraction
      rw [div_lt_one (by norm_num)]
      exact_mod_cast ht.1
    have h₁ := hook_interval μ hl (by omega) hp' hp hq hq₀ hqs hr hZ h.hook
    refine paid_checked (G := coeff t.Z / fraction a.p) μ hl hl' h.hn hN hNn hp₀ hp hq hr
      (drop_pos ht.1 _) ?_ ?_ ht.2
    · rw [dropCost_eq ht.1, show fraction 1000 = 1 by norm_num [fraction]]
      exact h₁
    unfold coeff fraction
    push_cast
    field_simp
    ring
  have h₁ := final_interval μ hl (by omega) hp' hp a.r hZ h.hook
  refine paid_checked (G := (coeff t.Z+1) / fraction a.p) μ hl hl' h.hn hN hNn hp₀ hp hq hr
    (by norm_num [ratio]) ?_ ?_ ht
  · rw [show ratio (1,1) = 1 by norm_num [ratio]]
    exact h₁
  unfold coeff fraction
  push_cast
  field_simp
  ring

theorem check_sound (h : t.Bounds μ) (hl : l ≤ n) (hl' : 220 ≤ l)
    {as : List Strip} (ha : check t 5 as = true) :
    ∃ b : Line, Paid μ hl (slope b) (cost b) := by
  by_cases ht : 200*l ≤ n
  · refine ⟨.base,?_⟩
    simpa only [slope, cost, Line.slope, Line.cost, denominator, Nat.cast_ofNat,
      Nat.cast_zero, zero_div] using
      paid_tiny μ hl h.hn hl' ht (by unfold coeff; positivity) h.hA h.cap h.square
  have hp : fraction 5*n < l := by
    norm_num [fraction]
    linarith only [show (n:ℝ) < 200*l by exact_mod_cast Nat.lt_of_not_ge ht]
  generalize 5 = p at hp ha
  induction as generalizing p with
  | nil =>
    simp only [check, decide_eq_true_eq] at ha
    have h₁ : 1 ≤ fraction p := by
      unfold fraction
      rw [one_le_div (by norm_num)]
      exact_mod_cast ha
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h₂, hp, show (l:ℝ) ≤ n by exact_mod_cast hl]
  | cons a as ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ha
    by_cases hq : (l:ℝ) ≤ fraction a.q*n
    · have h₁ : fraction a.p ≤ fraction p := by unfold fraction; gcongr; exact ha.1.1
      exact ⟨a.b, a.paid h hl hl' ((mul_le_mul_of_nonneg_right h₁
        (Nat.cast_nonneg n)).trans hp.le) hq ha.1.2⟩
    exact ih a.q (lt_of_not_ge hq) ha.2

end LiebAll.Cycles.Mesh
