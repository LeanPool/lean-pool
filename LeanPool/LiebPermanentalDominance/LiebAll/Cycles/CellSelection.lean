/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellData

/-! # Order and height coverage of the support tests -/

public section

namespace LiebAll.Cycles.Bands

/-- Choose the order and height cell in the finite comparison. -/
@[expose] def cellFor (n h : ℕ) : Cell :=
  if n ≤ 144 then (cell144h12) else
  if n ≤ 145 then (cell145h12) else
  if n ≤ 146 then (cell146h12) else
  if n ≤ 147 then (cell147h12) else
  if n ≤ 151 then (cell151h12) else
  if n ≤ 155 then (cell155h12) else
  if n ≤ 163 then (cell163h12) else
  if n ≤ 171 then (if h = 12 then cell171h12 else cell171h13) else
  if n ≤ 179 then (if h = 12 then cell179h12 else cell179h13) else
  if n ≤ 187 then (if h = 12 then cell187h12 else cell187h13) else
  if n ≤ 195 then (if h = 12 then cell195h12 else cell195h13) else
  if n ≤ 203 then (if h = 12 then cell203h12 else if h = 13 then cell203h13 else cell203h14) else
  if n ≤ 211 then (if h = 12 then cell211h12 else if h = 13 then cell211h13 else cell211h14) else
  if h = 12 then cell219h12 else if h = 13 then cell219h13 else cell219h14

private theorem coverage :
    (List.range 220).all (fun n => (List.range 15).all (fun h =>
      let z := cellFor n h
      decide (12 ≤ h → h*h ≤ n →
        z.lo ≤ n ∧ n ≤ z.hi ∧ z.height = h ∧
        (n ≤ 171 ↔ z.hi ≤ 171) ∧ (n ≤ 203 ↔ z.hi ≤ 203)))) = true := by
  decide +kernel

theorem cellFor_mem {n h : ℕ} (hn : n ≤ 219) (hh : 12 ≤ h) (hs : h * h ≤ n) :
    (cellFor n h).lo ≤ n ∧ n ≤ (cellFor n h).hi ∧ (cellFor n h).height = h ∧
      targets n = targets (cellFor n h).hi := by
  have h15 : h < 15 := by
    by_contra! h'
    have := (Nat.mul_le_mul h' h').trans hs
    omega
  have h₁ := List.all_eq_true.mp coverage n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
  have h₂ := List.all_eq_true.mp h₁ h (List.mem_range.mpr h15)
  obtain ⟨hl,hu,he,h₃,h₄⟩ := of_decide_eq_true h₂ hh hs
  exact ⟨hl,hu,he,by simp only [targets,h₃,h₄]⟩

end LiebAll.Cycles.Bands
