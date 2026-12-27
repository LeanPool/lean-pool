/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Network
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective resistance of sequential unit attachments

Starting with a unit resistor, attach each new unit resistor in series or in parallel with
the entire circuit. Each attachment history gives a distinct positive rational resistance.
At depth `n`, exactly `2 ^ (n - k)` of these resistances exceed the integer `k ≤ n`.
The proof follows the two branches `r ↦ r + 1` and `r ↦ r / (r + 1)` of the
Calkin–Wilf tree. The count concerns sequential attachments.
-/

namespace LeanPool.SeriesParallelCompanion

public section

/-- The outermost unit attachment comes first. True denotes series and false denotes parallel. -/
def attachmentCircuit : List Bool → Network
  | [] => .leaf 1
  | true :: history => .series (attachmentCircuit history) (.leaf 1)
  | false :: history => .parallel (attachmentCircuit history) (.leaf 1)

@[simp] private theorem resistance_attachment_nil : resistance (attachmentCircuit []) = 1 := rfl

@[simp] private theorem resistance_attachment_series (history : List Bool) :
    resistance (attachmentCircuit (true :: history)) =
      resistance (attachmentCircuit history) + 1 := rfl

@[simp] private theorem resistance_attachment_parallel (history : List Bool) :
    resistance (attachmentCircuit (false :: history)) =
      par (resistance (attachmentCircuit history)) 1 := rfl

theorem valid_attachmentCircuit (history : List Bool) : Valid (attachmentCircuit history) := by
  induction history with
  | nil => exact valid_leaf.mpr (by decide)
  | cons branch history ih =>
    cases branch
    · exact valid_parallel.mpr ⟨ih, valid_leaf.mpr (by decide)⟩
    · exact valid_series.mpr ⟨ih, valid_leaf.mpr (by decide)⟩

theorem leafCount_attachmentCircuit (history : List Bool) :
    leafCount (attachmentCircuit history) = history.length + 1 := by
  induction history with
  | nil => rfl
  | cons branch history ih =>
    cases branch
    · simp only [attachmentCircuit, leafCount_parallel, leafCount_leaf, ih, List.length_cons]
    · simp only [attachmentCircuit, leafCount_series, leafCount_leaf, ih, List.length_cons]

private theorem attachmentResistance_pos (history : List Bool) :
    0 < resistance (attachmentCircuit history) :=
  resistance_pos (valid_attachmentCircuit history)

private theorem parallelUnit_lt_one (r : Rat) (hr : 0 < r) : par r 1 < 1 :=
  par_lt_right hr (by decide)

private theorem parallelUnit_injOn : Set.InjOn (fun r : Rat => par r 1) (Set.Ioi 0) := by
  intro a ha b hb equality
  rcases lt_trichotomy a b with less | same | greater
  · exact (ne_of_lt (par_lt_par_left ha hb (by decide) less) equality).elim
  · exact same
  · exact (ne_of_lt (par_lt_par_left hb ha (by decide) greater) equality.symm).elim

/-- Effective resistance identifies the entire history of sequential unit attachments. -/
theorem attachmentResistance_injective :
    Function.Injective (fun history => resistance (attachmentCircuit history)) := by
  intro first
  induction first with
  | nil =>
    rintro (_ | ⟨branch, rest⟩) equality
    · rfl
    cases branch
    · simp only [resistance_attachment_nil, resistance_attachment_parallel] at equality
      have bound := parallelUnit_lt_one _ (attachmentResistance_pos rest)
      linarith
    · simp only [resistance_attachment_nil, resistance_attachment_series] at equality
      have positive := attachmentResistance_pos rest
      linarith
  | cons branch rest ih =>
    rintro (_ | ⟨other, tail⟩) equality
    · cases branch
      · simp only [resistance_attachment_nil, resistance_attachment_parallel] at equality
        have bound := parallelUnit_lt_one _ (attachmentResistance_pos rest)
        linarith
      · simp only [resistance_attachment_nil, resistance_attachment_series] at equality
        have positive := attachmentResistance_pos rest
        linarith
    cases branch <;> cases other
    · simp only [resistance_attachment_parallel] at equality
      rw [ih (parallelUnit_injOn (attachmentResistance_pos rest)
        (attachmentResistance_pos tail) equality)]
    · simp only [resistance_attachment_parallel, resistance_attachment_series] at equality
      have lower := attachmentResistance_pos tail
      have upper := parallelUnit_lt_one _ (attachmentResistance_pos rest)
      linarith
    · simp only [resistance_attachment_parallel, resistance_attachment_series] at equality
      have lower := attachmentResistance_pos rest
      have upper := parallelUnit_lt_one _ (attachmentResistance_pos tail)
      linarith
    · simp only [resistance_attachment_series] at equality
      rw [ih (add_right_cancel equality)]

/-- The set of effective resistances after a given number of sequential unit attachments. -/
def attachmentResistances : Nat → Finset Rat
  | 0 => {1}
  | depth + 1 =>
    ((attachmentResistances depth).image (· + 1)) ∪
      ((attachmentResistances depth).image (fun r => par r 1))

/-- The finite enumeration consists exactly of the resistances of the prescribed circuits. -/
theorem mem_attachmentResistances_iff (depth : Nat) (r : Rat) :
    r ∈ attachmentResistances depth ↔
      ∃ history : List Bool,
        history.length = depth ∧ resistance (attachmentCircuit history) = r := by
  induction depth generalizing r with
  | zero => simp [attachmentResistances, eq_comm]
  | succ depth ih =>
    rw [attachmentResistances, Finset.mem_union]
    simp only [Finset.mem_image, ih]
    constructor
    · rintro (⟨u, ⟨history, length, rfl⟩, rfl⟩ | ⟨u, ⟨history, length, rfl⟩, rfl⟩)
      · exact ⟨true :: history, by simp [length], by simp⟩
      · exact ⟨false :: history, by simp [length], by simp⟩
    · rintro ⟨(_ | ⟨branch, history⟩), length, rfl⟩
      · simp at length
      have hlength := Nat.succ.inj length
      cases branch
      · exact Or.inr ⟨_, ⟨history, hlength, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨history, hlength, rfl⟩, rfl⟩

private theorem attachmentResistances_pos {depth : Nat} {r : Rat}
    (hr : r ∈ attachmentResistances depth) : 0 < r := by
  obtain ⟨history, _, rfl⟩ := (mem_attachmentResistances_iff depth r).mp hr
  exact attachmentResistance_pos history

private theorem card_seriesImage (s : Finset Rat) : (s.image (· + 1)).card = s.card :=
  Finset.card_image_of_injective s fun _ _ h => add_right_cancel h

/-- The level with `n` attachments has `2 ^ n` distinct resistances. -/
theorem card_attachmentResistances (depth : Nat) :
    (attachmentResistances depth).card = 2 ^ depth := by
  induction depth with
  | zero => simp [attachmentResistances]
  | succ depth ih =>
    have disjoint : Disjoint ((attachmentResistances depth).image (· + 1))
        ((attachmentResistances depth).image (fun r => par r 1)) := by
      rw [Finset.disjoint_left]
      intro r hseries hparallel
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hseries
      obtain ⟨b, hb, equality⟩ := Finset.mem_image.mp hparallel
      have hapos := attachmentResistances_pos ha
      have bound := parallelUnit_lt_one b (attachmentResistances_pos hb)
      linarith
    have cardParallel : ((attachmentResistances depth).image (fun r => par r 1)).card =
        (attachmentResistances depth).card :=
      Finset.card_image_of_injOn fun _ ha _ hb =>
        parallelUnit_injOn (attachmentResistances_pos ha) (attachmentResistances_pos hb)
    rw [attachmentResistances, Finset.card_union_of_disjoint disjoint, card_seriesImage,
      cardParallel, ih, pow_succ, Nat.mul_two]

private theorem filter_attachmentResistances_succ (depth threshold : Nat) :
    ((attachmentResistances (depth + 1)).filter (fun r => (threshold : Rat) + 1 < r)) =
      (((attachmentResistances depth).filter (fun r => (threshold : Rat) < r)).image (· + 1)) := by
  ext r
  simp only [attachmentResistances, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), bound⟩
    · exact ⟨u, ⟨hu, by linarith⟩, rfl⟩
    · have hlt := parallelUnit_lt_one u (attachmentResistances_pos hu)
      have hnonnegative : 0 ≤ (threshold : Rat) := by positivity
      linarith
  · rintro ⟨u, ⟨hu, bound⟩, rfl⟩
    exact ⟨Or.inl ⟨u, hu, rfl⟩, by linarith⟩

/-- The exact upper-tail count at every integer threshold up to the attachment depth. -/
theorem card_attachmentResistances_gt (depth threshold : Nat) (h : threshold ≤ depth) :
    ((attachmentResistances depth).filter (fun r => (threshold : Rat) < r)).card =
      2 ^ (depth - threshold) := by
  induction threshold generalizing depth with
  | zero =>
    simp only [Nat.cast_zero, Nat.sub_zero]
    rw [Finset.filter_eq_self.mpr fun _ hr => attachmentResistances_pos hr]
    exact card_attachmentResistances depth
  | succ threshold ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      simp only [Nat.cast_succ, Nat.succ_sub_succ_eq_sub]
      rw [filter_attachmentResistances_succ, card_seriesImage]
      exact ih depth (Nat.le_of_succ_le_succ h)

end

end LeanPool.SeriesParallelCompanion
