/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith

/-!
# Greedy extraction of very negative pieces

Let `D i j` be an additive defect on index intervals (`D i j + D j k = D i k`, `D i i = 0`) whose
single steps are at least `-θ`. Split off the first prefix of `[α, β]` with defect below `-θ` and
repeat on the remainder. Each removed prefix has defect at least `-2θ`, and the unsplit
remainder at least `-θ`. Hence (`exists_greedy`) there are `k` disjoint pieces of `[α, β]` with
defect below `-θ` and `D α β ≥ -θ - 2θk`. This is applied with `θ = ηs`.

Disjoint pieces are recorded as a list of index pairs `(i, j)`, `i < j`, in which each piece ends
before the next begins (`List.IsChain`); `pairwise_of_chain` turns this into pairwise
disjointness of the index ranges.
-/

@[expose] public section

namespace AhlbergHoffman.R413

/-- Consecutive pieces: the first ends before the second begins. -/
def PieceLE (p q : ℕ × ℕ) : Prop := p.2 ≤ q.1

theorem chain_head_le {p : ℕ × ℕ} {L : List (ℕ × ℕ)} (hpos : ∀ q ∈ L, q.1 < q.2)
    (hL : (p :: L).IsChain PieceLE) : ∀ q ∈ L, p.2 ≤ q.1 := by
  induction L generalizing p with
  | nil => simp
  | cons r L ih =>
    intro q hq
    have hpr : p.2 ≤ r.1 := (List.isChain_cons_cons.1 hL).1
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact hpr
    · have h1 := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
        (List.isChain_cons_cons.1 hL).2 q hq'
      have h2 := hpos r (by simp)
      omega

/-- In a chain of pieces with `i < j`, all pairs of pieces are ordered. -/
theorem pairwise_of_chain {L : List (ℕ × ℕ)} (hpos : ∀ p ∈ L, p.1 < p.2)
    (hL : L.IsChain PieceLE) : L.Pairwise PieceLE := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p L ih =>
    refine List.pairwise_cons.2 ⟨chain_head_le (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hL,
      ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hL.tail⟩

/-- **Greedy extraction.** -/
theorem exists_greedy (D : ℕ → ℕ → ℝ) (hadd : ∀ i j k, i ≤ j → j ≤ k → D i j + D j k = D i k)
    (hself : ∀ i, D i i = 0) {θ : ℝ} (hθ : 0 ≤ θ) {β : ℕ}
    (hstep : ∀ k, k < β → -θ ≤ D k (k + 1)) :
    ∀ α, α ≤ β → ∃ L : List (ℕ × ℕ), (∀ p ∈ L, α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β ∧ D p.1 p.2 < -θ) ∧
      L.IsChain PieceLE ∧ -θ - 2 * θ * L.length ≤ D α β := by
  intro α
  induction h : β - α using Nat.strong_induction_on generalizing α with
  | _ d ih =>
    intro hαβ
    by_cases hex : ∃ j, α ≤ j ∧ j ≤ β ∧ D α j < -θ
    · classical
      let j := Nat.find hex
      have hj : α ≤ j ∧ j ≤ β ∧ D α j < -θ := Nat.find_spec hex
      have hjα : α < j := by
        rcases hj.1.lt_or_eq with h1 | h1
        · exact h1
        · have := hj.2.2; rw [← h1, hself] at this; linarith
      have hprev : -θ ≤ D α (j - 1) := by
        have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        exact this (by omega) (by omega)
      have hstepj : -θ ≤ D (j - 1) j := by
        have := hstep (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
      have hlow : -(2 * θ) ≤ D α j := by
        rw [← hadd α (j - 1) j (by omega) (by omega)]
        linarith
      obtain ⟨L, hL, hch, hbd⟩ := ih (β - j) (by omega) j rfl hj.2.1
      refine ⟨(α, j) :: L, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨le_rfl, hjα, hj.2.1, hj.2.2⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL p hp
          exact ⟨by omega, h2, h3, h4⟩
      · cases L with
        | nil => exact List.isChain_singleton _
        | cons q L =>
          refine List.IsChain.cons_cons ?_ hch
          exact (hL q (by simp)).1
      · rw [← hadd α j β hj.1 hj.2.1, List.length_cons]
        push_cast
        linarith
    · refine ⟨[], by simp, List.isChain_nil, ?_⟩
      push Not at hex
      have := hex β hαβ le_rfl
      simp only [List.length_nil, Nat.cast_zero, mul_zero, sub_zero]
      exact this

end AhlbergHoffman.R413
