/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.WindowTest
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
# Two nearby occurrences in a window with few misses

For 2 ≤ K ≤ D + 1, put B = D + 1 − K. With at most B misses among the D + 1 starts, every
subwindow of B + 2 starts containing the candidate has at least two hits.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

/-- At least K distinct starts among zero through D give complete copies. -/
def manyCopies (X Y : Int → α) (n D K : Nat) : Prop :=
  ∃ H : Finset Nat, K ≤ H.card ∧
    ∀ i ∈ H, i ≤ D ∧ copyAt X Y n i

/-- Agreement at the tested positions inside the pattern for candidate f. -/
def reads (X Y : Int → α) (n f : Nat) (S : Int → Prop) : Prop :=
  ∀ i, 0 ≤ i → i < (n : Int) → S i → X i = Y ((f : Int) + i)

/-- All positions in the first or last B places of the pattern are tested. -/
def coversEnds (n B : Nat) (S : Int → Prop) : Prop :=
  ∀ t : Int, 0 ≤ t → t < (n : Int) →
    t < (B : Int) ∨ (n : Int) - B ≤ t → S t

theorem close_pair (H : Finset Nat) (D K f : Nat) (num : K ≤ H.card)
    (good : ∀ i ∈ H, i ≤ D) (two : 2 ≤ K) (ok : f ≤ D) :
    ∃ d ∈ H, ∃ e ∈ H, d < e ∧ e ≤ d + (D + 1 - K) + 1 ∧
      e ≤ f + (D + 1 - K) + 1 ∧ f ≤ d + (D + 1 - K) + 1 := by
  let a := min f (K - 2)
  let cut := fun i : Nat => a ≤ i ∧ i < a + (D + 1 - K) + 2
  have small := Finset.card_le_card (s := H) (t := Finset.range (D + 1))
    (fun x hx => Finset.mem_range.mpr (by have := good x hx; omega))
  rw [Finset.card_range] at small
  have ends : a ≤ f ∧ f ≤ a + (D + 1 - K) + 1 ∧ a ≤ K - 2 := by
    unfold a
    omega
  have outside := Finset.card_le_card_of_injOn
      (s := H.filter (fun i => ¬cut i)) (t := Finset.range (K - 2))
      (fun i => if i < a then i else i - ((D + 1 - K) + 2)) (by
        intro i hi
        obtain ⟨inH, off⟩ := Finset.mem_filter.mp hi
        have := good i inH
        refine Finset.mem_range.mpr ?_
        unfold cut at off
        dsimp only
        split <;> omega) (by
        intro i hi j hj eq
        have u := (Finset.mem_filter.mp hi).2
        have v := (Finset.mem_filter.mp hj).2
        unfold cut at u v
        dsimp only at eq
        split at eq <;> split at eq <;> omega)
  rw [Finset.card_range] at outside
  have both : 1 < (H.filter cut).card := by
    have z := Finset.card_filter_add_card_filter_not (s := H) cut
    omega
  obtain ⟨d, hd, e, he, ne⟩ := Finset.one_lt_card.mp both
  obtain ⟨dh, dc⟩ := Finset.mem_filter.mp hd
  obtain ⟨eh, ec⟩ := Finset.mem_filter.mp he
  unfold cut at dc ec
  by_cases t : d < e
  · exact ⟨d, dh, e, eh, by omega⟩
  · exact ⟨e, eh, d, dh, by omega⟩

theorem end_suffices {X Y : Int → α} {n D K f : Nat} {S : Int → Prop}
    (two : 2 ≤ K) (ok : f ≤ D) (enough : manyCopies X Y n D K)
    (cover : coversEnds n (D + 1 - K) S) (seen : reads X Y n f S) :
    copyAt X Y n f := by
  obtain ⟨H, h, valid⟩ := enough
  obtain ⟨d, hd, e, he, lt, gap, lf, rt⟩ :=
    close_pair H D K f h (fun i hi => (valid i hi).1) two ok
  apply span_test (B := (↑(D + 1 - K) : Int)) (valid d hd).2 (valid e he).2
      (by omega) (by omega) (by omega) (by omega)
  exact fun i l r test => seen i l r (cover i l r test)

end DiscreteTheory.Rows
