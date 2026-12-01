/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Lean.Elab.Tactic.Omega

/-! # Nonduplicating endpoint charges for disjoint periodic markers -/

@[expose] public section

namespace ART

/-- Disjoint copies of a marker have at most one strict crossing of any
fixed cut. A copy touching the cut belongs to one of its adjacent pieces. -/
theorem periodic_marker_crossing_cut_card_le_one (N start p len cut : ℕ)
    (hlen : len ≤ p) :
    ((Finset.range N).filter (fun k =>
      start + k * p < cut ∧ cut < start + k * p + len)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hiCut := (Finset.mem_filter.mp hi).2
  have hjCut := (Finset.mem_filter.mp hj).2
  by_contra hne
  by_cases hij : i ≤ j
  · have hmul := Nat.mul_le_mul_right p (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hmul := Nat.mul_le_mul_right p (show j + 1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Split actual full marker copies across one cut and charge at most one
crossing copy. The inequality does not count a touching endpoint twice. -/
theorem periodic_marker_count_across_cut_le (N start p len low cut high : ℕ)
    (hlen : len ≤ p) :
    ((Finset.range N).filter (fun k => low ≤ start + k * p ∧
      start + k * p + len ≤ high)).card ≤
    ((Finset.range N).filter (fun k => low ≤ start + k * p ∧
      start + k * p + len ≤ cut)).card +
    ((Finset.range N).filter (fun k => cut ≤ start + k * p ∧
      start + k * p + len ≤ high)).card + 1 := by
  classical
  let S := (Finset.range N).filter (fun k => low ≤ start + k * p ∧
    start + k * p + len ≤ high)
  let A := (Finset.range N).filter (fun k => low ≤ start + k * p ∧
    start + k * p + len ≤ cut)
  let B := (Finset.range N).filter (fun k => cut ≤ start + k * p ∧
    start + k * p + len ≤ high)
  let C := (Finset.range N).filter (fun k => start + k * p < cut ∧
    cut < start + k * p + len)
  change S.card ≤ A.card + B.card + 1
  have hsub : S ⊆ (A ∪ B) ∪ C := by
    intro k hk
    have h := Finset.mem_filter.mp hk
    by_cases hleft : start + k * p + len ≤ cut
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨h.1, h.2.1, hleft⟩))))
    by_cases hright : cut ≤ start + k * p
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨h.1, hright, h.2.2⟩))))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨h.1, by omega, by omega⟩))
  have hcard := Finset.card_le_card hsub
  have hab := Finset.card_union_le A B
  have habc := Finset.card_union_le (A ∪ B) C
  have hcross : C.card ≤ 1 := periodic_marker_crossing_cut_card_le_one N start p len cut hlen
  omega

/-- Two literal cuts cost at most two crossing markers in total. -/
theorem periodic_marker_count_three_parts_le (N start p len low cut₁ cut₂ high : ℕ)
    (hlen : len ≤ p) :
    ((Finset.range N).filter (fun k => low ≤ start + k * p ∧
      start + k * p + len ≤ high)).card ≤
    ((Finset.range N).filter (fun k => low ≤ start + k * p ∧
      start + k * p + len ≤ cut₁)).card +
    ((Finset.range N).filter (fun k => cut₁ ≤ start + k * p ∧
      start + k * p + len ≤ cut₂)).card +
    ((Finset.range N).filter (fun k => cut₂ ≤ start + k * p ∧
      start + k * p + len ≤ high)).card + 2 := by
  have hwhole := periodic_marker_count_across_cut_le N start p len low cut₂ high hlen
  have hleft := periodic_marker_count_across_cut_le N start p len low cut₁ cut₂ hlen
  omega

end ART
