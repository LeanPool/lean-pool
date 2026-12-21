/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite label blocks for Airy line ensembles

This pointwise label-block lemma supports the finite-configuration transport
for the application of Dauvergne–Virág Proposition 5.4 in Corollary 5.6.
-/

@[expose] public section

open Filter Set

namespace PathLaws.LastPassage

/-- Pointwise label-block lemma supporting transport for the application of
Dauvergne–Virág, Proposition 5.4, in Corollary 5.6. For a decreasing sequence
tending to `-∞`, the labels in a compact interval form a contiguous finite
block. The sequence eventually lies at or below `b` and strictly below `a`,
giving first indices `p` and `q`. Minimality and antitonicity characterize the
two tails. Since `x q < a ≤ b`, minimality of `p` gives `p ≤ q`. The block
may be empty. The first-index argument is
from the hosted Kimi Low draft; this local integration is run `r1-luna-first`.
-/
theorem exists_interval_label_block {x : ℕ → ℝ} (hx : Antitone x)
    (hbot : Tendsto x atTop atBot) {a b : ℝ} (hab : a ≤ b) :
    ∃ p q : ℕ, p ≤ q ∧
      (∀ j, x j ≤ b ↔ p ≤ j) ∧
      (∀ j, x j < a ↔ q ≤ j) ∧
      ∀ j, x j ∈ Icc a b ↔ p ≤ j ∧ j < q := by
  -- The limit gives eventual values at most b and strictly below a.
  have hb_event : ∀ᶠ n : ℕ in atTop, x n ≤ b :=
    (tendsto_atBot.1 hbot) b
  have ha_event : ∀ᶠ n : ℕ in atTop, x n < a := by
    filter_upwards [(tendsto_atBot.1 hbot) (a - 1)] with n hn
    linarith
  -- Each eventual bound yields an actual witness, so both first indices exist.
  obtain ⟨nb, hnb⟩ := eventually_atTop.1 hb_event
  obtain ⟨na, hna⟩ := eventually_atTop.1 ha_event
  have hbex : ∃ n, x n ≤ b := ⟨nb, hnb nb le_rfl⟩
  have haex : ∃ n, x n < a := ⟨na, hna na le_rfl⟩
  -- Choose the first upper and strict lower threshold indices.
  let p := Nat.find hbex
  let q := Nat.find haex
  have hpq : p ≤ q := by
    apply Nat.find_min' hbex
    exact (Nat.find_spec haex).le.trans hab
  -- The first-index property and antitonicity characterize both tails.
  have hpb : ∀ j, x j ≤ b ↔ p ≤ j := by
    intro j
    constructor
    · exact fun hj => Nat.find_min' hbex hj
    · intro hpj
      exact (hx hpj).trans (Nat.find_spec hbex)
  have hqa : ∀ j, x j < a ↔ q ≤ j := by
    intro j
    constructor
    · exact fun hj => Nat.find_min' haex hj
    · intro hqj
      exact lt_of_le_of_lt (hx hqj) (Nat.find_spec haex)
  -- Translate the two tails into membership in the interval block.
  refine ⟨p, q, hpq, hpb, hqa, ?_⟩
  intro j
  rw [mem_Icc]
  constructor
  · rintro ⟨haj, hjb⟩
    refine ⟨(hpb j).1 hjb, ?_⟩
    apply lt_of_not_ge
    intro hqj
    exact (not_lt_of_ge haj) ((hqa j).2 hqj)
  · rintro ⟨hpj, hjq⟩
    refine ⟨?_, (hpb j).2 hpj⟩
    apply le_of_not_gt
    intro hja
    exact (not_le_of_gt hjq) ((hqa j).1 hja)

end PathLaws.LastPassage
