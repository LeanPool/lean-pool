/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetIndex
public import LeanPool.PuncturedSimplex.SimplexCosetHyperplane
public import LeanPool.PuncturedSimplex.SimplexCosetCodimTwo
import Mathlib.Tactic.Ring

/-!
# Exact numbers of farthest cosets at rank minus one punctures

The counting step is independent of the large-dimension reduction.
The final theorem `threshold_counts` applies both steps.
-/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {r q : ℕ}

open Classical in
/-- The rank of the puncture span and the sum of the punctures determine
the answer. There is always one coset contributed by the unchanged word. -/
def number (g : I → V) (r : ℕ) : ℕ :=
  let d := Module.finrank (ZMod 2) (flipHull (missing g))
  if d = r - 1 then 1 + 5 * 2 ^ (r - 2)
  else if d = r - 2 ∧ (∑ v ∈ missing g, v) = 0 then 1 + 3 * (2 ^ (r - 2)) ^ 2
  else 1

theorem only_empty (few : (missing g).card < Module.finrank (ZMod 2) V)
    (no : ¬ (Module.finrank (ZMod 2) (flipHull (missing g)) + 1 = Module.finrank (ZMod 2) V ∨
      (Module.finrank (ZMod 2) (flipHull (missing g)) + 2 = Module.finrank (ZMod 2) V ∧
        (∑ v ∈ missing g, v) = 0))) :
    masks g = {∅} := by
  ext F
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨inc, empty | nonempty⟩ := mem_masks.mp h
    · exact empty
    · exact (no ((boundaryFlips_iff few).mp
        ⟨encode g F 0, 0, F, inc, encode_iff g F 0, nonempty⟩)).elim
  · rintro rfl
    exact empty_mask _

private theorem card_binary (rank : Module.finrank (ZMod 2) V = r) :
    Fintype.card V = 2 ^ r := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, rank]

private theorem halves (hr : 2 ≤ r) :
    2 ^ r = 2 ^ (r - 1) * 2 ∧ 2 ^ (r - 1) = 2 ^ (r - 2) * 2 := by
  constructor
  · rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  · rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]

/-- The purely geometric count is valid as soon as the ambient rank
is at least three and fewer than r points are omitted. -/
theorem masks_card (rank : Module.finrank (ZMod 2) V = r) (hr : 3 ≤ r)
    (few : (missing g).card < r) :
    (masks g).card = number g r := by
  have small : (missing g).card < Module.finrank (ZMod 2) V := by omega
  obtain ⟨h1, h2⟩ := halves (r := r) (by omega)
  unfold number
  dsimp only
  split
  next dim =>
    have e := masks_hyper small (by omega) (by omega)
    rw [outside_card, card_binary rank, dim] at e
    omega
  next no1 =>
    split
    next h =>
      obtain ⟨dim, zero⟩ := h
      have e := masks_two small (by omega) zero
      rw [outside_card, card_binary rank, dim, show r - 2 + 1 = r - 1 by omega] at e
      have eq : (2 ^ r - 2 ^ (r - 2)) * (2 ^ r - 2 ^ (r - 1)) = 2 * (3 * (2 ^ (r - 2)) ^ 2) := by
        rw [show 2 ^ r - 2 ^ (r - 2) = 3 * 2 ^ (r - 2) by omega,
          show 2 ^ r - 2 ^ (r - 1) = 2 * 2 ^ (r - 2) by omega]
        ring
      rw [eq] at e
      omega
    next no2 =>
      rw [only_empty small _, card_singleton]
      rintro (dim | ⟨dim, zero⟩)
      · omega
      · exact no2 ⟨by omega, zero⟩

/-- Transfer any proof of the geometric boundary description to both
cardinality formulas. In particular improvements to the large-rank
bound do not require repeating the enumeration. -/
theorem counts_of_boundary (pg : projective g)
    (rank : Module.finrank (ZMod 2) V = r) (hr : 3 ≤ r)
    (few : (missing g).card < r) (len : 2 * q + (missing g).card + 1 = Fintype.card I)
    (wide : 4 ≤ q) (rule : ∀ y, reaches g q y ↔ opposite g y ∨ boundaryFlips g y) :
    (cosets g q).card = number g r ∧
    (words g q).card = 2 ^ r * number g r := by
  have e := counts_of_rule pg len wide rule
  rw [masks_card rank hr few, card_binary rank] at e
  exact e

private theorem quarter_room (hr : 4 ≤ r) : 2 * r + 8 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Exact covering radius, number of farthest cosets without identifying
coordinate permutations, and number of farthest words. -/
theorem threshold_counts (pg : projective g)
    (rank : Module.finrank (ZMod 2) V = r) (hr : 15 ≤ r)
    (omitted : (missing g).card = r - 1) :
    radius g (2 ^ (r - 1) - r) ∧
    (cosets g (2 ^ (r - 1) - r)).card = number g r ∧
    (words g (2 ^ (r - 1) - r)).card = 2 ^ r * number g r := by
  obtain ⟨rad, rule⟩ := flip_threshold_complete pg rank hr omitted
  have len := (flip_threshold_len pg rank (by omega) omitted).1
  have bound := quarter_room (r := r) (by omega)
  have half := (halves (r := r) (by omega)).1
  exact ⟨rad, counts_of_boundary pg rank (by omega) (by omega) len (by omega) rule⟩

end
end ThreeWeight.General.IntegralWalsh.Farthest
