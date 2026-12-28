/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexLinear
public import LeanPool.PuncturedSimplex.SimplexFlipRank

/-! Covering radius and geometric boundary tests at the linear deletion threshold. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {q : ℕ}

open Classical in
/-- This is just the nonempty geometric part of the boundary description.
The translating form and the actual set of flipped columns are included. -/
def boundaryFlips (g : I → V) (y : I → ZMod 2) : Prop :=
  ∃ (a : Form V) (F : Finset V), F ⊆ univ.image g ∧
    (∀ i, y i = a (g i) ↔ g i ∈ F) ∧
    flipHull (missing g ∪ F) = ⊤ ∧
    (F.card = 1 ∨ (F.card = 2 ∧ (∑ x ∈ missing g, x) ∈ flipHull F))

/-- Combining the reduction to two flips with the geometric tests. The
radius statement now includes exactly rank minus one omitted points. -/
theorem linear_flip_boundary (pg : projective g)
    (big : 15 ≤ Module.finrank (ZMod 2) V)
    (few : (missing g).card + 1 ≤ Module.finrank (ZMod 2) V)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) :
    radius g q ∧ ∀ y, reaches g q y ↔ opposite g y ∨
      ((missing g).card + 1 = Module.finrank (ZMod 2) V ∧ boundaryFlips g y) := by
  have l : (missing g).card + 1 + 2 * q = Fintype.card I := by omega
  have fewT : (missing g).card < Module.finrank (ZMod 2) V := by omega
  refine ⟨radius_of_two_flips pg l fewT (by omega) ?_, fun y => ?_⟩
  · intro y far
    obtain ⟨a, F, inc, eq, b⟩ := linear_control pg y far len.ge big few
    refine ⟨a, F, inc, ?_, eq⟩
    rcases b with h | h
    · omega
    · exact h.2
  · constructor
    · intro far
      obtain ⟨a, F, inc, eq, b⟩ := linear_control pg y far len.ge big few
      by_cases zero : F.card = 0
      · left
        refine ⟨a, fun i h => ?_⟩
        have hF := (eq i).mp h
        rw [card_eq_zero.mp zero] at hF
        exact notMem_empty _ hF
      obtain ⟨threshold, small⟩ := b.resolve_left zero
      right
      refine ⟨threshold, a, F, inc, eq, ?_⟩
      rcases (show F.card = 1 ∨ F.card = 2 by omega) with one | two
      · exact ⟨(flip_one_span_iff pg l inc one eq).mp far, Or.inl one⟩
      · obtain ⟨cover, sum⟩ := (flip_two_span_iff pg l fewT inc two eq).mp far
        exact ⟨cover, Or.inr ⟨two, sum⟩⟩
    · rintro (opp | ⟨_, a, F, inc, eq, cover, b⟩)
      · exact opposite_reaches pg opp len
      · rcases b with one | ⟨two, sum⟩
        · exact (flip_one_span_iff pg l inc one eq).mpr cover
        · exact (flip_two_span_iff pg l fewT inc two eq).mpr ⟨cover, sum⟩

private theorem flip_size_bound {r : ℕ} (hr : 4 ≤ r) : 2 * r + 4 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem flip_threshold_len (pg : projective g) {r : ℕ}
    (rank : Module.finrank (ZMod 2) V = r) (hr : 4 ≤ r) (omitted : (missing g).card = r - 1) :
    2 * (2 ^ (r - 1) - r) + (missing g).card + 1 = Fintype.card I ∧ 2 ≤ 2 ^ (r - 1) - r := by
  have c := missing_count pg
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V), rank, ZMod.card] at c
  have e : 2 ^ r = 2 ^ (r - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
  have p := flip_size_bound hr
  omega

/-- Arbitrary projective columns in rank r at the exact puncturing threshold. -/
theorem flip_threshold_complete (pg : projective g) {r : ℕ}
    (rank : Module.finrank (ZMod 2) V = r) (hr : 15 ≤ r) (omitted : (missing g).card = r - 1) :
    radius g (2 ^ (r - 1) - r) ∧
    ∀ y, reaches g (2 ^ (r - 1) - r) y ↔ opposite g y ∨ boundaryFlips g y := by
  have threshold : (missing g).card + 1 = Module.finrank (ZMod 2) V := by omega
  have len := (flip_threshold_len pg rank (by omega) omitted).1
  obtain ⟨rad, iff⟩ := linear_flip_boundary pg (by omega) threshold.le len
  refine ⟨rad, fun y => ?_⟩
  exact (iff y).trans (or_congr Iff.rfl (and_iff_right threshold))

end
end ThreeWeight.General.IntegralWalsh
