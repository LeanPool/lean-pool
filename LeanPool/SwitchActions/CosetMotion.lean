/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.Switch

/-!
# Minimum motion in a fixed direction

For a color-preserving switch, each moved point brings its whole coset into the support.
A single coset attains the lower bound when the direction is nonzero.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G]
variable (two : ∀ x : G, x + x = 0)

include two in
lemma cancel_two (x y : G) : x + y = 0 ↔ x = y :=
  ⟨fun e => add_right_cancel (e.trans (two y).symm), fun h => h.symm ▸ two y⟩

open scoped Classical in
/-- Membership in the translate of the subgroup by the negative of the given point. -/
def onBlock (H : AddSubgroup G) (a x : G) : Bool := decide (x + a ∈ H)

open scoped Classical in
theorem block_valid (A : G → C) (u a : G) (hh : ∀ x : G, x + x = 0) :
    Preserves A (flip u (onBlock (spanAt A u) a)) := by
  apply (criterion hh _ _ _).mpr
  intro v hv x
  simp only [onBlock, add_right_comm x v a]
  have eq : x + a + v ∈ spanAt A u ↔ x + a ∈ spanAt A u :=
    ⟨fun h => by simpa only [shift_twice hh] using (spanAt A u).add_mem h hv,
      fun h => (spanAt A u).add_mem h hv⟩
  simp only [eq]

variable [Fintype G]

open scoped Classical in
/-- The support of a self-map of a finite group. -/
def moved (π : G → G) : Finset G := Finset.univ.filter (fun x => π x ≠ x)

open scoped Classical in
lemma move_flip {u : G} (nz : u ≠ 0) (f : G → Bool) {x : G} :
    x ∈ moved (flip u f) ↔ f x = true := by
  cases e : f x <;> simp [moved, flip, e, nz]

open scoped Classical in
include two in
lemma block_card (H : AddSubgroup G) {u : G} (nz : u ≠ 0) (a : G) :
    (moved (flip u (onBlock H a))).card = Fintype.card H := by
  rw [Fintype.card_subtype]
  apply Finset.card_bij (fun x _ => x + a)
  · intro x hx
    simpa [onBlock] using (move_flip nz _).mp hx
  · intro x _ y _ eq
    exact add_right_cancel eq
  · intro x hx
    refine ⟨x + a, (move_flip nz _).mpr ?_, shift_twice two x a⟩
    simpa [onBlock, shift_twice two] using hx

open scoped Classical in
include two in
lemma block_size (A : G → C) {u : G} (nz : u ≠ 0) (a : G) :
    (moved (flip u (onBlock (spanAt A u) a))).card = Fintype.card (spanAt A u) :=
  block_card two (spanAt A u) nz a

open scoped Classical in
include two in
lemma moves_block (A : G → C) {u : G} (nz : u ≠ 0) (f : G → Bool)
    (good : Preserves A (flip u f)) {a : G} (ha : flip u f a ≠ a) :
    moved (flip u (onBlock (spanAt A u) a)) ⊆ moved (flip u f) := by
  intro x hx
  have mem : x + a ∈ spanAt A u := by simpa [onBlock] using (move_flip nz _).mp hx
  have eq := (criterion two A u f).mp good _ mem a
  rw [← add_assoc, add_right_comm a x a, two, zero_add] at eq
  exact (move_flip nz _).mpr (eq.trans ((move_flip nz _).mp (by simp [moved, ha])))

open scoped Classical in
include two in
/-- In this direction one coset minimizes motion among nontrivial color-preserving switches. -/
theorem minimum (A : G → C) {u : G} (nz : u ≠ 0) :
    IsLeast {n : ℕ | ∃ f : G → Bool, Preserves A (flip u f) ∧
      (∃ x, flip u f x ≠ x) ∧ (moved (flip u f)).card = n} (Fintype.card (spanAt A u)) := by
  constructor
  · refine ⟨onBlock (spanAt A u) 0, block_valid A u 0 two, ⟨0, ?_⟩, block_size two A nz 0⟩
    simp [onBlock, flip, nz]
  · rintro n ⟨f, h, ⟨x, hx⟩, rfl⟩
    rw [← block_size two A nz x]
    exact Finset.card_le_card (moves_block two A nz f h hx)

open scoped Classical in
include two in
/-- Each minimizing indicator selects one coset, with no prescribed representative. -/
theorem minimizers (A : G → C) {u : G} (nz : u ≠ 0) (f : G → Bool)
    (good : Preserves A (flip u f)) (live : ∃ a, flip u f a ≠ a) :
    (moved (flip u f)).card = Fintype.card (spanAt A u) ↔
      ∃ a, f = onBlock (spanAt A u) a := by
  constructor
  · intro hit
    obtain ⟨a, ha⟩ := live
    have eq := Finset.eq_of_subset_of_card_le (moves_block two A nz f good ha)
      (hit.trans (block_size two A nz a).symm).le
    refine ⟨a, ?_⟩
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [← move_flip nz, ← move_flip nz, eq]
  · rintro ⟨a, rfl⟩
    exact block_size two A nz a

end
end DiscreteTheory.Motion
