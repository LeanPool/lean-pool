/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A binary generator with several cycles

A fork and a chain of selectors route one branch to each cycle. A zero sink supplies a
reference block for the comparison.
-/

@[expose] public section

namespace FactorBound.Binary
open Witness

variable {t : ℕ} (p : Fin t → ℕ)

/-- The initial state, fork, sink, selectors and cycle positions. -/
abbrev State := Option (Option (Option (Fin t ⊕ (Σ i : Fin t, ZMod (p i)))))

/-- The absorbing state with output false. -/
abbrev sink : State p := some (some none)

/-- The state at one specified position on a selected cycle. -/
abbrev wheel (i : Fin t) (z : ZMod (p i)) : State p :=
  some (some (some (.inr ⟨i, z⟩)))

/-- Use the next selector when present and otherwise enter the sink. -/
def route (j : ℕ) : State p :=
  if h : j < t then some (some (some (.inl ⟨j, h⟩))) else sink p

/-- A comb of selectors. Left enters the current wheel. Right advances
to the next selector, and beyond the last selector it reaches the sink. -/
def step : State p → Fin 2 → State p
  | none, d => if d = 0 then none else some none
  | some none, d => if d = 0 then route p 0 else sink p
  | some (some none), _ => sink p
  | some (some (some (.inl i))), d =>
    if d = 0 then wheel p i (-(↑(i.val + 1) : ZMod (p i))) else route p (i.val + 1)
  | some (some (some (.inr ⟨i, z⟩))), _ => wheel p i (z - 1)

/-- Only a cycle at its zero position emits true. -/
def light : State p → Bool
  | some (some (some (.inr ⟨_, z⟩))) => decide (z = 0)
  | _ => false

/-- The binary generator state at a natural-number address. -/
abbrev node := locate (le_refl 2) none (step p)

/-- The binary sequence read from the generator. -/
def seq (x : ℕ) := light p (node p x)

lemma generate (hp : ∀ i, 2 ≤ p i) :
    ∃ (q : Fin ((∑ i, p i) + t + 3))
      (δ : Fin ((∑ i, p i) + t + 3) → Fin 2 → Fin ((∑ i, p i) + t + 3))
      (τ : Fin ((∑ i, p i) + t + 3) → Bool), Generates (seq p) q δ τ := by
  have : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  have card : Fintype.card (State p) = (∑ i, p i) + t + 3 := by
    simp only [State, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_sigma, ZMod.card]
    omega
  exact realize (le_refl 2) none (step p) rfl (light p) (Fintype.equivFinOfCardEq card)

/-- Every continuation of the given length has output false. -/
def clear : ℕ → State p → Prop
  | 0, s => light p s = false
  | r + 1, s => clear r (step p s 0) ∧ clear r (step p s 1)

lemma sink_clear (r : ℕ) : clear p r (sink p) := by
  induction r with
  | zero => rfl
  | succ r ih => exact ⟨ih, ih⟩

lemma wheel_clear (i : Fin t) (z : ZMod (p i)) (r : ℕ) :
    clear p r (wheel p i z) ↔ z ≠ (r : ZMod (p i)) := by
  induction r generalizing z with
  | zero => simp [clear, light]
  | succ r ih =>
    change (clear p r (wheel p i (z - 1)) ∧ clear p r (wheel p i (z - 1))) ↔ _
    rw [and_self, ih, Nat.cast_succ, ne_eq, sub_eq_iff_eq_add]

lemma route_clear (r j : ℕ) (depth : t ≤ j + r) :
    clear p r (route p j) ↔ ∀ i : Fin t, j ≤ i.val → (↑(j + r) : ZMod (p i)) ≠ 0 := by
  induction r generalizing j with
  | zero =>
    have hj : ¬ j < t := by omega
    rw [route, dite_eq_right hj]
    exact iff_of_true (sink_clear p 0) (fun i h => by omega)
  | succ r ih =>
    by_cases hj : j < t
    · let a : Fin t := ⟨j, hj⟩
      rw [route, dite_eq_left hj]
      change (clear p r (wheel p a (-(↑(j + 1) : ZMod (p a)))) ∧
        clear p r (route p (j + 1))) ↔ _
      have H : (-(↑(j + 1) : ZMod (p a))) ≠ (r : ZMod (p a)) ↔
          (↑(j + (r + 1)) : ZMod (p a)) ≠ 0 := by
        rw [show j + (r + 1) = j + 1 + r by omega, Nat.cast_add (j + 1) r, ne_eq,
          neg_eq_iff_add_eq_zero]
      rw [wheel_clear, H, ih (j + 1) (by omega), show j + 1 + r = j + (r + 1) by omega]
      constructor
      · rintro ⟨here, later⟩ i h
        by_cases e : i = a
        · subst i; exact here
        · exact later i (by have : i.val ≠ j := fun he => e (Fin.ext he); omega)
      · intro all
        exact ⟨all a le_rfl, fun i h => all i (by omega)⟩
    · rw [route, dite_eq_right hj]
      exact iff_of_true (sink_clear p _) (fun i h => by omega)

lemma next (x : ℕ) (d : Fin 2) : node p (x * 2 + d.val) = step p (node p x) d :=
  locate_next (le_refl 2) none (step p) rfl x d

lemma half (x r : ℕ) :
    (∀ u < 2 ^ (r + 1), seq p (x * 2 ^ (r + 1) + u) = false) ↔
    (∀ u < 2 ^ r, seq p ((x * 2 + 0) * 2 ^ r + u) = false) ∧
    (∀ u < 2 ^ r, seq p ((x * 2 + 1) * 2 ^ r + u) = false) := by
  rw [pow_succ', ← Nat.mul_assoc, Nat.add_zero, Nat.succ_mul (x * 2) (2 ^ r)]
  constructor
  · intro h
    exact ⟨fun u hu => h u (by omega), fun u hu => by rw [Nat.add_assoc]; exact h _ (by omega)⟩
  · rintro ⟨L, R⟩ u hu
    by_cases c : u < 2 ^ r
    · exact L u c
    · have he := R (u - 2 ^ r) (by omega)
      rw [Nat.add_assoc, Nat.add_sub_of_le (by omega)] at he
      exact he

lemma block_clear (x r : ℕ) :
    (∀ u < 2 ^ r, seq p (x * 2 ^ r + u) = false) ↔ clear p r (node p x) := by
  induction r generalizing x with
  | zero => simp [clear, seq]
  | succ r ih =>
    rw [half, ih, ih, clear, ← next, ← next]
    rfl

lemma roots : node p 2 = route p 0 ∧ node p 3 = sink p := by
  have h1 : node p 1 = some none := by
    have e := next p 0 1
    rw [show node p 0 = none from locate_zero _ _ _] at e
    exact e
  have h2 := next p 1 0
  have h3 := next p 1 1
  rw [h1] at h2 h3
  exact ⟨h2, h3⟩

lemma binary_test (r : ℕ) (hr : t ≤ r) :
    (∀ u < 2 ^ r, seq p (2 * 2 ^ r + u) = seq p (3 * 2 ^ r + u)) ↔
    ∀ i : Fin t, (r : ZMod (p i)) ≠ 0 := by
  have right := (block_clear p 3 r).mpr (by rw [(roots p).2]; exact sink_clear p r)
  have left := block_clear p 2 r
  rw [(roots p).1, route_clear p r 0 (by omega)] at left
  simp only [Nat.zero_add, Nat.zero_le, forall_const] at left
  exact (iff_of_eq (by
    apply propext
    constructor
    · intro h u hu
      exact (h u hu).trans (right u hu)
    · intro h u hu
      exact (h u hu).trans (right u hu).symm)).trans left

end FactorBound.Binary
