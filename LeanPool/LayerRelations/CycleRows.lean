/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.UniformRows
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# A binary machine on a family of cycles

A binary column machine on a family of rings and one extra state. At the first one-column, two
trajectories in the same ring merge.
-/

@[expose] public section

namespace NP13.Cycles
variable {I : Type} (q : I → ℕ) (next : I → I) (base : I)

/-- One start state and a separate cyclic group for each index. -/
abbrev State := Option ((i : I) × ZMod (q i))

/-- The state at position x in cycle i. -/
def slot (i : I) (x : ZMod (q i)) : State q := some ⟨i, x⟩

/-- Zero advances in the current cycle. One enters the next cycle at position zero. -/
def step : State q → Bool → State q
  | none, false => none
  | none, true => slot q (next base) 0
  | some ⟨i, x⟩, false => slot q i (x + 1)
  | some ⟨i, _⟩, true => slot q (next i) 0

/-- Mark the zero position in every cycle and leave the extra start unmarked. -/
def color : State q → Bool
  | none => false
  | some ⟨_, x⟩ => decide (x = 0)

/-- Use the two transitions of each state as its substitution row. -/
abbrev sub := binary (step q next base)

theorem at_ring (i : I) (n : ℕ) (x y : ZMod (q i)) :
    At (sub q next base) (color q) n (slot q i x) (slot q i y) ↔
    (x = -(n : ZMod (q i)) ↔ y = -(n : ZMod (q i))) := by
  induction n generalizing x y with
  | zero =>
    change [decide (x = 0)] = [decide (y = 0)] ↔ _
    simp
  | succ n ih =>
    rw [at_next]
    change (At (sub q next base) (color q) n (slot q i (x + 1)) (slot q i (y + 1)) ∧
      At (sub q next base) (color q) n (slot q (next i) 0) (slot q (next i) 0)) ↔ _
    rw [and_iff_left (by rfl), ih]
    simp only [eq_neg_iff_add_eq_zero, Nat.cast_succ, add_assoc, add_comm (1 : ZMod (q i))]

theorem at_base (n : ℕ) (x : ZMod (q base)) :
    At (sub q next base) (color q) n (slot q base x) none ↔ x ≠ -(n : ZMod (q base)) := by
  induction n generalizing x with
  | zero =>
    change [decide (x = 0)] = [false] ↔ _
    simp
  | succ n ih =>
    rw [at_next]
    change (At (sub q next base) (color q) n (slot q base (x + 1)) none ∧
      At (sub q next base) (color q) n (slot q (next base) 0) (slot q (next base) 0)) ↔ _
    rw [and_iff_left (by rfl), ih]
    simp only [ne_eq, eq_neg_iff_add_eq_zero, Nat.cast_succ, add_assoc,
      add_comm (1 : ZMod (q base))]

/-- A singleton class of a two-class partition is recognizable if there are
    at least three points. At cardinality two there can be two singletons. -/
theorem unique_marker {X : Type} [Fintype X] {x y : X} (big : 2 < Fintype.card X)
    (same : ∀ a b : X, (a = x ↔ b = x) ↔ (a = y ↔ b = y)) : x = y := by
  classical
  by_contra h
  have sub : (Finset.univ : Finset X) ⊆ {x, y} := by
    intro z _
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hz : z = x
    · exact Or.inl hz
    · have other : z = x ↔ y = x := iff_of_false hz (Ne.symm h)
      exact Or.inr (((same z y).mp other).mpr rfl)
  exact big.not_ge (by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card sub).trans Finset.card_le_two)

variable {q next base}
variable {n m : ℕ}

theorem base_recovers (le : n ≤ m)
    (eq : At (sub q next base) (color q) n = At (sub q next base) (color q) m) :
    q base ∣ m - n := by
  let x := -(n : ZMod (q base))
  have a := Iff.of_eq (congrFun (congrFun eq (slot q base x)) none)
  rw [at_base, at_base] at a
  have h : x = -(m : ZMod (q base)) := by
    by_contra ne
    exact a.mpr ne rfl
  exact (Nat.modEq_iff_dvd' le).mp
    ((ZMod.natCast_eq_natCast_iff n m (q base)).mp (neg_injective h))

theorem ring_recovers (i : I) (big : 2 < q i) (le : n ≤ m)
    (eq : At (sub q next base) (color q) n = At (sub q next base) (color q) m) :
    q i ∣ m - n := by
  let : NeZero (q i) := ⟨by omega⟩
  apply (Nat.modEq_iff_dvd' le).mp
  apply (ZMod.natCast_eq_natCast_iff n m (q i)).mp
  apply neg_injective
  apply unique_marker (by rw [ZMod.card]; exact big)
  intro x y
  have e := Iff.of_eq (congrFun (congrFun eq (slot q i x)) (slot q i y))
  rwa [at_ring, at_ring] at e

/-- If a two-cycle occurs, placing one such cycle at the base suffices. -/
theorem recover [Fintype I] [∀ i, NeZero (q i)]
    (pin : ∀ i, q i = 2 → q base = 2) (le : n ≤ m)
    (eq : At (sub q next base) (color q) n = At (sub q next base) (color q) m) :
    Finset.univ.lcm q ∣ m - n := by
  apply Finset.lcm_dvd
  intro i _
  by_cases h : 2 < q i
  · exact ring_recovers i h le eq
  by_cases two : q i = 2
  · rw [two, ← pin i two]
    exact base_recovers le eq
  · have pos := NeZero.ne (q i)
    rw [show q i = 1 by omega]
    exact one_dvd _

theorem period_dvd [Fintype I] [∀ i, NeZero (q i)]
    (pin : ∀ i, q i = 2 → q base = 2) {s d : ℕ}
    (per : ∀ t, s ≤ t → ∀ x y,
      Rel (step q next base) (color q) t x y ↔ Rel (step q next base) (color q) (t + d) x y) :
    Finset.univ.lcm q ∣ d := by
  have eq : At (sub q next base) (color q) s = At (sub q next base) (color q) (s + d) := by
    funext x y
    apply propext
    rw [at_iff_rel, at_iff_rel]
    exact per s (le_refl _) x y
  simpa only [Nat.add_sub_cancel_left] using recover pin (Nat.le_add_right s d) eq

theorem lower [Fintype I] [∀ i, NeZero (q i)]
    (next : I → I) (pin : ∀ i, q i = 2 → q base = 2) :
    Finset.univ.lcm q ≤ R (sub q next base) (color q) :=
  count_ge _ _ _ fun _ _ le eq => recover pin le eq

theorem size [Fintype I] (q : I → ℕ) [∀ i, NeZero (q i)] :
    Fintype.card (State q) = (∑ i, q i) + 1 := by
  simp only [State, Fintype.card_option, Fintype.card_sigma, ZMod.card]

end NP13.Cycles
