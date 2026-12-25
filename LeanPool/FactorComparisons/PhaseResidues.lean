/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

/-!
# Simultaneous phases on coprime cycles

The binary and arbitrary-base constructions both need to realize one residue on each cycle by
appending a single common number of zero columns.
-/

@[expose] public section

namespace FactorBound

variable {t : ℕ} (p : Fin t → ℕ)

/-- One residue for every cycle length. -/
abbrev Phases := ∀ i, ZMod (p i)

/-- The product need not be named when applying CRT inductively. -/
lemma common_multiple (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (i : Fin t) (s : Finset (Fin t)) (hi : i ∉ s) :
    ∃ d, (p i).Coprime d ∧ ∀ j ∈ s, p j ∣ d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.coprime_one_right _, by simp⟩
  | @insert j s _ ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨d, cd, hs⟩ := ih hi.2
    refine ⟨p j * d, (cop i j hi.1).mul_right cd, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with e | h
    · subst k; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (hs k h) _

lemma crt (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (target : Phases p) : ∃ r : ℕ, ∀ i, (r : ZMod (p i)) = target i := by
  have : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  have aux (s : Finset (Fin t)) : ∃ r : ℕ, ∀ i ∈ s, (r : ZMod (p i)) = target i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨d, cd, hs⟩ := common_multiple p cop i s hi
      obtain ⟨y, hy, hz⟩ := Nat.chineseRemainder cd (target i).val x
      refine ⟨y, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with e | h
      · subst j
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hy).trans (ZMod.natCast_zmod_val _)
      · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hz.of_dvd (hs j h))).trans (hx j h)
  simpa using aux Finset.univ

end FactorBound
