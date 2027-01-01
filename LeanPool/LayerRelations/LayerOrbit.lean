/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.OrbitSize
public import LeanPool.LayerRelations.Paper

/-!
# Classifying all repetitions of coded block relations

Period classification for literal list substitutions.
-/

@[expose] public section

namespace NP13

variable {Q C : Type} {k : ℕ}

theorem columns (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → C) :
    ∃ f : Q → Fin k → Q, At φ h = LayerCount.Layer f h := by
  have rep (l : List Q) (a : l.length = k) : ∃ g : Fin k → Q, List.ofFn g = l := by
    subst k
    exact ⟨l.get, List.ofFn_get l⟩
  choose f hf using fun x => rep (φ x) (u x)
  have step : LayerCount.morphism f = List.flatMap φ := by
    funext w
    simp only [LayerCount.morphism, hf]
  refine ⟨f, ?_⟩
  funext r x y
  simp only [At, LayerCount.Layer, LayerCount.block_direct, step]

open LayerCount in
/-- Exact repetitions of the literal coded relations are precisely
    multiples of d at levels starting at s. Every common multiple of
    1 through binom(|Q|, 2) is a multiple of d. -/
theorem classify [Fintype Q] (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → C) :
    ∃ s d : ℕ, s ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 ∧
      0 < d ∧ R φ h = s + d ∧
      (∀ m : ℕ, (∀ q : ℕ, 0 < q → q ≤ (Fintype.card Q).choose 2 → q ∣ m) → d ∣ m) ∧
      ∀ (i e : ℕ), 0 < e → (At φ h i = At φ h (i + e) ↔ s ≤ i ∧ d ∣ e) := by
  classical
  obtain ⟨f, eq⟩ := columns φ u h
  obtain ⟨s, d, bd, pos, p, least, T, card, hit⟩ := least_pair f h
  have test (i e : ℕ) (he : 0 < e) : From f h i e ↔ s ≤ i ∧ d ∣ e := by
    constructor
    · intro per
      obtain ⟨si, _⟩ := least i e he per
      refine ⟨si, Nat.dvd_of_mod_eq_zero ?_⟩
      by_contra ne
      have short : From f h i (e % d) := by
        intro j hj
        have eq' := from_multiple p (j := j + e % d) (by omega) (e / d)
        rw [Nat.add_assoc, Nat.mod_add_div] at eq'
        exact (per j hj).trans eq'.symm
      exact (Nat.not_le.mpr (Nat.mod_lt e pos)) (least i _ (Nat.pos_of_ne_zero ne) short).2
    · rintro ⟨si, m, rfl⟩ j le
      exact from_multiple p (si.trans le) m
  have rng : Set.range (At φ h) = (T : Set (Q → Q → Prop)) := by
    rw [eq]
    ext w
    exact (hit w).symm
  refine ⟨s, d, bd, pos, ?_, ?_, ?_⟩
  · rw [R, rng, Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe, card]
  · intro m hm
    by_cases zero : m = 0
    · rw [zero]
      exact dvd_zero _
    suffices From f h (threshold Q) m from ((test _ _ (Nat.pos_of_ne_zero zero)).mp this).2
    intro r hr
    funext x y
    apply propext
    rw [exact_words, exact_words]
    exact common_shift f h hm hr x y
  · rw [eq]
    intro i e he
    exact Iff.trans ⟨fun a => once a, fun a => a _ le_rfl⟩ (test i e he)

end NP13
