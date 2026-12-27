/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Generator
public import LeanPool.FactorComparisons.Live
public import LeanPool.FactorComparisons.PowerTests
public import LeanPool.FactorComparisons.Suffix
public import Mathlib.Data.Fintype.BigOperators

/-!
# Recovering the order of the two starting positions

The two orientations of each test yield distinct residuals because their first off-diagonal
successes point in opposite directions.
-/

@[expose] public section

namespace FactorBound.PowerTests
variable {s k : ℕ}

/-- An orientation and a code for the two starting positions. -/
abbrev Pair (s : ℕ) := Bool × Code s

/-- Address read on the first track after orientation. -/
def left (k : ℕ) (c : Pair s) := if c.1 then b k c.2 else a k c.2

/-- Address read on the second track after orientation. -/
def right (k : ℕ) (c : Pair s) := if c.1 then a k c.2 else b k c.2

/-- The two-track test in the specified order. -/
abbrev answer (k : ℕ) (c : Pair s) (l x y : ℕ) :=
  acceptsAt (k^l) (left k c) (right k c) (n k c.2) x y

lemma normal (k : ℕ) (c : Code s) (l x y : ℕ) :
    answer k (false, c) l x y ↔ test k c l x y := Iff.rfl

lemma flipped (k : ℕ) (c : Code s) (l x y : ℕ) :
    answer k (true, c) l x y ↔ test k c l y x := by
  simp only [answer, left, right, test, acceptsAt, ite_true]
  exact or_congr (and_congr eq_comm eq_comm) and_comm

lemma opposite (hk : 2 ≤ k) (c d : Code s)
    (same : ∀ l < s, ∀ x ≤ 1, ∀ y ≤ 1,
       answer k (false, c) l x y ↔ answer k (true, d) l x y) : False := by
  have u := same (tau c) (tau_lt _) 1 (by decide) 0 (by decide)
  have v := same (tau d) (tau_lt _) 0 (by decide) 1 (by decide)
  rw [normal, flipped, test10 hk, test01 hk] at u v
  have := bounds c
  have := bounds d
  omega

lemma unique_orientation (hk : 2 ≤ k) {c d : Pair s}
    (same : ∀ l < s, ∀ x ≤ 1, ∀ y ≤ 1,
       answer k c l x y ↔ answer k d l x y) : c = d := by
  rcases c with ⟨_|_, c⟩ <;> rcases d with ⟨_|_, d⟩
  · exact Prod.ext rfl (separate hk same)
  · exact (opposite hk c d same).elim
  · exact (opposite hk d c (fun l hl x hx y hy => (same l hl x hx y hy).symm)).elim
  · refine Prod.ext rfl (separate hk ?_)
    intro l hl x hx y hy
    exact (flipped k c l y x).symm.trans ((same l hl y hy x hx).trans (flipped k d l y x))

theorem two_sided (k s : ℕ) (hk : 2 ≤ k)
    (r : ℕ) (q : Fin r) (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (correct : ∀ w, accepts q f out w ↔ equalAt (mark (k ^ s)) (w.foldl extend initial)) :
    2 * (∑ u : Fin s, (u.val - 1) * (s - u.val) ^ 2) ≤ r := by
  have per (i : ℕ) : mark (k^s) (i+k^s) = mark (k^s) i := by
    exact decide_eq_decide.mpr (Nat.dvd_add_left (dvd_refl _))
  obtain ⟨δ, _, dec⟩ := Live.totalize hk _ (Nat.pow_pos (by omega)) per q f out correct
  have exists_word (c : Pair s) : ∃ w : List (Col k),
      w.foldl extend initial = ⟨fun i => if i then right k c else left k c, n k c.2⟩ :=
    encode hk _ _ _
  let word (c : Pair s) := Classical.choose (exists_word c)
  let atState (c : Pair s) := (word c).foldl δ q
  have read (c : Pair s) (l : ℕ) (hl : l < s)
      (x : ℕ) (hx : x ≤ 1) (y : ℕ) (hy : y ≤ 1) :
      out ((probe hk (s-l-1) x y hx hy).foldl δ (atState c)) = true ↔ answer k c l x y := by
    have e := dec (word c ++ probe hk (s-l-1) x y hx hy)
    rw [List.foldl_append] at e
    exact e.trans (probe_power hk _ (Classical.choose_spec (exists_word c))
      (n_pos hk c.2) hl x y hx hy)
  have inj : Function.Injective atState := by
    intro c d eq
    apply unique_orientation hk
    intro l hl x hx y hy
    rw [←read c l hl x hx y hy, ←read d l hl x hx y hy, eq]
  simpa only [Pair, Code, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_sigma, Fintype.card_fin, pow_two] using Fintype.card_le_of_injective atState inj

end FactorBound.PowerTests
