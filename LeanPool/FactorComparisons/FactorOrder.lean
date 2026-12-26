/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.WheelMaximum
public import LeanPool.FactorComparisons.Cost

/-!
# A simultaneous bound for fixed-base comparison

Each list of positive cycle lengths of sum at most m represents a permutation order after
adding fixed points. The same generator handles all these lists.
-/

@[expose] public section

namespace FactorBound

/-- One binary-output generator for each radix and size budget. Every partial
recognizer needs at least m² states and, for m ≥ 2, more states than the
order of any permutation of m letters, presented by its cycle lengths. -/
theorem above_landau (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ b ≤ m, ∃ (h : ℕ → Bool) (q : Fin b) (δ : Fin b → Fin k → Fin b) (τ : Fin b → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) →
        m ^ 2 ≤ n ∧
        ∀ (t : ℕ) (a : Fin t → ℕ), (∀ i, 0 < a i) → (∑ i, a i) ≤ m →
          Finset.univ.lcm a + (if 2 ≤ m then 1 else 0) ≤ n := by
  obtain ⟨B, ⟨b, hb, x, q, f, g, gen, hard⟩, sq, all⟩ := simultaneous k m hk hm
  refine ⟨b, hb, x, q, f, g, gen, ?_⟩
  intro n s move out h
  have bound : B ≤ n := hard _ _ _ _ h
  refine ⟨sq.trans bound, ?_⟩
  intro t a ha sum
  obtain ⟨S, large, cop, cost, e⟩ := reduce_cost a ha
  rw [← e]
  exact (all S ⟨large, cop⟩ (cost.trans sum)).trans bound

end FactorBound
