/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Data.Int.Interval
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainJourneyBudgetAux

/-!
# The journeys joining a chain of boxes (Part V, Proposition 7.1)

Source: Part V, Section 7.1 ("In each coordinate take the nearest grid levels at least one full
spacing below and above the whole search
square. Use their southwest and northeast corners as fixed endpoints. Between them travel through
the ordinary box minimizers from `p_z`
to `q_z` at the chosen sites, using the grid journeys between them. The separation `2S` ensures
forward order. The sum of the nominal
lengths of the journeys and their number are `O(L + S)` by addition in the two coordinates.").
Deterministic.
Grid lines are the integers `≡ c_k + S/2 (mod S)` (the sides of the squares of the translate `Λ_c`);
the box of the site `z` has
corners `p z = (z₁ - S/2, z₂ - S/2)`, `q z = (z₁ + S/2, z₂ + S/2)`. For `S ≥ 2` even there is `C`
(depending on `S` only) such that for
every translate `c`, corner `a ∈ ℝ²` and `L ≥ 0` there are aligned exterior corners `s₀, e` (the
nearest grid levels one spacing outside the
square `[a, a + L]²`) such that for every chain `l = [z₁, …, z_m]` of sites of the translate in the
square, with increments `≥ 2S` in
both coordinates, the `m + 1` journeys `s₀ → p z₁`, `q z_k → p z_{k+1}`, `q z_m → e` are forward on
aligned lines and
`∑ (d_J + 6) ≤ C (L + 1)` (`d_J` the sum of the two coordinate increments); also, for every `φ : ℤ ×
ℤ → ℝ`, the journeys telescope:
`∑_J (φ end - φ start) = φ e - φ s₀ - ∑_{z ∈ l} (φ (q z) - φ (p z))`.
Proof (elementary arithmetic on the list zip: consecutive increments `≥ 2S` give `m ≤ L/(2S) + 1`,
the total increment
telescopes to `(e - s₀) - m (S, S)`).
Used by `chainBoxExcess_lower`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The journeys joining a chain of boxes are forward, aligned, telescope, and have total budget
`O(L + S)` (Part V, Section 7.1).
-/
theorem chain_journey_budget (S : ℕ) (hS : 2 ≤ S) (hSe : Even S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
      ∃ s₀ e : ℤ × ℤ,
        (S : ℤ) ∣ s₀.1 - c.1 - ((S / 2 : ℕ) : ℤ) ∧ (S : ℤ) ∣ s₀.2 - c.2 - ((S / 2 : ℕ) : ℤ) ∧
        (S : ℤ) ∣ e.1 - c.1 - ((S / 2 : ℕ) : ℤ) ∧ (S : ℤ) ∣ e.2 - c.2 - ((S / 2 : ℕ) : ℤ) ∧
        ∀ l : List (ℤ × ℤ),
          l.Pairwise (fun u v => 2 * (S : ℤ) ≤ v.1 - u.1 ∧ 2 * (S : ℤ) ≤ v.2 - u.2) →
          (∀ z ∈ l, (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2 ∧
            a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L) →
          let starts : List (ℤ × ℤ) :=
            s₀ :: l.map (fun z => (z.1 + ((S / 2 : ℕ) : ℤ), z.2 + ((S / 2 : ℕ) : ℤ)))
          let ends : List (ℤ × ℤ) :=
            l.map (fun z => (z.1 - ((S / 2 : ℕ) : ℤ), z.2 - ((S / 2 : ℕ) : ℤ))) ++ [e]
          (∀ pr ∈ starts.zip ends,
            pr.1.1 ≤ pr.2.1 ∧ pr.1.2 ≤ pr.2.2 ∧
            (S : ℤ) ∣ pr.1.1 - c.1 - ((S / 2 : ℕ) : ℤ) ∧ (S : ℤ) ∣ pr.1.2 - c.2 - ((S / 2 : ℕ) : ℤ)
              ∧
            (S : ℤ) ∣ pr.2.1 - c.1 - ((S / 2 : ℕ) : ℤ) ∧ (S : ℤ) ∣ pr.2.2 - c.2 - ((S / 2 : ℕ) :
              ℤ)) ∧
          ((starts.zip ends).map
              fun pr => (((pr.2.1 - pr.1.1 : ℤ) : ℝ) + ((pr.2.2 - pr.1.2 : ℤ) : ℝ) + 6)).sum ≤
                C * (L + 1) ∧
          ∀ φ : ℤ × ℤ → ℝ,
            ((starts.zip ends).map fun pr => φ pr.2 - φ pr.1).sum =
              φ e - φ s₀ - (l.map fun z =>
                φ (z.1 + ((S / 2 : ℕ) : ℤ), z.2 + ((S / 2 : ℕ) : ℤ)) -
                  φ (z.1 - ((S / 2 : ℕ) : ℤ), z.2 - ((S / 2 : ℕ) : ℤ))).sum := by
  have hSh : (S : ℤ) = 2 * ((S / 2 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := hSe
    omega
  exact ChainJourneyBudgetAux.chain_journey_budget_aux S ((S / 2 : ℕ) : ℤ) hSh hS

end AhlbergHoffman.Strict.Improvement
