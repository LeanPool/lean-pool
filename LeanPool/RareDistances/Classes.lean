/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.K35Classes

/-!
Lemma 2.1: classes of `K_{3,5}` configurations.
The proof is in `K35GramPoly`, `K35GramConic`, `K35Gram` (at most five Gram matrices) and
`K35ClassesAux`, `K35Classes` (normalisation and counting).
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- **Lemma 2.1.** Configurations of three distinct points `p` and five
points `q`, no three of the `q`'s collinear, whose fifteen distances `|p i - q k|` lie in a
finite set `Λ`, form at most `C · #Λ^15` classes under direct isometries, for an absolute
constant `C` (the proof gives `C = 42`).

If the `p`'s are not collinear, the lengths determine five points, no three
collinear, that lie on the graph of a quadratic polynomial determined by the Gram matrix of
`(p 1 - p 0, p 2 - p 0)`; five such points lie on a unique conic, so the admissible inverse
Gram matrices lie on a line, on which they are roots of a nonzero polynomial of degree at
most five (`K35Gram.gram_finite`). If the `p`'s are collinear, the lengths determine the
`p`'s and each `q` up to reflection in their line. -/
theorem classes35 : ∃ C : ℕ, ∀ Λ : Finset ℝ,
    ∃ R : Finset ((Fin 3 → ℂ) × (Fin 5 → ℂ)), #R ≤ C * #Λ ^ 15 ∧
      ∀ (p : Fin 3 → ℂ) (q : Fin 5 → ℂ), Function.Injective p →
        (∀ i j k : Fin 5, i < j → j < k → cross (q j - q i) (q k - q i) ≠ 0) →
        (∀ i k, dist (p i) (q k) ∈ Λ) →
        ∃ G ∈ R, ∃ a b : ℂ, ‖a‖ = 1 ∧ (∀ i, p i = a * G.1 i + b) ∧
          (∀ k, q k = a * G.2 k + b) :=
  K35Classes.classes35

end RareDistances
