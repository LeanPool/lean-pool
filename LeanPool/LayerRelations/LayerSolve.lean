/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerOrbit
public import LeanPool.LayerRelations.PeriodPeel

/-!
# Solving the orbit problem from a comparison oracle

Exact computation of the least onset and period of the original substitution relations,
parameterized by a layer-equality test.
-/

@[expose] public section

namespace NP13

variable {Q C : Type} {k : ℕ}

/-- The two arguments of the comparison oracle are absolute layer indices.
    The two components of the result are the least onset and least period. -/
def solve (n : ℕ) (eqb : ℕ → ℕ → Bool) : ℕ × ℕ :=
  PeriodPeel.solve (n.choose 2) (max 1 (n - 2) * n.choose 2) eqb

/-- Full classification with the computed pair in place of existential
    witnesses. In particular the sum of the components equals R. -/
theorem solve_spec [Fintype Q] (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → C)
    (eqb : ℕ → ℕ → Bool)
    (ok : ∀ i j, eqb i j = true ↔ At φ h i = At φ h j) :
    let a := solve (Fintype.card Q) eqb
    a.1 ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 ∧
    0 < a.2 ∧ R φ h = a.1 + a.2 ∧
    (∀ m : ℕ, (∀ q : ℕ, 0 < q → q ≤ (Fintype.card Q).choose 2 → q ∣ m) → a.2 ∣ m) ∧
    ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i + e) ↔ a.1 ≤ i ∧ a.2 ∣ e) := by
  obtain ⟨s, d, bound, pos, card, dvd, rep⟩ := classify φ u h
  have exactPair : solve (Fintype.card Q) eqb = (s, d) := by
    apply PeriodPeel.solve_eq bound pos
    · exact dvd _ (fun _ hq le => Nat.dvd_factorial hq le)
    · intro i e he
      exact (ok _ _).trans (rep i e he)
  rw [exactPair]
  exact ⟨bound, pos, card, dvd, rep⟩

/-- Return just the number of distinct relations. -/
def solveR (n : ℕ) (eqb : ℕ → ℕ → Bool) : ℕ :=
  let a := solve n eqb
  a.1 + a.2

theorem solveR_eq [Fintype Q] (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → C)
    (eqb : ℕ → ℕ → Bool)
    (ok : ∀ i j, eqb i j = true ↔ At φ h i = At φ h j) :
    solveR (Fintype.card Q) eqb = R φ h :=
  (solve_spec φ u h eqb ok).2.2.1.symm

end NP13
