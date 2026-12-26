/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.ExactLandau

/-!
# The maximum permutation order on one fewer letter

Public statement with the substitution applied literally. No machine, reachability witness, or
width relation is assumed.
-/

@[expose] public section

namespace NP13.Paper
variable {n : ℕ}

/-- Equality of the coded words after exactly r substitutions. -/
def level (φ : Fin n → List (Fin n)) (h : Fin n → Bool)
    (r : ℕ) (x y : Fin n) : Prop :=
  List.map h ((List.flatMap φ)^[r] [x]) = List.map h ((List.flatMap φ)^[r] [y])

theorem positive (n : ℕ) : 0 < landau n := by
  obtain ⟨σ, _, eq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Equiv.Perm (Fin n))) Finset.univ_nonempty orderOf
  unfold landau
  rw [eq]
  exact orderOf_pos σ

/-- A positive maximum permutation order is realized as the least
    eventual period. The raw number of distinct relations is at least
    that order. This is an existence assertion at each n and k. -/
theorem original (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ (φ : Fin n → List (Fin n)) (h : Fin n → Bool) (z : Fin n),
      (∀ x, (φ x).length = k) ∧
      (∃ u, φ z = z :: u) ∧
      (∀ x, ∃ r : ℕ, x ∈ (List.flatMap φ)^[r] [z]) ∧
      (h z = false ∧ ∃ x, h x = true) ∧
      0 < (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).sup orderOf ∧
      (∀ p : ℕ, (∃ s : ℕ, ∀ r, s ≤ r → ∀ x y,
        level φ h r x y ↔ level φ h (r + p) x y) ↔
        (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).sup orderOf ∣ p) ∧
      (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).sup orderOf ≤
        Nat.card (Set.range (level φ h)) := by
  obtain ⟨φ, h, z, unif, start, reach, colors, tail, low⟩ := exact_landau n k hn hk
  refine ⟨φ, h, z, unif, start, reach, colors, positive (n - 1), ?_, low⟩
  intro p
  apply Iff.trans _ (tail p)
  constructor
  · rintro ⟨s, per⟩
    refine ⟨s, ?_⟩
    intro r hr
    funext x y
    exact propext (per r hr x y)
  · rintro ⟨s, per⟩
    refine ⟨s, ?_⟩
    intro r hr x y
    exact Iff.of_eq (congrFun (congrFun (per r hr) x) y)

end NP13.Paper
