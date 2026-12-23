/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.S1

/-! # Separation: Initial Indices -/

public section

open MeasureTheory Set

namespace PLaplace.Paper.lem_separation

/-- `lem:separation#initial-indices`: extend the retained densities by
zero at the original indices before the diagonal starts. -/
theorem initial_indices {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hKd : Pairwise (Function.onFun Disjoint K))
    (f g : ℕ → (Fin n → ℝ) → ℝ) (j₀ : ℕ) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    let N := separationNbhd P Ω K hK hKd
    ∃ fHat : ℕ → (Fin n → ℝ) → ℝ,
      (∀ j, j₀ ≤ j → fHat j = g j) ∧
      ∀ j, j < j₀ →
        fHat j = 0 ∧ MemLp (fHat j) ⊤ μΩ ∧
        (∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧
          ∀ᵐ x ∂μΩ, x ∉ C → fHat j x = 0) ∧
        (∀ x, (0 ≤ max (fHat j x) 0 ∧ max (fHat j x) 0 ≤ max (f j x) 0) ∧
          (0 ≤ max (-fHat j x) 0 ∧ max (-fHat j x) 0 ≤ max (-f j x) 0)) ∧
        (P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), fHat j x = 0) ∧
        (∀ i x, x ∈ Subtype.val '' N i → 0 ≤ separationSign i * fHat j x) := by
  dsimp only
  refine ⟨fun j => if j₀ ≤ j then g j else 0, fun j hj => ite_eq_left hj, ?_⟩
  intro j hj
  dsimp only
  rw [ite_eq_right (not_le.mpr hj)]
  refine ⟨rfl, MemLp.zero, ⟨∅, isCompact_empty, empty_subset _, by simp⟩, ?_, ?_, ?_⟩
  · intro x
    simp only [Pi.zero_apply, neg_zero, max_self, le_refl, true_and]
    exact ⟨le_max_right _ _, le_max_right _ _⟩
  · simp
  · simp

end PLaplace.Paper.lem_separation

end
