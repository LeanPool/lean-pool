/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Tactic.TypeStar
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exponential approximation
-/

@[expose] public section

namespace ExpAlpha

theorem prod_le_prod_aux {ι : Type*} (f g : ι → ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s ha ih h0 h1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi)))
      ((h0 a (Finset.mem_insert_self a s)).trans (h1 a (Finset.mem_insert_self a s)))

theorem norm_det_le_rank_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ρ κ : Fin n → ℝ)
    (h : ∀ r i, ‖M r i‖ ≤ ρ r * κ i) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * ((∏ r, ρ r) * ∏ i, κ i) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ (∏ r, ρ r) * ∏ i, κ i := by
    intro σ _
    have hs : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hs, norm_prod]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, (ρ (σ i) * κ i) :=
          prod_le_prod_aux _ _ Finset.univ (fun i _ => norm_nonneg _) (fun i _ => h (σ i) i)
      _ = (∏ i, ρ (σ i)) * ∏ i, κ i := Finset.prod_mul_distrib
      _ = (∏ r, ρ r) * ∏ i, κ i := by rw [Equiv.prod_comp σ ρ]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end ExpAlpha
