/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceOccurrenceLift
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact multiplicity of the original transformed recipient assignment -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace C173.Call47

/-- Once the single transformed leg has its recipient, the three
ordinary but distinct occurrences give exactly six permutations. -/
theorem nativeProfile_transformed_recipient_card (j : Fin 4) :
    Fintype.card {σ : Equiv.Perm (Fin 4) // σ 3 = j} = 6 := by
  have h : ∀ t : Fin 4, Fintype.card {σ : Equiv.Perm (Fin 4) // σ 3 = t} = 6 := by decide +kernel
  exact h j

private theorem force_single_center_sum (w : Fin 4 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), w (σ 3)) = 6*(∑ j, w j) := by
  rw [← Fintype.sum_fiberwise' (fun σ : Equiv.Perm (Fin 4) ↦ σ 3) w, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [nativeProfile_transformed_recipient_card]

/-- Sum over original recipient arrays, with exact factor (3!)⁴.
This is the center factorization used after expanding each true
adjacency covariance into its two original modal terms. -/
theorem nativeProfile_force_recipient_weight_sum (w : Fin 4 → Fin 4 → ℝ) :
    (∑ ρ : NativeProfileForceRecipients, ∏ i, w i (ρ i 3)) =
      (6:ℝ)^4 * ∏ i, ∑ j, w i j := by
  rw [← Fintype.prod_sum (fun i (σ : Equiv.Perm (Fin 4)) ↦ w i (σ 3))]
  simp_rw [force_single_center_sum]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]

end C173.Call47
