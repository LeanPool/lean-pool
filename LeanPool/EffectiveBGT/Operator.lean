/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Cutoff

/-! # Operator in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι]

/-- The squared Euclidean norm of a real vector on a finite index type. -/
def normSq (v : ι → ℝ) := ∑ i, v i ^ 2

/-- A bound on the squared Euclidean operator norm. -/
def OpSq (M : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ v, normSq (M *ᵥ v) ≤ c * normSq v

theorem op_of_mass {M : Matrix ι ι ℝ} {c : ℝ} (b : mass M ≤ c) : OpSq M c := by
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (show 0 ≤ normSq v by
    unfold normSq; positivity))
  unfold mass normSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq univ (M i) v
end BGT.Spectral

namespace BGT.Local
open Spectral
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

open Classical in
/-- §1 leakage in operator form, with the normalisation written out.
The cutoff is simultaneous over the 12-fold domain. -/
theorem operator_leakage (hK : 1 ≤ K.base) (h : L.Covered K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 24)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    ∃ t : ℝ, (D : ℝ)⁻¹ ≤ t ∧ t ≤ 2 * (D : ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1 - P) * shift σ * P) ((4 * (H K : ℝ) * (D : ℝ) ^ 3) ^ 2 *
          ((∑ i, (u i - u (σ i)) ^ 2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨t, lo, hi, p, s, b⟩ := leakage hK h u hu supp D hD
  refine ⟨t, lo, hi, p, s,?_⟩
  intro g hg
  obtain ⟨σ, ext, bd⟩ := b g hg
  exact ⟨σ, ext, op_of_mass bd⟩
end BGT.Local
