/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Mixed

/-! # Compression in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

open Classical in
theorem norm_sub (x y : ι → ℝ) :
    normSq (x - y) ≤ 2 * normSq x + 2 * normSq y := by
  unfold normSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

open Classical in
theorem norm_delta (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (delta σ x) ≤ 4 * normSq x := by
  have e : normSq (fun i => x (σ.symm i)) = normSq x :=
    Equiv.sum_comp σ.symm (fun i => x i ^ 2)
  refine (norm_sub x (fun i => x (σ.symm i))).trans ?_
  rw [e]
  exact le_of_eq (by ring)

variable [DecidableEq ι]

open Classical in
theorem shift_apply (σ : Equiv.Perm ι) (x : ι → ℝ) (i : ι) :
    (shift σ *ᵥ x) i = x (σ.symm i) := by
  simp [shift, mulVec, dotProduct, ← Equiv.symm_apply_eq]

open Classical in
theorem delta_apply (σ : Equiv.Perm ι) (x : ι → ℝ) :
    (1 - shift σ) *ᵥ x = delta σ x := by
  rw [sub_mulVec, one_mulVec]
  funext i
  simp only [Pi.sub_apply, shift_apply, delta]

open Classical in
/-- Average on the projected range. The component outside the range
costs only the leakage of a single step. All bounds are squared. -/
theorem buffered_average (P Q : Matrix ι ι ℝ) (idem : Q * P = P)
    (σ : Equiv.Perm ι) (j : ℕ) {c l : ℝ} (small : c ≤ 1 / 8)
    (run : ∀ i ≤ j, OpSq ((1 - shift (σ ^ i)) * P) c)
    (outer : ∀ i ≤ j, OpSq ((1 - shift (σ ^ i)) * Q) c)
    (leak : OpSq ((1 - Q) * shift σ * P) l) (x : ι → ℝ) :
    (j : ℝ) ^ 2 * normSq (delta σ (P *ᵥ x)) ≤
      (4 * c + 32 * (j : ℝ) ^ 2 * l) * normSq x := by
  let d := delta σ (P *ᵥ x)
  let y := ((1 - Q) * shift σ * P) *ᵥ x
  have eq : d = Q *ᵥ d - y := by
    have q : Q *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [mulVec_mulVec, idem]
    unfold d y
    rw [← delta_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      sub_mulVec, one_mulVec, mulVec_sub, q]
    funext i
    simp only [Pi.sub_apply]
    ring
  have power : ∀ i ≤ j, ∀ v, normSq (delta (σ ^ i) (Q *ᵥ v)) ≤ c * normSq v := by
    intro i hi v
    rw [← delta_apply, mulVec_mulVec]
    exact outer i hi v
  have mix : ∀ i < j, normSq (delta (σ ^ i) d) ≤ 2 * c * normSq d + 8 * l * normSq x := by
    intro i hi
    have r : delta (σ ^ i) d =
        delta (σ ^ i) (Q *ᵥ d) - delta (σ ^ i) y := by
      conv_lhs => rw [eq]
      funext a
      simp only [delta, Pi.sub_apply]
      ring
    rw [r]
    refine (norm_sub _ _).trans ?_
    have a := norm_delta (σ ^ i) y
    have b : normSq y ≤ l * normSq x := leak x
    linarith only [a, b, power i hi.le d]
  have last := run j le_rfl x
  rw [← mulVec_mulVec, delta_apply] at last
  have av := average_delta σ (P *ᵥ x) j last mix
  have bd := mul_le_mul_of_nonneg_right small
    (show 0 ≤ (j : ℝ) ^ 2 * normSq d by unfold normSq; positivity)
  change (j : ℝ) ^ 2 * normSq d ≤ _
  change (j : ℝ) ^ 2 * normSq d ≤ _ at av
  linarith only [av, bd]

open Classical in
theorem compression_average (P : Matrix ι ι ℝ) (idem : P * P = P)
    (σ : Equiv.Perm ι) (j : ℕ) {c l : ℝ} (small : c ≤ 1 / 8)
    (run : ∀ i ≤ j, OpSq ((1 - shift (σ ^ i)) * P) c)
    (leak : OpSq ((1 - P) * shift σ * P) l) (x : ι → ℝ) :
    (j : ℝ) ^ 2 * normSq (delta σ (P *ᵥ x)) ≤
      (4 * c + 32 * (j : ℝ) ^ 2 * l) * normSq x :=
  buffered_average P P idem σ j small run run leak x

end BGT.Local.Paths
