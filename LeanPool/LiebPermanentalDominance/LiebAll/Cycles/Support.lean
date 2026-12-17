/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Weights
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From support energy to a rounded cycle coefficient

The support energy is an average over permutations, with fixed points
excluded. This avoids a change of measure to conjugacy classes. The
Cauchy–Schwarz step, the scaled square bound and the integer square root
give an upper bound for the coefficient.
-/

public section

namespace LiebAll.Cycles

open Equiv Finset

/-- Absolute first moment at support `n` restricted to cycle count `k`. -/
@[expose] noncomputable def mass (n k : ℕ) (r : Perm (Fin n) → ℝ) : ℝ :=
  (∑ f : Class (Fin n) k, |r f.val|) / n.factorial

/-- Second moment at support `n` over all cycle counts. -/
@[expose] noncomputable def energy (n : ℕ) (r : Perm (Fin n) → ℝ) : ℝ :=
  (∑ f : Perm (Fin n) with ∀ y, f y ≠ y, r f ^ 2) / n.factorial

theorem mass_nonneg (n k : ℕ) (r : Perm (Fin n) → ℝ) : 0 ≤ mass n k r := by
  unfold mass
  positivity

theorem energy_nonneg (n : ℕ) (r : Perm (Fin n) → ℝ) : 0 ≤ energy n r := by
  unfold energy
  positivity

theorem mass_sq_le (n k : ℕ) (r : Perm (Fin n) → ℝ) :
    mass n k r ^ 2 ≤ energy n r * derangementCount n k / n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun f : Class (Fin n) k => |r f.val|) (fun _ => (1:ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
  have hsub : (∑ f : Class (Fin n) k, r f.val ^ 2) ≤
      ∑ f : Perm (Fin n) with ∀ y, f y ≠ y, r f ^ 2 := by
    refine sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_
      (fun _ _ => le_rfl) (fun f _ _ => sq_nonneg _)
    exact image_subset_iff.mpr fun f _ => mem_filter.mpr ⟨mem_univ _,f.property.1⟩
  rw [mass, energy, derangementCount, Nat.card_eq_fintype_card, div_pow]
  apply le_trans (div_le_div_of_nonneg_right h (sq_nonneg _))
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsub
    (Nat.cast_nonneg _)) (sq_nonneg _))
  exact le_of_eq (by field_simp)

/-- Algebraic identity behind the integer scaling, before rounding. -/
theorem weight_rescale (n k : ℕ) (hk : 2 * k ≤ n) {M : ℝ} (hM : 0 < M) :
    (M^2 / 8)^n * weight n k * ((8 / M^2)^k)^2 =
      (k.factorial : ℝ)^2 * (M^(n-2*k))^2 * derangementCount n k := by
  have hw : (weight n k : ℝ) * 8^(2*k) =
      8^n * (k.factorial : ℝ)^2 * derangementCount n k := by exact_mod_cast weight_spec n k
  calc
    _ = ((M^2)^n / (M^2)^(2*k)) *
        ((weight n k : ℝ) * 8^(2*k)) / 8^n := by
      rw [← pow_mul, mul_comm k 2, div_pow, div_pow]
      ring
    _ = _ := by
      rw [hw, div_eq_mul_inv ((M^2)^n), ← pow_sub₀ _ (by positivity : M^2 ≠ 0) hk, pow_right_comm]
      field_simp

/-- A bound on the scaled coefficient after rounding up the cost attached
to `k`. The scale and the matching factor may both be included in `V`. -/
theorem scaled_mass_sq_le (n k : ℕ) (r : Perm (Fin n) → ℝ) (hk : 2 * k ≤ n)
    {M V C : ℝ} (hM : 0 < M) (hV : 0 ≤ V) (hC : energy n r ≤ C)
    {c : ℕ} (hc : (8 / M ^ 2) ^ k * V ≤ c) :
    (V * k.factorial * M^(n-2*k) * mass n k r)^2 ≤
      C * (M^2/8)^n / n.factorial * (weight n k : ℝ) * (c : ℝ)^2 := by
  have hC' := (energy_nonneg n r).trans hC
  have h := mass_sq_le n k r
  have h' := h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans
  calc
    _ = C * (M^2/8)^n / n.factorial * (weight n k : ℝ) * ((8/M^2)^k * V)^2 := by
      rw [mul_pow ((8/M^2)^k)]
      have he := weight_rescale n k hk hM
      calc
        _ = C / n.factorial * V^2 *
            ((k.factorial : ℝ)^2 * (M^(n-2*k))^2 * derangementCount n k) := by ring
        _ = _ := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (by positivity)

/-- Integer square root of a rational upper bound, rounded up by adding one to the floor. -/
@[expose] def rootUp (a b : ℕ) : ℕ := Nat.sqrt (a / b) + 1

theorem rootUp_sq_ge (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (rootUp a b : ℝ)^2 := by
  have ht : a / b < (rootUp a b)^2 := Nat.lt_succ_sqrt' _
  have hn := (Nat.div_lt_iff_lt_mul hb).mp ht
  apply (div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr
  exact_mod_cast hn.le

/-- The upward-rounded square-root term used to sum support contributions in integer arithmetic. -/
@[expose] def roundedTerm (n k c u v : ℕ) : ℕ := rootUp (weight n k * c^2 * u) v

/-- The contribution of support `n` at cycle count `k` can be paid for by a
single integer when the two input bounds are rational. -/
theorem mass_le_roundedTerm (n k : ℕ) (r : Perm (Fin n) → ℝ) (hk : 2 * k ≤ n)
    {M V C : ℝ} (hM : 0 < M) (hV : 0 ≤ V) (hC : energy n r ≤ C)
    {c u v : ℕ} (hc : (8 / M ^ 2) ^ k * V ≤ c) (hv : 0 < v)
    (hcost : C * (M ^ 2 / 8) ^ n / n.factorial ≤ u / (v : ℝ)) :
    V * k.factorial * M^(n-2*k) * mass n k r ≤ roundedTerm n k c u v := by
  have hn := mass_nonneg n k r
  apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp
  apply (scaled_mass_sq_le n k r hk hM hV hC hc).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost
    (Nat.cast_nonneg _)) (sq_nonneg _)).trans
  apply le_trans _ (rootUp_sq_ge _ _ hv)
  simp only [Nat.cast_mul, Nat.cast_pow]
  exact le_of_eq (by ring)

end LiebAll.Cycles
