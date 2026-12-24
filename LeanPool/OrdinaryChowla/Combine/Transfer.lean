/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Upper
public import LeanPool.OrdinaryChowla.Law.Swap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning a common prediction to the quotient grid

On a multiple of p, the common upper prediction has been given the sign
opposite to the fitted upper word. The negative sign of a prime therefore
restores the original prediction at the lower scale.
-/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {σ : Type*} {P H p T F : ℕ} {B K t τ θ : ℝ} {Y C : Obs}
  {W : ℕ → ℝ} {Z : ℕ → ℕ → σ} {A : σ → ℕ → Fin (P * H) → ℝ} {u : Cut}

/-- Normalized mean weighted discrepancy after dilation by a prime. -/
def lowCost (u : Cut) (T P : ℕ) (W : ℕ → ℝ) (Y C : Obs) : ℝ :=
  (𝔼 p ∈ primes P, I u (16 * T) (fun X n => W n * |Y X n - C X (p * n)|)) / (T : ℝ)

private theorem mass_pull (u : Cut) (hp : p ∈ primes P)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n) (hwp : ∀ n, W (p * n) = W n)
    (hY : Bdd Y) (hC : Bdd C) (T : ℕ) :
    P * I u (16 * T) (fun X n => W n * (C X (p * n) + Y X (p * n)) ^ 2) ≤
      I u (T * P * 32) (fun X n => mark p n * W n * (C X n + Y X n) ^ 2) := by
  obtain ⟨⟨hl, hu⟩, hp'⟩ := mem_primes.mp hp
  have hB := hW.mul ((hC.add hY).sq.comp (p * ·))
  have htime : p * (16 * T) ≤ T * P * 32 := by
    linarith only [Nat.mul_le_mul_right T hu.le]
  have hm : Bdd (fun _ n => mark p n) := bdd_mark p 0
  refine le_trans ?_ (I_prefix u htime ((hm.mul hW).mul (hC.add hY).sq) fun X n =>
    mul_nonneg (mul_nonneg (mark_nonneg _ _) (hw _)) (sq_nonneg _))
  simp only [mark, ite_mul, zero_mul]
  rw [I_dilate u (16 * T) (fun X n => (p : ℝ) * W n * (C X n + Y X n) ^ 2) hp'.pos]
  simp only [hwp, mul_assoc]
  rw [I_const_mul u (16 * T) _ hB]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (I_nonneg u (16 * T) hB fun X n => mul_nonneg (hw n) (sq_nonneg _))

private theorem young (x y z τ : ℝ) :
    τ * |x - y| ≤ τ ^ 2 + (y + z) ^ 2 + (z + x) ^ 2 := by
  have h := sq_nonneg (2 * τ - |x - y|)
  have he := sq_abs (x - y)
  linarith only [h, he, sq_nonneg (x + y + 2 * z), sq_nonneg (y + z), sq_nonneg (z + x)]

private theorem low_cost_prime (hP : 0 < P) (hp : p ∈ primes P)
    (hY : Fit u F Y (t ^ 2)) (hF : T * P * 32 ≤ F) (hC : UnitBound C)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (hwp : ∀ n, W (p * n) = W n)
    (hm : I u (16 * T) (fun _ n => W n) ≤ (16 * T : ℝ)) (τ : ℝ) :
    τ * I u (16 * T) (fun X n => W n * |Y X n - C X (p * n)|) ≤
      τ ^ 2 * (16 * T : ℝ) + I u (T * P * 32) (fun X n =>
        mark p n * W n * (C X n + Y X n) ^ 2) / P + B * (4 * t ^ 2) := by
  have hB := (hw 0).1.trans (hw 0).2
  have hp' := (mem_primes.mp hp).2
  have htime : p * (16 * T) ≤ F := by
    apply le_trans _ hF
    linarith only [Nat.mul_le_mul_right T (mem_primes.mp hp).1.2.le]
  have hcov : I u (16 * T) (fun X n => (Y X (p * n) + Y X n) ^ 2) ≤ 4 * t ^ 2 := by
    simpa only [sqerr, L_prime hp', neg_one_mul, sub_neg_eq_add]
      using hY.covariance hp'.pos htime
  have h₁ := hW.mul (hY.bound.bdd.sub (hC.bdd.comp (p * ·))).abs
  have h₂ := (bdd_const (τ ^ 2)).mul hW
  have h₃ := hW.mul ((hC.bdd.add hY.bound.bdd).sq.comp (p * ·))
  have h₄ := ((hY.bound.bdd.comp (p * ·)).add hY.bound.bdd).sq
  have h₅ := (bdd_const B).mul h₄
  have hpt := I_mono u (16 * T) ((bdd_const τ).mul h₁) ((h₂.add h₃).add h₅) (by
    intro X n
    linarith only [mul_le_mul_of_nonneg_left (young (Y X n) (C X (p * n)) (Y X (p * n)) τ) (hw n).1,
      mul_le_mul_of_nonneg_right (hw n).2 (sq_nonneg (Y X (p * n) + Y X n))])
  rw [I_const_mul _ _ _ h₁, I_add _ _ (h₂.add h₃) h₅, I_add _ _ h₂ h₃,
    I_const_mul _ _ _ hW, I_const_mul _ _ _ h₄] at hpt
  have hmass := mass_pull u hp hW (fun n => (hw n).1) hwp hY.bound.bdd hC.bdd T
  rw [mul_comm (P : ℝ), ← le_div_iff₀ (Nat.cast_pos.mpr hP : (0 : ℝ) < P)] at hmass
  exact hpt.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) hmass)
    (mul_le_mul_of_nonneg_left hcov hB))

/-- The bound is linear in the upper squared error, which can then be
averaged over all the prefix data before fixing a tolerance. -/
theorem low_cost_le (hP : 0 < P) (hT : 0 < T) (hs : (primes P).Nonempty)
    (hY : Fit u F Y (t ^ 2)) (hF : T * P * 32 ≤ F) (hC : UnitBound C)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (hwp : ∀ p ∈ primes P, ∀ n, W (p * n) = W n)
    (hm : I u (16 * T) (fun _ n => W n) ≤ (16 * T : ℝ)) (τ : ℝ) :
    τ * lowCost u T P W Y C ≤ 16 * τ ^ 2 + (1 / (T * P : ℝ)) *
      I u (T * P * 32) (fun X n => markMean P X n * W n * (C X n + Y X n) ^ 2) + 4 * B * t ^ 2 := by
  have h := expect_le_expect (s := primes P) (fun _ hp =>
    low_cost_prime hP hp hY hF hC hW hw (hwp _ hp) hm τ)
  simp only [expect_add_distrib, expect_const hs, ← mul_expect, ← expect_div] at h
  have hZ (p : ℕ) : Bdd (fun X n => mark p n * W n * (C X n + Y X n) ^ 2) :=
    ((bdd_mark p 0).mul hW).mul (hC.bdd.add hY.bound.bdd).sq
  rw [← I_expect u (T * P * 32) (primes P)
    (fun p X n => mark p n * W n * (C X n + Y X n) ^ 2) (fun p _ => hZ p)] at h
  have hB := (hw 0).1.trans (hw 0).2
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  unfold lowCost
  simp only [markMean, expect_mul]
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg T)).trans ?_
  rw [add_div]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · exact (div_le_self (by positivity) hT').trans_eq (by ring)

/-- Combination at one fixed prefix. The sign is chosen so that C on the
prime multiples predicts Y on the lower scale. -/
theorem Decodes.lower [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hT : 0 < T) (hs : (primes P).Nonempty)
    (hY : Fit u F Y (t ^ 2)) (hF : T * P * 32 ≤ F)
    (hwp : ∀ p ∈ primes P, ∀ n, W (p * n) = W n)
    (hm : I u (16 * T) (fun _ n => W n) ≤ (16 * T : ℝ))
    (hK : 0 < K) (hBK : 4 * B ≤ K) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 3) (τ : ℝ) :
    ∃ (C : Obs) (D : Finset (Fin (P * H) → ℝ)),
      UnitBound C ∧ Slides (P * H) C D ∧ D.card ≤ P * H * (Fintype.card σ) ^ 2 ∧
      τ * lowCost u T P W Y C ≤ 16 * τ ^ 2 + 8 * before u T P H W Z A Y +
        64 * penalty P (Fintype.card σ) B K θ + 4 * B * t ^ 2 := by
  obtain ⟨C, D, hC, hD, hcard, hcost⟩ := h.upper hP hH hs hY.bound.bdd hK hBK hθ hθ' u (T * P * 32)
  refine ⟨C, D, hC, hD, hcard, ?_⟩
  refine (low_cost_le hP hT hs hY hF hC (h.weight_bdd hP hH)
    (h.weight_le hP hH) hwp hm τ).trans ?_
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ 1 / (T * P : ℝ) by positivity))) le_rfl).trans_eq ?_
  change _ = 16 * τ ^ 2 + 8 * (1 / (T * P : ℝ) * I u (T * P * 32) (rowLoss P H W Z A Y)) +
    64 * penalty P (Fintype.card σ) B K θ + 4 * B * t ^ 2
  push_cast
  field_simp
  ring

end Chowla.Combine
