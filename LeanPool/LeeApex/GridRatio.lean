/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Density
public import LeanPool.LeeApex.Grid

/-! Compare the two logarithmic densities using the size of the grid and its edge bounds. -/

@[expose] public section

namespace Apex.Grid

open Real

private theorem order_log (k : ℕ) :
    log (order k (4 ^ k) : ℝ) = ((k : ℝ) ^ 2 + k + 1) * log 4 := by
  unfold order
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_pow]
  ring

private theorem ratio_le {A B x y z : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hy : y < 0)
    (hx : x ≤ -(A * z)) (h : -(B * z) ≤ y) : A / B ≤ x / y := by
  rw [le_div_iff_of_neg hy]
  refine hx.trans ?_
  convert mul_le_mul_of_nonneg_left h (div_nonneg hA hB.le) using 1
  rw [mul_neg, ← mul_assoc, div_mul_cancel₀ _ hB.ne']

theorem ratio {k : ℕ} (hk : 3 ≤ k) (G : Host (order k (4 ^ k))) (hu : Uniform 4 G)
    (hl : (4 ^ k) ^ (2 * k) ≤ G.card * (4 ^ k) ^ 3) (he : G.card ≤ (4 ^ k) ^ (2 * k))
    (hp : 0 < homCount G) (hc : homCount G ≤ G.card * 4 ^ 9) :
    ∃ s ∈ ratios, ((7 : ℝ) * k ^ 2 + 9 * k) / (2 * (k : ℝ) ^ 2 + 7 * k + 4) ≤ s := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn : 0 < (order k (4 ^ k) : ℝ) := by unfold order; positivity
  have hp' : 0 < (homCount G : ℝ) := by exact_mod_cast hp
  have hc' : (homCount G : ℝ) ≤ (G.card : ℝ) * 4 ^ 9 := by exact_mod_cast hc
  have hg : 0 < (G.card : ℝ) := by
    by_contra! h
    exact (hp'.trans_le hc').not_ge (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
  have hl' := log_le_log (by positivity)
    (show ((4 : ℝ) ^ k) ^ (2 * k) ≤ (G.card : ℝ) * (4 ^ k) ^ 3 by exact_mod_cast hl)
  have he' := log_le_log hg (show (G.card : ℝ) ≤ (4 ^ k) ^ (2 * k) by exact_mod_cast he)
  have ht := log_le_log hp' hc'
  rw [log_mul hg.ne' (by positivity)] at hl' ht
  simp only [log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl' he' ht
  have hd : 0 < density G := by unfold density; positivity
  have hd' : log (density G) = log 24 + log (G.card : ℝ) -
      4 * (((k : ℝ) ^ 2 + k + 1) * log 4) := by
    rw [density, log_div (by positivity) (by positivity), log_mul (by positivity) hg.ne',
      log_pow, order_log, Nat.cast_ofNat]
  have hneg : log (density G) < 0 := by
    have h24 := log_le_log (by norm_num) (show (24 : ℝ) ≤ 4 ^ 3 by norm_num)
    rw [log_pow, Nat.cast_ofNat] at h24
    have h4 : 0 < log 4 := log_pos (by norm_num)
    have h1 := mul_pos hk0 h4
    have h2 := mul_nonneg (sq_nonneg (k : ℝ)) h4.le
    linarith only [hd', h24, he', h4, h1, h2]
  refine ⟨_, ⟨_, G, hu, hd, (log_neg_iff hd).mp hneg, rfl⟩,
    ratio_le (z := log 4) (by positivity) (by positivity) hneg ?_ ?_⟩
  · rw [triangleDensity, log_div hp'.ne' (by positivity), log_pow, order_log, Nat.cast_ofNat]
    linarith only [ht, he']
  · linarith only [hd', hl', log_nonneg (show (1 : ℝ) ≤ 24 by norm_num)]

end Apex.Grid
