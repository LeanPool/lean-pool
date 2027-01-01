/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardFirstExit

/-! # A common decreasing origin interval for an amplitude range -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set
noncomputable section

private theorem power_series_initial_error (M s : ℝ) (hM : 1 ≤ M)
    (hs : 0 ≤ s) (hsmall : M * s ≤ 1 / 2) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ M ^ (n + 1)) :
    |(∑' n, f n * s ^ n) - f 0| ≤ 2 * M ^ 2 * s := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let r := M * s
  let g := fun n : ℕ => f (n + 1) * s ^ (n + 1)
  let G := fun n : ℕ => M ^ 2 * s * r ^ n
  have hr₀ : 0 ≤ r := mul_nonneg hM₀ hs
  have hr₁ : r < 1 := hsmall.trans_lt (by norm_num)
  have hG : Summable G := (summable_geometric_of_lt_one hr₀ hr₁).mul_left _
  have hcap (n : ℕ) : ‖g n‖ ≤ G n := by
    dsimp only [g, G, r]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs _)]
    calc
      _ ≤ M ^ (n + 2) * s ^ (n + 1) := mul_le_mul_of_nonneg_right (hf (n + 1)) (pow_nonneg hs _)
      _ = _ := by rw [pow_add, pow_succ s, mul_pow]; ring
  have hn : Summable (fun n => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hcap hG
  have hfSum : Summable (fun n => f n * s ^ n) := (summable_nat_add_iff 1).mp hn.of_norm
  have hsplit : f 0 + (∑' n, g n) = ∑' n, f n * s ^ n := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one, g] using hfSum.sum_add_tsum_nat_add 1
  rw [← hsplit, add_sub_cancel_left]
  have hrecip : (1 - r)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ (sub_pos.mpr hr₁)).mpr (by linarith only [show r ≤ 1 / 2 from hsmall])
  calc
    _ = ‖∑' n, g n‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∑' n, ‖g n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, G n := hn.tsum_le_tsum hcap hG
    _ = M ^ 2 * s * (1 - r)⁻¹ := by dsimp only [G]; rw [tsum_mul_left,
      tsum_geometric_of_lt_one hr₀ hr₁]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrecip (by positivity)).trans_eq (by ring)

private theorem shifted_coefficient_cap (M : ℝ) (hM : 1 ≤ M) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ M ^ (n + 1)) (n : ℕ) :
    |((n : ℝ) + 1) * f (n + 1)| ≤ (2 * M ^ 2) ^ (n + 1) := by
  have hn : (n : ℝ) + 1 ≤ 2 ^ (n + 1) := by
    have h : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
    exact_mod_cast h
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  calc
    _ ≤ 2 ^ (n + 1) * M ^ (n + 2) := mul_le_mul hn (hf (n + 1)) (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ (n + 1) * M ^ (2 * (n + 1)) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hM (by omega)) (by positivity)
    _ = _ := by rw [mul_pow, pow_mul]

/-- A single launch radius works across a compact range bounded away
    from zero. Each shot stays positive and decreases at every smaller
    positive radius. This supplies uniform control of the origin part
    of a first-exit witness. -/
theorem choquard_uniform_decreasing_origin (m M : ℝ) (hm : 0 < m) (hM : 1 ≤ M) :
    ∃ t₀ : ℝ, (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1 ∧
      ∀ a ∈ Icc m M, ∀ t ≤ t₀, choquardShotDecreasing a t₀ t := by
  let N := 2 * M ^ 2
  have hN : 1 ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hMN : M ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hNN : N ≤ N ^ 2 := by nlinarith only [hN, sq_nonneg (N - 1)]
  have hN₂ : 0 < N ^ 2 := by positivity
  let S := min (1 / (4 * N ^ 2)) (m / (48 * N ^ 2))
  have hS : 0 < S := lt_min (by positivity) (by positivity)
  have hS1 : N ^ 2 * S ≤ 1 / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * N ^ 2 by positivity)).mp
      (show S ≤ 1 / (4 * N ^ 2) from min_le_left _ _)
    linarith only [hh]
  have hS2 : N ^ 2 * S ≤ m / 48 := by
    have hh := (le_div_iff₀ (show 0 < 48 * N ^ 2 by positivity)).mp
      (show S ≤ m / (48 * N ^ 2) from min_le_right _ _)
    linarith only [hh]
  let t₀ := Real.log S / 2
  have ht₀ : (Real.exp t₀) ^ 2 = S := by
    rw [pow_two, ← Real.exp_add, show t₀ + t₀ = Real.log S by dsimp only [t₀]; ring,
      Real.exp_log hS]
  have hOrigin : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1 := by
    change (2 * N ^ 2) * (Real.exp t₀) ^ 2 < 1
    rw [ht₀]
    linarith only [hS1]
  refine ⟨t₀, hOrigin, fun a ha t ht => ?_⟩
  have ha₀ : 0 < a := hm.trans_le ha.1
  have haM : |a| ≤ M := by rw [abs_of_pos ha₀]; exact ha.2
  let s := (Real.exp t) ^ 2
  have hs : 0 < s := sq_pos_of_pos (Real.exp_pos _)
  have hsS : s ≤ S := (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht) 2).trans_eq ht₀
  have hsN : N * s ≤ 1 / 2 := by
    have hh := (mul_le_mul_of_nonneg_right hNN hs.le).trans
      ((mul_le_mul_of_nonneg_left hsS hN₂.le).trans hS1)
    linarith only [hh]
  have hsM : M * s ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hMN hs.le).trans hsN
  have hsmall : M * |s| < 1 := by rw [abs_of_pos hs]; exact hsM.trans_lt (by norm_num)
  let c := fun n => (choquardOriginCoeff a n).1
  let U := fun r => (choquardOriginSeries a r).1
  let W := fun r => (choquardOriginSeries a r).2
  let d := fun n : ℕ => ((n : ℝ) + 1) * c (n + 1)
  have hc n : |c n| ≤ M ^ (n + 1) := (choquard_origin_coeff_bound a M hM haM n).1
  have hu₀ : U 0 = a := congrArg Prod.fst (choquard_origin_series_at_zero a)
  have hw₀ : W 0 = 0 := congrArg Prod.snd (choquard_origin_series_at_zero a)
  have hc₀ : c 0 = a := by simp [c, choquardOriginCoeff]
  have hd₀ : d 0 = -a / 6 := by
    have hd := (choquard_origin_series_derivatives a M hM haM 0 (by simp)).1.deriv
    have hsum : (∑' n : ℕ, d n * (0 : ℝ) ^ n) = d 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [hn]
    have hv : deriv U 0 = d 0 := hd.trans hsum
    have he := (choquard_origin_shooting_equations a M 0 hM haM (by simp)).1
    change 4 * 0 * deriv (deriv U) 0 + 6 * deriv U 0 = (W 0 - 1) * U 0 at he
    rw [hu₀, hw₀, hv] at he
    linarith only [he]
  have hBudget : N ^ 2 * s ≤ m / 48 := (mul_le_mul_of_nonneg_left hsS hN₂.le).trans hS2
  have hBudgetM : M ^ 2 * s ≤ m / 48 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hM) hMN 2) hs.le).trans hBudget
  have hU := abs_le.mp (power_series_initial_error M s hM hs.le hsM c hc)
  change -(2 * M ^ 2 * s) ≤ U s - c 0 ∧ U s - c 0 ≤ 2 * M ^ 2 * s at hU
  rw [hc₀] at hU
  have hpos : 0 < U s := by linarith only [hU.1, hBudgetM, ha.1, hm]
  have hD := abs_le.mp (power_series_initial_error N s hN hs.le hsN d
    (shifted_coefficient_cap M hM c hc))
  have hDer : deriv U s = ∑' n, d n * s ^ n :=
    (choquard_origin_series_derivatives a M hM haM s hsmall).1.deriv
  have hdec : deriv U s < 0 := by
    rw [← hDer, hd₀] at hD
    linarith only [hD.2, hBudget, ha.1, hm]
  obtain ⟨hreach, heq⟩ := choquard_maximal_matches_origin a M t₀ hM haM hOrigin ht
  refine ⟨hreach, ?_⟩
  rw [heq]
  exact ⟨hpos, mul_neg_of_pos_of_neg (mul_pos (by norm_num) hs) hdec⟩

end
end C19SchrodingerPoisson
