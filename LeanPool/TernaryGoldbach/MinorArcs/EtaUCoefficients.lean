/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Helfgott.SupNorms
public import LeanPool.TernaryGoldbach.MinorArcs.BaseGap
public import LeanPool.TernaryGoldbach.MinorArcs.EtaU

/-!
# Coefficients of the exponential sum weighted by `η_*`

The sum is written in terms of `etaU` at scale `x / κ`. A coprime restriction
loses at most `6.2 K log q + 1` when the square of the scale is at most `2^K`.
-/

@[expose] public section

open Real Set MeasureTheory Filter FourierTransform
open scoped ArithmeticFunction.vonMangoldt
open TernaryGoldbach (expTsum)

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (S etaStar κ)

open TernaryGoldbach.Helfgott (eta2 phi mellinConv)

theorem etaU_eq_mellinConv {u : ℝ} (hu : 0 < u) : etaU u = mellinConv eta2 phi u := by
  unfold etaU; rw [mellinConv_eq_swap _ _ hu]

theorem abs_etaU_le_const {u : ℝ} (hu : 0 < u) : |etaU u| ≤ 6.2 := by
  rw [etaU_eq_mellinConv hu]; exact Helfgott.abs_mellinConv_eta2_phi_le_const u

theorem abs_etaU_le_gauss {u : ℝ} (hu : 0 < u) : |etaU u| ≤ 144 * u ^ 2 * rexp (-u ^ 2 / 2) := by
  rw [etaU_eq_mellinConv hu]; exact Helfgott.abs_mellinConv_eta2_phi_le hu.le

/-- `n³ e^{-n/2} ≤ 384 e^{-n/4}`. -/
theorem cube_mul_exp_le (t : ℝ) (ht : 0 ≤ t) : t ^ 3 * rexp (-t / 2) ≤ 384 * rexp (-t / 4) := by
  have h := Real.pow_div_factorial_le_exp (x := t / 4) (by positivity) 3
  norm_num [Nat.factorial] at h
  have e1 : rexp (-t / 4) = rexp (t / 4) * rexp (-t / 2) := by rw [← Real.exp_add]; ring_nf
  rw [e1]
  have := Real.exp_pos (-t / 2)
  nlinarith

theorem sum_noncoprime_le {y : ℝ} (hy : 1e25 ≤ y) {q K : ℕ} (hq : 1 ≤ q) (hK : y ^ 2 ≤ 2 ^ K) :
    ∑' n, ‖((Λ n * etaU (n / y) : ℝ) : ℂ) - coprimePart q (fun n => ((Λ n * etaU (n / y) : ℝ) : ℂ))
      n‖
      ≤ 6.2 * K * Real.log q + 1 := by
  have hy0 : 0 < y := by linarith
  set c : ℕ → ℂ := fun n => ((Λ n * etaU (n / y) : ℝ) : ℂ)
  set g : ℕ → ℝ := fun n => ‖c n - coprimePart q c n‖ with hg
  set g₁ : ℕ → ℝ := fun n => if n ∈ (q ^ K).divisors then 6.2 * Λ n else 0
  set g₂ : ℕ → ℝ := fun n => 55296 / y ^ 2 * rexp (-(n : ℝ) / 4)
  have hgeom : Summable fun n : ℕ => rexp (-(n : ℝ) / 4) := by
    have := Real.summable_exp_neg_nat.comp_injective (show Function.Injective (fun n : ℕ => n) from
      fun a b h => h)
    have h := (Real.summable_pow_mul_exp_neg_nat_mul 0 (show (0 : ℝ) < 1 / 4 by norm_num))
    refine h.congr fun n => ?_
    simp only [pow_zero, one_mul]; ring_nf
  have hs₁ : Summable g₁ := summable_of_ne_finset_zero (s := (q ^ K).divisors)
    (fun n hn => by simp only [g₁, hn, ite_false])
  have hs₂ : Summable g₂ := hgeom.mul_left _
  have hpt : ∀ n, g n ≤ g₁ n + g₂ n := by
    intro n
    have hg2 : 0 ≤ g₂ n := by positivity
    have hg1 : 0 ≤ g₁ n := by
      simp only [g₁]; split_ifs
      · exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    by_cases hc : Nat.Coprime n q
    · have : g n = 0 := by
        simp only [hg, coprimePart]; rw [ite_eq_left (c := Nat.Coprime n q) hc, sub_self, norm_zero]
      rw [this]; linarith
    have hgn : g n = Λ n * |etaU (n / y)| := by
      simp only [hg, coprimePart, hc, ite_false, sub_zero, c, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hgn]
    by_cases hΛ : Λ n = 0
    · rw [hΛ, zero_mul]; linarith
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hΛ
      · exact h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    by_cases hny : (n : ℝ) ≤ y ^ 2
    · -- `n ∣ q^K`
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpq : p ∣ q := by
        by_contra h
        exact hc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
      have hkK : k ≤ K := by
        have h1 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast hp.two_le) k
        have h2 : (2 : ℝ) ^ k ≤ 2 ^ K := by push_cast at hny; linarith
        exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
      have hdvd : p ^ k ∣ q ^ K := (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkK)
      have hmem : p ^ k ∈ (q ^ K).divisors :=
        Nat.mem_divisors.2 ⟨hdvd, pow_ne_zero _ (by omega)⟩
      have : g₁ (p ^ k) = 6.2 * Λ (p ^ k) := by simp only [g₁, hmem, ite_true]
      rw [this]
      have := abs_etaU_le_const (u := ((p ^ k : ℕ) : ℝ) / y) (by positivity)
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := p ^ k)]
    · -- the Gaussian tail
      push Not at hny
      have hu : 0 < (n : ℝ) / y := by positivity
      have h1 := abs_etaU_le_gauss hu
      have hsq : (n : ℝ) ≤ ((n : ℝ) / y) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
      have h2 : rexp (-((n : ℝ) / y) ^ 2 / 2) ≤ rexp (-(n : ℝ) / 2) := Real.exp_le_exp.2 (by
        linarith)
      have hΛn : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have h3 := cube_mul_exp_le n hn0.le
      calc Λ n * |etaU (n / y)| ≤ n * (144 * ((n : ℝ) / y) ^ 2 * rexp (-(n : ℝ) / 2)) := by
            refine mul_le_mul hΛn (h1.trans ?_) (abs_nonneg _) hn0.le
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 144 / y ^ 2 * ((n : ℝ) ^ 3 * rexp (-(n : ℝ) / 2)) := by field_simp
        _ ≤ 144 / y ^ 2 * (384 * rexp (-(n : ℝ) / 4)) := by gcongr
        _ = g₂ n := by simp only [g₂]; ring
        _ ≤ g₁ n + g₂ n := by linarith
  have hs : Summable g := (hs₁.add hs₂).of_nonneg_of_le (fun n => norm_nonneg _) hpt
  calc ∑' n, g n ≤ ∑' n, (g₁ n + g₂ n) := Summable.tsum_le_tsum hpt hs (hs₁.add hs₂)
    _ = ∑' n, g₁ n + ∑' n, g₂ n := hs₁.tsum_add hs₂
    _ ≤ 6.2 * K * Real.log q + 1 := by
        have e1 : ∑' n, g₁ n = 6.2 * (K * Real.log q) := by
          rw [tsum_eq_sum (s := (q ^ K).divisors) (fun n hn => by simp only [g₁, hn, ite_false])]
          rw [Finset.sum_congr rfl (g := fun n => 6.2 * Λ n) (fun n hn => by simp only [g₁, hn,
            ite_true]),
            ← Finset.mul_sum,
            ArithmeticFunction.vonMangoldt_sum]
          push_cast; rw [Real.log_pow]
        have e2 : ∑' n, g₂ n ≤ 1 := by
          simp only [g₂]
          rw [tsum_mul_left]
          have hsum : ∑' n : ℕ, rexp (-(n : ℝ) / 4) ≤ 5 := by
            have h := tsum_geometric_of_lt_one (r := rexp (-1 / 4)) (Real.exp_pos _).le
              (Real.exp_lt_one_iff.2 (by norm_num))
            have e : ∀ n : ℕ, rexp (-(n : ℝ) / 4) = rexp (-1 / 4) ^ n := fun n => by
              rw [← Real.exp_natCast_mul]; ring_nf
            simp_rw [e, h]
            have : rexp (-1 / 4) ≤ 0.8 := by
              have := Real.add_one_le_exp (1 / 4)
              have h2 : rexp (-1 / 4) = (rexp (1 / 4))⁻¹ := by rw [← Real.exp_neg]; ring_nf
              rw [h2]
              rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hy2 : (1e50 : ℝ) ≤ y ^ 2 := by nlinarith
          have : 55296 / y ^ 2 ≤ 55296 / 1e50 := div_le_div_of_nonneg_left (by norm_num) (by
            norm_num) hy2
          have h0 : 0 ≤ ∑' n : ℕ, rexp (-(n : ℝ) / 4) := tsum_nonneg fun n => (Real.exp_pos _).le
          nlinarith
        linarith

theorem S_etaStar_eq_expTsum {x : ℝ} (hx : 0 < x) (α : ℝ) :
    S etaStar x α = expTsum (fun n => ((Λ n * etaU (n / (x / κ)) : ℝ) : ℂ)) α := by
  have hκ : (0 : ℝ) < κ := by rw [Helfgott.κ]; norm_num
  unfold S expTsum
  congr 1; ext n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [etaStar_eq_etaU (by positivity)]
    congr 3; field_simp

end TernaryGoldbach.MinorArcs
