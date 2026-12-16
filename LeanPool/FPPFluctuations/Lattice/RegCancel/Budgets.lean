/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegCancel.Cuts
public import LeanPool.FPPFluctuations.Lattice.RegCancel.Average
import LeanPool.FPPFluctuations.Lattice.RegCancel.Localization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.SuccPred

/-! Uniform budgets for the column boundaries, transfer losses and exceptional events. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regCancel_middle_card_ge {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) / 6 ≤ ((regMiddle n).card : ℝ) := by
  have hc : n ≤ 6 * (regMiddle n).card := by
    rw [regMiddle, Int.card_Icc]
    omega
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).2
  exact_mod_cast (show n ≤ (regMiddle n).card * 6 by omega)

theorem regCancel_height_card_le (μ : PtNorm 1) {η K : ℝ} (hη : 0 ≤ η) (_hK : 0 < K) {n : ℕ}
    (hn : 1 ≤ n) (t : ℝ) (i : ℤ)
    (hq₀ : 0 ≤ scaleR μ n t) (hQ : scaleR μ n t ≤ K * Real.sqrt n) :
    ((regHeights μ η n t i).card : ℝ) ≤ (2 * K ^ 2 + 2) * (n : ℝ) ^ (η + 1) := by
  let w := (n : ℝ) ^ η * scaleR μ n t ^ 2
  let a := t * (i : ℝ) - w
  let b := t * (i : ℝ) + w
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcard : ((regHeights μ η n t i).card : ℝ) ≤ 2 * w + 1 := by
    change ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ _
    by_cases h : ⌈a⌉ ≤ ⌊b⌋ + 1
    · have h' : (0 : ℤ) ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
      rw [Int.card_Icc, show (((⌊b⌋ + 1 - ⌈a⌉ : ℤ).toNat : ℕ) : ℝ) =
        ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h']
      push_cast
      dsimp [a, b] at *
      linarith only [Int.floor_le (t * (i : ℝ) + w), Int.le_ceil (t * (i : ℝ) - w)]
    · rw [Finset.Icc_eq_empty (by omega), Finset.card_empty]
      rw [Nat.cast_zero]
      dsimp [w]
      positivity
  have hsq := pow_le_pow_left₀ hq₀ hQ 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hw : w ≤ K ^ 2 * (n : ℝ) ^ (η + 1) := by
    dsimp [w]
    rw [Real.rpow_add (zero_lt_one.trans_le hnR), Real.rpow_one]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (Nat.cast_nonneg n) η)]
  have hh : 1 ≤ (n : ℝ) ^ (η + 1) := Real.one_le_rpow hnR (by positivity)
  linarith only [hcard, hw, hh]

/-- The signed mean telescope has only boundary contributions. -/
theorem regCancel_mean_sum_le (f : ℤ → ℝ) {L n l : ℕ} (hL : 2 ≤ L) (hn : 36 ≤ n)
    (hl : l ∈ regHistoryIndices L n) {C K q e : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hq : 0 < q)
    (hf : ∀ i : ℤ, 0 < i → i < n → |f i| ≤ C * (K * Real.sqrt n))
    (hbudget : 12 * C * K / q ≤ e) :
    (∑ i ∈ regMiddle n, (f i - f (i - (regLag L n (l + 1) : ℤ))) / q) ≤
      (regMiddle n).card * e := by
  let s := regLag L n (l + 1)
  let a : ℤ := ((n : ℤ) + 2) / 3
  let b : ℤ := 2 * (n : ℤ) / 3
  have hI : regMiddle n = Finset.Ico a (b + 1) :=
    (Finset.Ico_add_one_right_eq_Icc a b).symm
  have hs : s ≤ Nat.sqrt n := (regHistory_mem_indices_iff hL (by omega)).mp hl
  have hh := regCancel_sqrt_le_sixth hn
  have hfs : ∀ i : ℤ, a - (s : ℤ) ≤ i → i < b + 1 → |f i| ≤ C * (K * Real.sqrt n) := by
    dsimp [a, b]
    intro i hi hu
    exact hf i (by omega) (by omega)
  have hc := regCancel_middle_card_ge (show 6 ≤ n by omega)
  have hsum : (∑ i ∈ regMiddle n, (f i - f (i - (s : ℤ)))) ≤
      2 * s * (C * (K * Real.sqrt n)) := by
    rw [hI]
    exact regCancel_sum_shift_le f (show a ≤ b + 1 by dsimp [a, b]; omega) (Int.natCast_nonneg s)
      hfs
  have hsR := regCancel_lag_le_sqrt hL (show 1 ≤ n by omega) hl
  have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_right hsR
    (show 0 ≤ 2 * C * K * Real.sqrt n by positivity)
  have hsum' : (∑ i ∈ regMiddle n, (f i - f (i - (s : ℤ)))) ≤
      (regMiddle n).card * (12 * C * K) := by
    rw [show (Real.sqrt n) * (2 * C * K * Real.sqrt n) =
      (2 * C * K) * (Real.sqrt n) ^ 2 by ring, Real.sq_sqrt hnR] at hmul
    nlinarith only [hsum, hmul, mul_le_mul_of_nonneg_right hc (show 0 ≤ 12 * C * K by positivity)]
  rw [← Finset.sum_div]
  exact (div_le_div_of_nonneg_right hsum' hq.le).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _))

private theorem regCancel_eventually_log_le (r S K e : ℝ) (hr : 0 < r) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, K * Real.log n ^ S ≤ e * (n : ℝ) ^ r := by
  have h := ((isLittleO_log_rpow_rpow_atTop S hr).bound
    (show 0 < e / (|K| + 1) by positivity)).natCast_atTop
  filter_upwards [h, eventually_ge_atTop 1] with n hn hnR
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnR)
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg hn₀ _), div_mul_eq_mul_div] at hn
  have h' := (le_div_iff₀ (show 0 < |K| + 1 by positivity)).mp hn
  exact (mul_le_mul_of_nonneg_right (show K ≤ |K| + 1 by linarith only [le_abs_self K])
    (Real.rpow_nonneg hlog _)).trans (by simpa only [mul_comm] using h')

theorem regCancel_eventually_transfer_budgets (D₀ : ℕ) {D g C K e : ℝ}
    (hD : 0 < D) (hg : 0 < g) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      Real.log n ^ D₀ ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      (1 + Real.log n / Real.log 2) * (D * Real.log n ^ D) ≤ e * (g * (n : ℝ) ^ (1 / 16 : ℝ)) ∧
      12 * C * K ≤ e * (g * (n : ℝ) ^ (1 / 16 : ℝ)) := by
  have ha := regCancel_eventually_log_le (1 / 4) D₀ 1 1 (by norm_num) one_pos
  have hb := regCancel_eventually_log_le (1 / 16) (D + 1)
    ((1 + 1 / Real.log 2) * D) (e * g) (by norm_num) (mul_pos he hg)
  have ht (r : ℝ) (hr : 0 < r) := (tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ha, hb, (ht (1 / 4) (by norm_num)).eventually_ge_atTop 2,
    (ht (1 / 16) (by norm_num)).eventually_ge_atTop (12 * C * K / (e * g)),
    hl.eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅
  change 1 ≤ Real.log (n : ℝ) at h₅
  simp only [one_mul, Real.rpow_natCast] at h₁
  refine ⟨h₁, h₃, ?_, ?_⟩
  · have hlog : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le h₅
    have hh : 1 + Real.log n / Real.log 2 ≤ (1 + 1 / Real.log 2) * Real.log n := by
      rw [add_mul, one_mul, one_div_mul_eq_div]
      linarith only [h₅]
    calc
      _ ≤ ((1 + 1 / Real.log 2) * Real.log n) * (D * Real.log n ^ D) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = ((1 + 1 / Real.log 2) * D) * Real.log n ^ (D + 1) := by
        rw [Real.rpow_add hlog, Real.rpow_one]
        ring
      _ ≤ _ := h₂.trans_eq (mul_assoc ..)
  · rw [← mul_assoc, mul_comm (e * g)]
    exact (div_le_iff₀ (mul_pos he hg)).mp h₄

theorem regCancel_eventually_exception_budgets {η p K G W C ρ e : ℝ}
    (hp : η + 1 < p / 2) (hp' : 1 < p / 2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      (G * (n : ℝ) ^ (η + 1)) * (W * Real.sqrt (K * (n : ℝ) ^ (-p))) ≤ e ∧
      (2 * (C * n) * Real.sqrt (K * (n : ℝ) ^ (-p))) / ρ ≤ e := by
  have hη : η + 1 + (-p) * (1 / 2 : ℝ) < 0 := by linarith
  have h₁ : 1 + (-p) * (1 / 2 : ℝ) < 0 := by linarith
  have hl (a b : ℝ) (hb : b < 0) :
      ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ^ b ≤ e := by
    have hR : Tendsto (fun x : ℝ => x ^ b) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hb)
    have hN : Tendsto (fun n : ℕ => a * (n : ℝ) ^ b) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
        (hR.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact hN.eventually (eventually_le_nhds he)
  filter_upwards [hl (G * W * Real.sqrt K) _ hη, hl (2 * C * Real.sqrt K / ρ) _ h₁,
    eventually_ge_atTop 1] with n h hn hn₁
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq : Real.sqrt (K * (n : ℝ) ^ (-p)) =
      Real.sqrt K * (n : ℝ) ^ ((-p) * (1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul' K (Real.rpow_nonneg hn₀.le _), Real.sqrt_eq_rpow ((n : ℝ) ^ (-p)),
      ← Real.rpow_mul hn₀.le]
  constructor
  · rw [hsq]
    rw [Real.rpow_add hn₀] at h
    convert h using 1
    ring
  · rw [hsq]
    rw [Real.rpow_add hn₀, Real.rpow_one] at hn
    convert hn using 1
    ring

end FPPLattice
