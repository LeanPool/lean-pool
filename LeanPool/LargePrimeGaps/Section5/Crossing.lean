/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section5.Remark55

/-!
# Remark 5.5: the crossing of the range-III and Langevin bounds at the sample values of `ℓ`

For `ℓ = 10^4, 10^6, 10^{10}, 10^{20}, 10^{30}` the Langevin expression `rangeIVBound ℓ L₂` is below
the displayed range-III bound `rangeIIIBound ℓ L₂` at `L₂ = 1.8 L₂*` and above it at `L₂ = 2.1 L₂*`,
so the two cross in `[1.8 L₂*, 2.1 L₂*]` (`cross_1e4`, `cross_1e6`, `cross_1e10`, `cross_1e20`,
`cross_1e30`; the crossing itself comes from the intermediate value theorem,
`exists_bound_crossing`). Each inequality is proved from rational enclosures of the logarithms
involved (`log 2` from Mathlib, `log 10` from `log_ten_bounds`, `log 3` from `log (81/80)`).
-/

@[expose] public section

namespace LargePrimeGaps

open Real Filter Set

/-- Lower bound for `log 3`, from `log 3 = (4 log 2 + log 5 + log(81/80))/4`. -/
noncomputable def logThreeLower : ℝ :=
  (4 * 0.6931471803 + (2.302585092 - 0.6931471808) + 1 / 81) / 4

/-- Upper bound for `log 3`. -/
noncomputable def logThreeUpper : ℝ :=
  (4 * 0.6931471808 + (2.302585094 - 0.6931471803) + 1 / 80) / 4

/-- `logThreeLower ≤ log 3 ≤ logThreeUpper`. -/
theorem log_three_bounds : logThreeLower ≤ log 3 ∧ log 3 ≤ logThreeUpper := by
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have e : log (81 / 80 : ℝ) = 4 * log 3 - 4 * log 2 - (log 10 - log 2) := by
    rw [show (81 / 80 : ℝ) = 3 ^ 4 / (2 ^ 4 * (10 / 2)) by norm_num,
      log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_div (by norm_num) (by norm_num), log_pow, log_pow]
    push_cast; ring
  have h1 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 81 / 80 by norm_num)
  have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 81 / 80 by norm_num)
  rw [e] at h1 h2
  norm_num at h1 h2
  simp only [logThreeLower, logThreeUpper]
  constructor <;> linarith

/-- Two-sided bound for `log u` from `ua ≤ u ≤ ub` and a reference point `r`: `log r + 1 - r/ua
≤ log u ≤ log r + ub/r - 1`. -/
theorem log_ref_bounds {u ua ub r : ℝ} (hr : 0 < r) (hua : 0 < ua) (h1 : ua ≤ u) (h2 : u ≤ ub) :
    log r + (1 - r / ua) ≤ log u ∧ log u ≤ log r + (ub / r - 1) := by
  have hu : 0 < u := hua.trans_le h1
  have e : log u = log r + log (u / r) := by
    rw [log_div hu.ne' hr.ne']; ring
  have h3 := one_sub_inv_le_log_of_pos (div_pos hu hr)
  have h4 := log_le_sub_one_of_pos (div_pos hu hr)
  rw [inv_div] at h3
  have h5 : r / u ≤ r / ua := div_le_div_of_nonneg_left hr.le hua h1
  have h6 : u / r ≤ ub / r := div_le_div_of_nonneg_right h2 hr.le
  constructor <;> linarith

/-- Rational enclosure of `log (20 e²) = log 2 + log 10 + 2`. -/
theorem log_twenty_exp_two_bounds :
    0.6931471803 + 2.302585092 + 2 ≤ log (20 * exp 2) ∧
      log (20 * exp 2) ≤ 0.6931471808 + 2.302585094 + 2 := by
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  rw [log_mul (by norm_num) (exp_pos 2).ne', log_exp, show (20 : ℝ) = 2 * 10 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith

/-- `rangeIVBound < rangeIIIBound` at `L₂ = α L₂*`, from rational bounds `ta ≤ ℓ^{1/3}`,
`sa ≤ (log ℓ)^{1/3} ≤ sb`, `lama ≤ log ℓ ≤ lamb`, `aa ≤ log α`, `la ≤ log log ℓ`. -/
theorem rangeIVBound_lt_rangeIIIBound {ℓ α ta sa sb lama lamb aa la R : ℝ}
    (hℓ : exp 1 < ℓ) (hα : 0 < α)
    (hta : 0 < ta) (ht : ta ≤ ℓ ^ ((1 : ℝ) / 3)) (hsa : 0 < sa) (hs : sa ≤ log ℓ ^ ((1 : ℝ) / 3))
    (hs' : log ℓ ^ ((1 : ℝ) / 3) ≤ sb) (hu : lama ≤ log ℓ) (hu' : log ℓ ≤ lamb)
    (haa : aa ≤ log α) (hla : la ≤ log (log ℓ)) (hq : 0 < aa + lama / 3 + 2 / 3 * la)
    (hR0 : 0 ≤ R) (hR : 2 * α + 2 * (0.6931471808 + 2.302585094 + 2) / (ta * sa ^ 2) ≤ R ^ 2)
    (hnum : 0 < 7 / 10 - 24 / (α ^ 4 * ta * sa ^ 8) - 4 / ta ^ 3)
    (hkey : α / 18.01 * lamb *
        ((144 / (α ^ 4 * sa ^ 9) + 4 * α * sb / ta + 1 / (sa * ta ^ 2) + R) *
          (2 * 0.6931471808)) <
      (7 / 10 - 24 / (α ^ 4 * ta * sa ^ 8) - 4 / ta ^ 3) * (aa + lama / 3 + 2 / 3 * la)) :
    rangeIVBound ℓ (α * logLogSwitch ℓ) < rangeIIIBound ℓ (α * logLogSwitch ℓ) := by
  have he1 : 1 < exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
  have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
  obtain ⟨hiK1, hiK2⟩ := switch_inv_logRatio_le hℓ hα
  rw [rangeIVBound_eq hℓ hα, rangeIIIBound_eq (he1.trans hℓ) hα]
  unfold rangeIIIBoundTS
  obtain ⟨-, hcb⟩ := log_twenty_exp_two_bounds
  have hc0 := log_twenty_exp_two_pos
  have l2b := log_two_lt_d9
  have hL4 : log (4 : ℝ) ≤ 2 * 0.6931471808 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
  have hL40 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  set t := ℓ ^ ((1 : ℝ) / 3)
  set s := log ℓ ^ ((1 : ℝ) / 3)
  set iK := ℓ / exp (α * logLogSwitch ℓ)
  set c := log (20 * exp 2)
  set u := log ℓ
  have ht0 : 0 < t := hta.trans_le ht
  have hs0 : 0 < s := hsa.trans_le hs
  have hsb : 0 < sb := hs0.trans_le hs'
  have hu0 : 0 < u := by linarith
  have hiK0 : 0 ≤ iK := div_nonneg hℓ0.le (exp_pos _).le
  -- numerator from below
  have hE : 24 / (α ^ 4 * t * s ^ 8) ≤ 24 / (α ^ 4 * ta * sa ^ 8) := by gcongr
  have hT3 : 4 / t ^ 3 ≤ 4 / ta ^ 3 := by gcongr
  have hN : 7 / 10 - 24 / (α ^ 4 * ta * sa ^ 8) - 4 / ta ^ 3 ≤ 7 / 10 - iK - 4 / t ^ 3 := by
    linarith
  -- denominator from above
  have h6 : 6 * t * iK / s ≤ 144 / (α ^ 4 * sa ^ 9) := by
    have : 6 * (24 / (α ^ 4 * s ^ 9)) ≤ 144 / (α ^ 4 * sa ^ 9) := by
      rw [show 144 / (α ^ 4 * sa ^ 9) = 6 * (24 / (α ^ 4 * sa ^ 9)) by ring]; gcongr
    have e : 6 * t * iK / s = 6 * (t * iK / s) := by ring
    rw [e]; linarith
  have h4 : 4 * α * s / t ≤ 4 * α * sb / ta := by gcongr
  have h1 : 1 / (s * t ^ 2) ≤ 1 / (sa * ta ^ 2) := by gcongr
  have hsq : √(2 * α + 2 * c / (t * s ^ 2)) ≤ R := by
    rw [← sqrt_sq hR0]
    apply sqrt_le_sqrt
    have : 2 * c / (t * s ^ 2) ≤ 2 * (0.6931471808 + 2.302585094 + 2) / (ta * sa ^ 2) := by
      gcongr
    linarith
  set Dhi := (144 / (α ^ 4 * sa ^ 9) + 4 * α * sb / ta + 1 / (sa * ta ^ 2) + R) *
    (2 * 0.6931471808)
  set Nlo := 7 / 10 - 24 / (α ^ 4 * ta * sa ^ 8) - 4 / ta ^ 3
  have hDpos : 0 < (6 * t * iK / s + 4 * α * s / t + 1 / (s * t ^ 2) +
      √(2 * α + 2 * c / (t * s ^ 2))) * log 4 := by positivity
  have hD : (6 * t * iK / s + 4 * α * s / t + 1 / (s * t ^ 2) +
      √(2 * α + 2 * c / (t * s ^ 2))) * log 4 ≤ Dhi :=
    mul_le_mul (by linarith) hL4 hL40.le (by positivity)
  have hFd : Nlo / Dhi ≤ (7 / 10 - iK - 4 / t ^ 3) / ((6 * t * iK / s + 4 * α * s / t +
      1 / (s * t ^ 2) + √(2 * α + 2 * c / (t * s ^ 2))) * log 4) :=
    div_le_div₀ (hnum.le.trans hN) hN hDpos hD
  -- Langevin from above
  have hll : 0 < log u := log_pos hu1
  have hlamb : 0 < lamb := by linarith
  have hQ : aa + lama / 3 + 2 / 3 * la ≤ log α + u / 3 + 2 / 3 * log u := by linarith
  have hLang : α / 18.01 * u / (log α + u / 3 + 2 / 3 * log u) ≤
      α / 18.01 * lamb / (aa + lama / 3 + 2 / 3 * la) :=
    div_le_div₀ (by positivity) (by gcongr) hq hQ
  have hDhi : 0 < Dhi := hDpos.trans_le hD
  have hk : α / 18.01 * lamb / (aa + lama / 3 + 2 / 3 * la) < Nlo / Dhi := by
    rw [div_lt_div_iff₀ hq hDhi]; exact hkey
  linarith

/-- `rangeIIIBound < rangeIVBound` at `L₂ = α L₂*` (`α ≥ 1`), from rational bounds `ℓ^{1/3} ≤ tb`,
`sa ≤ (log ℓ)^{1/3} ≤ sb`, `lama ≤ log ℓ ≤ lamb`, `log α ≤ ab`, `log log ℓ ≤ lb`. -/
theorem rangeIIIBound_lt_rangeIVBound {ℓ α tb sa sb lama lamb ab lb R : ℝ}
    (hℓ : exp 1 < ℓ) (hα : 1 ≤ α)
    (ht : ℓ ^ ((1 : ℝ) / 3) ≤ tb) (hsa : 0 < sa) (hs : sa ≤ log ℓ ^ ((1 : ℝ) / 3))
    (hs' : log ℓ ^ ((1 : ℝ) / 3) ≤ sb) (hu : lama ≤ log ℓ) (hu' : log ℓ ≤ lamb)
    (hab : log α ≤ ab) (hlb : log (log ℓ) ≤ lb)
    (hR0 : 0 ≤ R) (hR : R ^ 2 ≤ 2 * α + 2 * (0.6931471803 + 2.302585092 + 2) / (tb * sb ^ 2))
    (hnum : 0 ≤ 7 / 10 - 4 / tb ^ 3)
    (hkey : (7 / 10 - 4 / tb ^ 3) * (ab + lamb / 3 + 2 / 3 * lb) <
      α / 18.01 * lama * ((4 * α * sa / tb + 1 / (sb * tb ^ 2) + R) * (2 * 0.6931471803))) :
    rangeIIIBound ℓ (α * logLogSwitch ℓ) < rangeIVBound ℓ (α * logLogSwitch ℓ) := by
  have he1 : 1 < exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hα0 : 0 < α := by linarith
  have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
  have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
  rw [rangeIVBound_eq hℓ hα0, rangeIIIBound_eq (he1.trans hℓ) hα0]
  unfold rangeIIIBoundTS
  obtain ⟨hca, -⟩ := log_twenty_exp_two_bounds
  have l2a := log_two_gt_d9
  have hL4 : 2 * 0.6931471803 ≤ log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
  set t := ℓ ^ ((1 : ℝ) / 3)
  set s := log ℓ ^ ((1 : ℝ) / 3)
  set iK := ℓ / exp (α * logLogSwitch ℓ)
  set c := log (20 * exp 2)
  set u := log ℓ
  have ht0 : 0 < t := rpow_pos_of_pos hℓ0 _
  have htb : 0 < tb := ht0.trans_le ht
  have hs0 : 0 < s := hsa.trans_le hs
  have hsb : 0 < sb := hs0.trans_le hs'
  have hu0 : 0 < u := by linarith
  have hiK0 : 0 ≤ iK := div_nonneg hℓ0.le (exp_pos _).le
  have hT3 : 4 / tb ^ 3 ≤ 4 / t ^ 3 := by gcongr
  have hN : 7 / 10 - iK - 4 / t ^ 3 ≤ 7 / 10 - 4 / tb ^ 3 := by linarith
  have h6 : 0 ≤ 6 * t * iK / s := by positivity
  have h4 : 4 * α * sa / tb ≤ 4 * α * s / t := by gcongr
  have h1 : 1 / (sb * tb ^ 2) ≤ 1 / (s * t ^ 2) := by gcongr
  have hsq : R ≤ √(2 * α + 2 * c / (t * s ^ 2)) := by
    rw [← sqrt_sq hR0]
    apply sqrt_le_sqrt
    have : 2 * (0.6931471803 + 2.302585092 + 2) / (tb * sb ^ 2) ≤ 2 * c / (t * s ^ 2) := by
      gcongr
    linarith
  set Dlo := (4 * α * sa / tb + 1 / (sb * tb ^ 2) + R) * (2 * 0.6931471803)
  have hDlo : 0 < Dlo := by positivity
  have hD : Dlo ≤ (6 * t * iK / s + 4 * α * s / t + 1 / (s * t ^ 2) +
      √(2 * α + 2 * c / (t * s ^ 2))) * log 4 :=
    mul_le_mul (by linarith) hL4 (by norm_num) (by positivity)
  have hFd : (7 / 10 - iK - 4 / t ^ 3) / ((6 * t * iK / s + 4 * α * s / t +
      1 / (s * t ^ 2) + √(2 * α + 2 * c / (t * s ^ 2))) * log 4) ≤
      (7 / 10 - 4 / tb ^ 3) / Dlo :=
    div_le_div₀ hnum hN hDlo hD
  have hll : 0 < log u := log_pos hu1
  have hla : 0 ≤ log α := log_nonneg hα
  have hQ0 : 0 < log α + u / 3 + 2 / 3 * log u := by positivity
  have hQ : log α + u / 3 + 2 / 3 * log u ≤ ab + lamb / 3 + 2 / 3 * lb := by linarith
  have hQhi : 0 < ab + lamb / 3 + 2 / 3 * lb := hQ0.trans_le hQ
  have hLang : α / 18.01 * lama / (ab + lamb / 3 + 2 / 3 * lb) ≤
      α / 18.01 * u / (log α + u / 3 + 2 / 3 * log u) :=
    div_le_div₀ (by positivity) (by gcongr) hQ0 hQ
  have hk : (7 / 10 - 4 / tb ^ 3) / Dlo < α / 18.01 * lama / (ab + lamb / 3 + 2 / 3 * lb) := by
    rw [div_lt_div_iff₀ hDlo hQhi]; exact hkey
  linarith

/-- **The two bounds cross**: if the range-IV bound is below the range-III bound at `a` and above
it at `b`, they are equal at some `L₂ ∈ [a, b]`. -/
theorem exists_bound_crossing {ℓ a b : ℝ} (hℓ : 1 < ℓ) (ha : 1 < a) (hab : a ≤ b)
    (h1 : rangeIVBound ℓ a < rangeIIIBound ℓ a) (h2 : rangeIIIBound ℓ b < rangeIVBound ℓ b) :
    ∃ L ∈ Icc a b, rangeIIIBound ℓ L = rangeIVBound ℓ L := by
  have hℓ0 : 0 < ℓ := by linarith
  have hlℓ : 0 < log ℓ := log_pos hℓ
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hcont : ContinuousOn (fun L => rangeIIIBound ℓ L - rangeIVBound ℓ L) (Icc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx0 : 0 < x := by linarith [hx.1]
    have hlx : 0 < log x := log_pos (by linarith [hx.1])
    have hc := log_twenty_exp_two_pos
    have hden : 0 < 2 * (x + log (20 * exp 2)) / ℓ := by positivity
    unfold rangeIIIBound rangeIVBound
    fun_prop (disch := positivity)
  obtain ⟨L, hL, hL0⟩ := intermediate_value_Icc' hab hcont
    (show (0 : ℝ) ∈ Icc (rangeIIIBound ℓ b - rangeIVBound ℓ b)
        (rangeIIIBound ℓ a - rangeIVBound ℓ a) from
      ⟨by linarith, by linarith⟩)
  exact ⟨L, hL, by linarith⟩

/-- Lower bound for `log 1.8 = 2 log 3 + log 2 - log 10`. -/
theorem log_one_eight_ge : 2 * logThreeLower + 0.6931471803 - 2.302585094 ≤ log (1.8 : ℝ) := by
  obtain ⟨h3, -⟩ := log_three_bounds
  obtain ⟨-, l10b⟩ := log_ten_bounds
  have l2a := log_two_gt_d9
  rw [show (1.8 : ℝ) = 3 ^ 2 * 2 / 10 by norm_num, log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num), log_pow]
  push_cast; linarith

/-- Upper bound for `log 2.1`. -/
theorem log_two_one_le : log (2.1 : ℝ) ≤ 0.6931471808 + 1 / 20 := by
  have l2b := log_two_lt_d9
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)
  rw [show (2.1 : ℝ) = 2 * (21 / 20) by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith

/-- **The sample crossings**, for `ℓ = 10^k`: rational data for `ℓ^{1/3}`, `(log ℓ)^{1/3}`, a
reference point `r` near `log ℓ` (for `log log ℓ`) and the square roots `R`, `R'`. -/
theorem bound_crossing_pow_ten {k : ℕ} {ta tb sa sb r lra lrb R R' : ℝ} (hk : 1 ≤ k)
    (hta : 1 ≤ ta) (ht1 : ta ^ 3 ≤ 10 ^ k) (ht2 : 10 ^ k ≤ tb ^ 3)
    (hsa : 1 ≤ sa) (hs1 : sa ^ 3 ≤ k * 2.302585092) (hs2 : k * 2.302585094 ≤ sb ^ 3)
    (hr : 0 < r) (hlr : lra ≤ log r) (hlr' : log r ≤ lrb)
    (hq : 0 < 2 * logThreeLower + 0.6931471803 - 2.302585094 + k * 2.302585092 / 3 +
      2 / 3 * (lra + (1 - r / (k * 2.302585092))))
    (hR0 : 0 ≤ R) (hR : 2 * 1.8 + 2 * (0.6931471808 + 2.302585094 + 2) / (ta * sa ^ 2) ≤ R ^ 2)
    (hnum : 0 < 7 / 10 - 24 / (1.8 ^ 4 * ta * sa ^ 8) - 4 / ta ^ 3)
    (hkey1 : 1.8 / 18.01 * (k * 2.302585094) *
        ((144 / (1.8 ^ 4 * sa ^ 9) + 4 * 1.8 * sb / ta + 1 / (sa * ta ^ 2) + R) *
          (2 * 0.6931471808)) <
      (7 / 10 - 24 / (1.8 ^ 4 * ta * sa ^ 8) - 4 / ta ^ 3) *
        (2 * logThreeLower + 0.6931471803 - 2.302585094 + k * 2.302585092 / 3 +
          2 / 3 * (lra + (1 - r / (k * 2.302585092)))))
    (hR0' : 0 ≤ R')
    (hR' : R' ^ 2 ≤ 2 * 2.1 + 2 * (0.6931471803 + 2.302585092 + 2) / (tb * sb ^ 2))
    (hnum' : 0 ≤ 7 / 10 - 4 / tb ^ 3)
    (hkey2 : (7 / 10 - 4 / tb ^ 3) * (0.6931471808 + 1 / 20 + k * 2.302585094 / 3 +
        2 / 3 * (lrb + (k * 2.302585094 / r - 1))) <
      2.1 / 18.01 * (k * 2.302585092) *
        ((4 * 2.1 * sa / tb + 1 / (sb * tb ^ 2) + R') * (2 * 0.6931471803))) :
    rangeIVBound (10 ^ k) (1.8 * logLogSwitch (10 ^ k)) <
        rangeIIIBound (10 ^ k) (1.8 * logLogSwitch (10 ^ k)) ∧
      rangeIIIBound (10 ^ k) (2.1 * logLogSwitch (10 ^ k)) <
          rangeIVBound (10 ^ k) (2.1 * logLogSwitch (10 ^ k)) ∧
      ∃ L ∈ Icc (1.8 * logLogSwitch (10 ^ k)) (2.1 * logLogSwitch (10 ^ k)),
        rangeIIIBound (10 ^ k) L = rangeIVBound (10 ^ k) L := by
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h10 : (10 : ℝ) ≤ 10 ^ k := le_self_pow₀ (by norm_num) (by omega)
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  have hℓ : exp 1 < (10 : ℝ) ^ k := by linarith
  have hlog : log ((10 : ℝ) ^ k) = k * log 10 := by rw [log_pow]
  have hu : k * 2.302585092 ≤ log ((10 : ℝ) ^ k) := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left l10a.le (Nat.cast_nonneg k)
  have hu' : log ((10 : ℝ) ^ k) ≤ k * 2.302585094 := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left l10b.le (Nat.cast_nonneg k)
  obtain ⟨ht, ht'⟩ := cbrt_between (by positivity) (by linarith) ht1 ht2
  obtain ⟨hs, hs'⟩ := cbrt_between (by linarith) (by linarith) (hs1.trans hu) (hu'.trans hs2)
  obtain ⟨hla, hlb⟩ := log_ref_bounds hr (by positivity) hu hu'
  have h18 := log_one_eight_ge
  have h21 := log_two_one_le
  have hb := rangeIVBound_lt_rangeIIIBound hℓ (by norm_num) (by linarith) ht
      (by linarith) hs hs' hu hu' h18
    (by linarith : lra + (1 - r / (k * 2.302585092)) ≤ _) hq hR0 hR hnum hkey1
  have ha := rangeIIIBound_lt_rangeIVBound hℓ (by norm_num) ht' (by linarith) hs hs' hu hu' h21
    (by linarith : _ ≤ lrb + (k * 2.302585094 / r - 1)) hR0' hR' hnum' hkey2
  have hL : 1 ≤ logLogSwitch ((10 : ℝ) ^ k) := by
    unfold logLogSwitch
    have h1 : 1 ≤ ((10 : ℝ) ^ k) ^ ((1 : ℝ) / 3) := by linarith
    have h2 : 1 ≤ log ((10 : ℝ) ^ k) ^ ((2 : ℝ) / 3) :=
      one_le_rpow (by linarith) (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  exact ⟨hb, ha, exists_bound_crossing (by linarith only [h10]) (by linarith only [hL])
    (by linarith only [hL]) hb ha⟩

/-- Remark 5.5 at `ℓ = 10^4`: the bounds cross in `[1.8 L₂*, 2.1 L₂*]`. -/
theorem cross_1e4 :
    rangeIVBound (10 ^ 4) (1.8 * logLogSwitch (10 ^ 4)) <
        rangeIIIBound (10 ^ 4) (1.8 * logLogSwitch (10 ^ 4)) ∧
      rangeIIIBound (10 ^ 4) (2.1 * logLogSwitch (10 ^ 4)) <
          rangeIVBound (10 ^ 4) (2.1 * logLogSwitch (10 ^ 4)) ∧
      ∃ L ∈ Icc (1.8 * logLogSwitch (10 ^ 4)) (2.1 * logLogSwitch (10 ^ 4)),
        rangeIIIBound (10 ^ 4) L = rangeIVBound (10 ^ 4) L := by
  obtain ⟨h3a, h3b⟩ := log_three_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have hr : 2 * logThreeLower ≤ log (9 : ℝ) ∧ log (9 : ℝ) ≤ 2 * logThreeUpper := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    push_cast; constructor <;> linarith
  refine bound_crossing_pow_ten (k := 4) (ta := 10772173/500000) (tb := 21544347/1000000)
    (sa := 10480819/5000000) (sb := 20961639/10000000) (r := 9)
    (R := 192497971/100000000) (R' := 518745293/250000000) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) hr.1 hr.2 ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
  all_goals norm_num [logThreeLower, logThreeUpper]

/-- Remark 5.5 at `ℓ = 10^6`: the bounds cross in `[1.8 L₂*, 2.1 L₂*]`. -/
theorem cross_1e6 :
    rangeIVBound (10 ^ 6) (1.8 * logLogSwitch (10 ^ 6)) <
        rangeIIIBound (10 ^ 6) (1.8 * logLogSwitch (10 ^ 6)) ∧
      rangeIIIBound (10 ^ 6) (2.1 * logLogSwitch (10 ^ 6)) <
          rangeIVBound (10 ^ 6) (2.1 * logLogSwitch (10 ^ 6)) ∧
      ∃ L ∈ Icc (1.8 * logLogSwitch (10 ^ 6)) (2.1 * logLogSwitch (10 ^ 6)),
        rangeIIIBound (10 ^ 6) L = rangeIVBound (10 ^ 6) L := by
  obtain ⟨h3a, h3b⟩ := log_three_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have hr : 3 * logThreeLower - 0.6931471808 ≤ log (27/2 : ℝ) ∧
      log (27/2 : ℝ) ≤ 3 * logThreeUpper - 0.6931471803 := by
    rw [show (27 / 2 : ℝ) = 3 ^ 3 / 2 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
    push_cast; constructor <;> linarith
  refine bound_crossing_pow_ten (k := 6) (ta := 100) (tb := 100)
    (sa := 11997543/5000000) (sb := 23995087/10000000) (r := 27/2)
    (R := 1901934121/1000000000) (R' := 16043903/7812500) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) hr.1 hr.2 ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
  all_goals norm_num [logThreeLower, logThreeUpper]

/-- Remark 5.5 at `ℓ = 10^10`: the bounds cross in `[1.8 L₂*, 2.1 L₂*]`. -/
theorem cross_1e10 :
    rangeIVBound (10 ^ 10) (1.8 * logLogSwitch (10 ^ 10)) <
        rangeIIIBound (10 ^ 10) (1.8 * logLogSwitch (10 ^ 10)) ∧
      rangeIIIBound (10 ^ 10) (2.1 * logLogSwitch (10 ^ 10)) <
          rangeIVBound (10 ^ 10) (2.1 * logLogSwitch (10 ^ 10)) ∧
      ∃ L ∈ Icc (1.8 * logLogSwitch (10 ^ 10)) (2.1 * logLogSwitch (10 ^ 10)),
        rangeIIIBound (10 ^ 10) L = rangeIVBound (10 ^ 10) L := by
  obtain ⟨h3a, h3b⟩ := log_three_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have hr : 3 * 0.6931471803 + logThreeLower ≤ log (24 : ℝ) ∧ log (24 : ℝ) ≤ 3 * 0.6931471808 +
      logThreeUpper := by
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; constructor <;> linarith
  refine bound_crossing_pow_ten (k := 10) (ta := 215443469/100000) (tb := 2154434691/1000000)
    (sa := 711233/250000) (sb := 28449321/10000000) (r := 24)
    (R := 474379397/250000000) (R' := 409905989/200000000) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) hr.1 hr.2 ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
  all_goals norm_num [logThreeLower, logThreeUpper]

/-- Remark 5.5 at `ℓ = 10^20`: the bounds cross in `[1.8 L₂*, 2.1 L₂*]`. -/
theorem cross_1e20 :
    rangeIVBound (10 ^ 20) (1.8 * logLogSwitch (10 ^ 20)) <
        rangeIIIBound (10 ^ 20) (1.8 * logLogSwitch (10 ^ 20)) ∧
      rangeIIIBound (10 ^ 20) (2.1 * logLogSwitch (10 ^ 20)) <
          rangeIVBound (10 ^ 20) (2.1 * logLogSwitch (10 ^ 20)) ∧
      ∃ L ∈ Icc (1.8 * logLogSwitch (10 ^ 20)) (2.1 * logLogSwitch (10 ^ 20)),
        rangeIIIBound (10 ^ 20) L = rangeIVBound (10 ^ 20) L := by
  obtain ⟨h3a, h3b⟩ := log_three_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have hr : 4 * 0.6931471803 + logThreeLower ≤ log (48 : ℝ) ∧ log (48 : ℝ) ≤ 4 * 0.6931471808 +
      logThreeUpper := by
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; constructor <;> linarith
  refine bound_crossing_pow_ten (k := 20) (ta := 1160397208403/250000) (tb := 4641588833613/1000000)
    (sa := 35843897/10000000) (sb := 17921949/5000000) (r := 48)
    (R := 1897366641/1000000000) (R' := 1024695097/500000000) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) hr.1 hr.2 ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
  all_goals norm_num [logThreeLower, logThreeUpper]

/-- Remark 5.5 at `ℓ = 10^30`: the bounds cross in `[1.8 L₂*, 2.1 L₂*]`. -/
theorem cross_1e30 :
    rangeIVBound (10 ^ 30) (1.8 * logLogSwitch (10 ^ 30)) <
        rangeIIIBound (10 ^ 30) (1.8 * logLogSwitch (10 ^ 30)) ∧
      rangeIIIBound (10 ^ 30) (2.1 * logLogSwitch (10 ^ 30)) <
          rangeIVBound (10 ^ 30) (2.1 * logLogSwitch (10 ^ 30)) ∧
      ∃ L ∈ Icc (1.8 * logLogSwitch (10 ^ 30)) (2.1 * logLogSwitch (10 ^ 30)),
        rangeIIIBound (10 ^ 30) L = rangeIVBound (10 ^ 30) L := by
  obtain ⟨h3a, h3b⟩ := log_three_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have hr : 3 * 0.6931471803 + 2 * logThreeLower ≤ log (72 : ℝ) ∧
      log (72 : ℝ) ≤ 3 * 0.6931471808 + 2 * logThreeUpper := by
    rw [show (72 : ℝ) = 2 ^ 3 * 3 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow,
      log_pow]
    push_cast; constructor <;> linarith
  refine bound_crossing_pow_ten (k := 30) (ta := 10000000000) (tb := 10000000000)
    (sa := 2051551/500000) (sb := 41031021/10000000) (r := 72)
    (R := 1897366597/1000000000) (R' := 2049390153/1000000000) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) hr.1 hr.2 ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
  all_goals norm_num [logThreeLower, logThreeUpper]

end LargePrimeGaps
