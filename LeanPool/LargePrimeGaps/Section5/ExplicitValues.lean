/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section5.PaperConstant

/-!
# §5.3: the explicit values

These numbers are not used in the proof of Theorem 1.1; they are checked here as stated.

* `tableBound ℓ`: the displayed range-III bound at the worst case of each term:
  `K = ℓ^{1/3}`, `β = top/ℓ`, `Λ = top + log (20e²)`, `top = L₂* + log 2/ℓ^{4/3}`, divided by
  `g/h = ℓ^{4/3}/(log ℓ)^{1/3}`.
* `table_2_5`, `table_3`, `table_4`, `table_6`, `table_10`, `table_20`, `table_30`: enclosures of
  `tableBound` at the seven values of `ℓ` of the table; each lower end is the printed value.
* `langevinAtSwitch ℓ = (18.01)^{-1} ℓ L₂*/log L₂*` in units of `g/h`: `langevin_range` (between
  `0.10` and `0.149` on `[10^{2.5}, 10^{30}]`) and `langevin_gt_148` (above `0.148` at
  `ℓ = 10^{30}`, so `0.149` cannot be replaced by `0.148`).

Method: `tableBound ℓ = tableBoundTS (ℓ^{1/3}, (log ℓ)^{1/3}, log 2, log (20e²), log 4)`
(`tableBound_eq`); `tableBoundTS_ge` and `tableBoundTS_le` bound it monotonically from rational
enclosures of the arguments; `norm_num` checks the remaining rational inequalities.
-/

@[expose] public section

namespace LargePrimeGaps

open Real

/-- `L₂*` in the paper, `ℓ^{1/3} (log ℓ)^{2/3}`: the switching point between ranges III and IV
(in the variable `log₂ x`). -/
noncomputable def logLogSwitch (ℓ : ℝ) : ℝ := ℓ ^ ((1 : ℝ) / 3) * log ℓ ^ ((2 : ℝ) / 3)

/-- `L₂* + log 2/ℓ^{4/3}`, the upper bound for `log₂ m` on range III. -/
noncomputable def rangeIIIMaxLogLog (ℓ : ℝ) : ℝ := logLogSwitch ℓ + log 2 / ℓ ^ ((4 : ℝ) / 3)

/-- The range-III bound `(0.7 − 1/K − 4/ℓ) h ℓ/((6/K + Ξ) log 4)`,
`Ξ = 4β + 1/ℓ + (2Λ/ℓ)^{1/2}`, at `K = ℓ^{1/3}`, `β = rangeIIIMaxLogLog ℓ/ℓ`,
`Λ = rangeIIIMaxLogLog ℓ + log(20e²)`, in units of `g = h ℓ^{4/3}/(log ℓ)^{1/3}`. -/
noncomputable def tableBound (ℓ : ℝ) : ℝ :=
  (7 / 10 - 1 / ℓ ^ ((1 : ℝ) / 3) - 4 / ℓ) * ℓ /
    ((6 / ℓ ^ ((1 : ℝ) / 3) + (4 * (rangeIIIMaxLogLog ℓ / ℓ) + 1 / ℓ +
      √(2 * (rangeIIIMaxLogLog ℓ + log (20 * exp 2)) / ℓ))) * log 4) /
    (ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3))

/-- `tableBound` in the variables `t = ℓ^{1/3}`, `s = (log ℓ)^{1/3}`, `l2 = log 2`,
`c = log(20e²)`, `L4 = log 4`. -/
noncomputable def tableBoundTS (t s l2 c L4 : ℝ) : ℝ :=
  (7 / 10 - 1 / t - 4 / t ^ 3) * s /
    (t * (6 / t + 4 * s ^ 2 / t ^ 2 + 4 * l2 / t ^ 7 + 1 / t ^ 3 +
      √(2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3)) * L4)

/-- `tableBound ℓ = tableBoundTS (ℓ^{1/3}, (log ℓ)^{1/3}, log 2, log (20e²), log 4)`. -/
theorem tableBound_eq {ℓ : ℝ} (hℓ : 1 < ℓ) :
    tableBound ℓ =
        tableBoundTS (ℓ ^ ((1 : ℝ) / 3)) (log ℓ ^ ((1 : ℝ) / 3)) (log 2) (log (20 * exp 2))
      (log 4) := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hl0 : 0 ≤ log ℓ := log_nonneg hℓ.le
  unfold tableBound rangeIIIMaxLogLog logLogSwitch tableBoundTS
  have h3 : ℓ = (ℓ ^ ((1 : ℝ) / 3)) ^ 3 := by rw [rpow_third_pow hℓ0]; norm_num
  have h4 : ℓ ^ ((4 : ℝ) / 3) = (ℓ ^ ((1 : ℝ) / 3)) ^ 4 := by
    rw [rpow_third_pow hℓ0]; norm_num
  have hs2 : log ℓ ^ ((2 : ℝ) / 3) = (log ℓ ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [rpow_third_pow hl0]; norm_num
  have hs1 : log ℓ ^ ((1 : ℝ) / 3) = (log ℓ ^ ((1 : ℝ) / 3)) := rfl
  have ht0 : 0 < ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos (by linarith) _
  have hs0 : 0 < log ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos (log_pos hℓ) _
  rw [h4, hs2]
  generalize ℓ ^ ((1 : ℝ) / 3) = t at h3 ht0
  generalize log ℓ ^ ((1 : ℝ) / 3) = s at hs0
  subst h3
  have e : 2 * (t * s ^ 2 + log 2 / t ^ 4 + log (20 * exp 2)) / t ^ 3 =
      2 * s ^ 2 / t ^ 2 + 2 * log 2 / t ^ 7 + 2 * log (20 * exp 2) / t ^ 3 := by
    field_simp
  rw [e]
  have hL : 0 < log (4 : ℝ) := log_pos (by norm_num)
  generalize √(2 * s ^ 2 / t ^ 2 + 2 * log 2 / t ^ 7 + 2 * log (20 * exp 2) / t ^ 3) = q
  field_simp
  ring

/-- `a / y ^ n ≤ b / x ^ n` for `a ≤ b` and `0 < x ≤ y`. -/
theorem div_pow_le_div_pow {a b x y : ℝ} {n : ℕ} (hb : 0 ≤ b) (hab : a ≤ b)
    (hx : 0 < x) (hxy : x ≤ y) :
    a / y ^ n ≤ b / x ^ n :=
  div_le_div₀ hb hab (pow_pos hx n) (pow_le_pow_left₀ hx.le hxy n)

/-- Lower bound for `tableBoundTS` from rational bounds on its arguments. -/
theorem tableBoundTS_ge {t s l2 c L4 ta tb sa sb l2b cb L4b R v : ℝ}
    (hta : 1 ≤ ta) (ht : ta ≤ t) (ht' : t ≤ tb) (hsa : 0 ≤ sa) (hs : sa ≤ s) (hs' : s ≤ sb)
    (hl20 : 0 ≤ l2) (hl2 : l2 ≤ l2b) (hc0 : 0 ≤ c) (hc : c ≤ cb) (hL40 : 0 < L4)
    (hL4 : L4 ≤ L4b) (hR0 : 0 ≤ R)
    (hR : 2 * sb ^ 2 / ta ^ 2 + 2 * l2b / ta ^ 7 + 2 * cb / ta ^ 3 ≤ R ^ 2)
    (hnum : 0 ≤ 7 / 10 - 1 / ta - 4 / ta ^ 3) (hv0 : 0 ≤ v)
    (hv : v * (tb * (6 / ta + 4 * sb ^ 2 / ta ^ 2 + 4 * l2b / ta ^ 7 + 1 / ta ^ 3 + R) * L4b) ≤
      (7 / 10 - 1 / ta - 4 / ta ^ 3) * sa) :
    v ≤ tableBoundTS t s l2 c L4 := by
  have hta0 : 0 < ta := by linarith
  have ht0 : 0 < t := by linarith
  have htb0 : 0 ≤ tb := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hss : s ^ 2 ≤ sb ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  unfold tableBoundTS
  have hsq : √(2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3) ≤ R := by
    rw [Real.sqrt_le_left hR0]
    refine le_trans ?_ hR
    exact add_le_add (add_le_add (div_pow_le_div_pow (by positivity) (by linarith) hta0 ht)
      (div_pow_le_div_pow (by linarith) (by linarith) hta0 ht))
          (div_pow_le_div_pow (by linarith) (by linarith) hta0 ht)
  have hA : 6 / t + 4 * s ^ 2 / t ^ 2 + 4 * l2 / t ^ 7 + 1 / t ^ 3 +
      √(2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3) ≤
      6 / ta + 4 * sb ^ 2 / ta ^ 2 + 4 * l2b / ta ^ 7 + 1 / ta ^ 3 + R := by
    have h6 : 6 / t ≤ 6 / ta := div_le_div_of_nonneg_left (by norm_num) hta0 ht
    have h2 := div_pow_le_div_pow (a := 4 * s ^ 2) (n := 2) (by positivity : (0 : ℝ) ≤ 4 * sb ^ 2)
      (by linarith) hta0 ht
    have h7 := div_pow_le_div_pow (a := 4 * l2) (n := 7)
        (by linarith : (0 : ℝ) ≤ 4 * l2b) (by linarith)
      hta0 ht
    have h3 := div_pow_le_div_pow (n := 3) (by norm_num : (0 : ℝ) ≤ 1) le_rfl hta0 ht
    linarith
  have hA0 : 0 < 6 / t + 4 * s ^ 2 / t ^ 2 + 4 * l2 / t ^ 7 + 1 / t ^ 3 +
      √(2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3) := by
    have : 0 ≤ 4 * l2 / t ^ 7 := div_nonneg (by linarith) (by positivity)
    have : 0 < 6 / t := by positivity
    have : 0 ≤ 4 * s ^ 2 / t ^ 2 := by positivity
    have : 0 ≤ 1 / t ^ 3 := by positivity
    have := sqrt_nonneg (2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3)
    linarith
  have hD := mul_le_mul (mul_le_mul ht' hA hA0.le htb0) hL4 hL40.le
    (mul_nonneg htb0 (hA0.le.trans hA))
  have hN : (7 / 10 - 1 / ta - 4 / ta ^ 3) * sa ≤ (7 / 10 - 1 / t - 4 / t ^ 3) * s := by
    have h1 : 1 / t ≤ 1 / ta := one_div_le_one_div_of_le hta0 ht
    have h2 : 4 / t ^ 3 ≤ 4 / ta ^ 3 := div_pow_le_div_pow (by norm_num) le_rfl hta0 ht
    exact mul_le_mul (by linarith) hs hsa (by linarith)
  rw [le_div_iff₀ (mul_pos (mul_pos ht0 hA0) hL40)]
  exact (mul_le_mul_of_nonneg_left hD hv0).trans (hv.trans hN)

/-- Upper bound for `tableBoundTS` from rational bounds on its arguments. -/
theorem tableBoundTS_le {t s l2 c L4 ta tb sa sb l2a ca L4a R w : ℝ}
    (hta : 1 ≤ ta) (ht : ta ≤ t) (ht' : t ≤ tb) (hsa : 0 ≤ sa) (hs : sa ≤ s) (hs' : s ≤ sb)
    (hl2a : 0 ≤ l2a) (hl2 : l2a ≤ l2) (hca : 0 ≤ ca) (hc : ca ≤ c) (hL4a : 0 < L4a)
    (hL4 : L4a ≤ L4) (hR0 : 0 ≤ R)
    (hR : R ^ 2 ≤ 2 * sa ^ 2 / tb ^ 2 + 2 * l2a / tb ^ 7 + 2 * ca / tb ^ 3)
    (hnum : 0 ≤ 7 / 10 - 1 / ta - 4 / ta ^ 3)
    (hw : (7 / 10 - 1 / tb - 4 / tb ^ 3) * sb ≤
      w * (ta * (6 / tb + 4 * sa ^ 2 / tb ^ 2 + 4 * l2a / tb ^ 7 + 1 / tb ^ 3 + R) * L4a)) :
    tableBoundTS t s l2 c L4 ≤ w := by
  have hta0 : 0 < ta := by linarith
  have ht0 : 0 < t := by linarith
  have htb0 : 0 < tb := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hss : sa ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hsa hs 2
  unfold tableBoundTS
  have hX0 : 0 ≤ 2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3 :=
    add_nonneg (add_nonneg (by positivity) (div_nonneg (by linarith) (by positivity)))
      (div_nonneg (by linarith) (by positivity))
  have hsq : R ≤ √(2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3) := by
    rw [Real.le_sqrt hR0 hX0]
    refine hR.trans ?_
    exact add_le_add (add_le_add (div_pow_le_div_pow (by positivity) (by linarith) ht0 ht')
      (div_pow_le_div_pow (by linarith) (by linarith) ht0 ht'))
          (div_pow_le_div_pow (by linarith) (by linarith) ht0 ht')
  have hA : 6 / tb + 4 * sa ^ 2 / tb ^ 2 + 4 * l2a / tb ^ 7 + 1 / tb ^ 3 + R ≤
      6 / t + 4 * s ^ 2 / t ^ 2 + 4 * l2 / t ^ 7 + 1 / t ^ 3 +
      √(2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3) := by
    have h6 : 6 / tb ≤ 6 / t := div_le_div_of_nonneg_left (by norm_num) ht0 ht'
    have h2 := div_pow_le_div_pow (a := 4 * sa ^ 2) (n := 2) (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)
      (by linarith) ht0 ht'
    have h7 := div_pow_le_div_pow (a := 4 * l2a) (n := 7)
        (by linarith : (0 : ℝ) ≤ 4 * l2) (by linarith)
      ht0 ht'
    have h3 := div_pow_le_div_pow (n := 3) (by norm_num : (0 : ℝ) ≤ 1) le_rfl ht0 ht'
    linarith
  have hAa : 0 < 6 / tb + 4 * sa ^ 2 / tb ^ 2 + 4 * l2a / tb ^ 7 + 1 / tb ^ 3 + R := by
    have : 0 ≤ 4 * l2a / tb ^ 7 := div_nonneg (by linarith) (by positivity)
    have : 0 < 6 / tb := by positivity
    have : 0 ≤ 4 * sa ^ 2 / tb ^ 2 := by positivity
    have : 0 ≤ 1 / tb ^ 3 := by positivity
    linarith
  have hD := mul_le_mul (mul_le_mul ht hA hAa.le ht0.le) hL4 hL4a.le
    (mul_nonneg ht0.le (hAa.le.trans hA))
  have hnt : 0 ≤ 7 / 10 - 1 / t - 4 / t ^ 3 := by
    have h1 : 1 / t ≤ 1 / ta := one_div_le_one_div_of_le hta0 ht
    have h2 : 4 / t ^ 3 ≤ 4 / ta ^ 3 := div_pow_le_div_pow (by norm_num) le_rfl hta0 ht
    linarith
  have hN : (7 / 10 - 1 / t - 4 / t ^ 3) * s ≤ (7 / 10 - 1 / tb - 4 / tb ^ 3) * sb := by
    have h1 : 1 / tb ≤ 1 / t := one_div_le_one_div_of_le ht0 ht'
    have h2 : 4 / tb ^ 3 ≤ 4 / t ^ 3 := div_pow_le_div_pow (by norm_num) le_rfl ht0 ht'
    exact mul_le_mul (by linarith) hs' hs0 (by linarith)
  have hDa : 0 < ta * (6 / tb + 4 * sa ^ 2 / tb ^ 2 + 4 * l2a / tb ^ 7 + 1 / tb ^ 3 + R) * L4a :=
    mul_pos (mul_pos hta0 hAa) hL4a
  rw [div_le_iff₀ (hDa.trans_le hD)]
  have hw0 : 0 ≤ w := by
    by_contra hneg
    have : w * (ta * (6 / tb + 4 * sa ^ 2 / tb ^ 2 + 4 * l2a / tb ^ 7 + 1 / tb ^ 3 + R) * L4a)
      < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hDa
    have : 0 ≤ (7 / 10 - 1 / tb - 4 / tb ^ 3) * sb := (mul_nonneg hnt hs0).trans hN
    linarith
  exact hN.trans (hw.trans (mul_le_mul_of_nonneg_left hD hw0))

/-- Enclosure of `a^{1/3}` from rational cubes `ta³ ≤ a ≤ tb³`. -/
theorem cbrt_between {a ta tb : ℝ} (ha : 0 ≤ a) (hta : 0 ≤ ta) (h1 : ta ^ 3 ≤ a)
    (h2 : a ≤ tb ^ 3) : ta ≤ a ^ ((1 : ℝ) / 3) ∧ a ^ ((1 : ℝ) / 3) ≤ tb := by
  have e : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by rw [rpow_third_pow ha]; norm_num
  have h0 : 0 ≤ a ^ ((1 : ℝ) / 3) := rpow_nonneg ha _
  have htb : 0 ≤ tb := by
    by_contra h
    have : tb ^ 3 < 0 := Odd.pow_neg (by decide) (not_le.1 h)
    linarith
  constructor
  · rw [← pow_le_pow_iff_left₀ hta h0 (by norm_num : (3 : ℕ) ≠ 0), e]; exact h1
  · rw [← pow_le_pow_iff_left₀ h0 htb (by norm_num : (3 : ℕ) ≠ 0), e]; exact h2

/-- One table entry: `lo ≤ tableBound ℓ ≤ hi` from rational data (all side conditions are
rational inequalities, checked by `norm_num` at each instance). -/
theorem table_entry {ℓ k ea eb ta tb sa sb R R' lo hi : ℝ} (hℓ : 1 < ℓ) (hea : ea ≤ ℓ)
    (heb : ℓ ≤ eb) (hlog : log ℓ = k * log 10) (hk : 0 < k)
    (hta : 1 ≤ ta) (h1 : ta ^ 3 ≤ ea) (h2 : eb ≤ tb ^ 3) (hsa : 0 ≤ sa)
    (h3 : sa ^ 3 ≤ k * 2.302585092) (h4 : k * 2.302585094 ≤ sb ^ 3)
    (hnum : 0 ≤ 7 / 10 - 1 / ta - 4 / ta ^ 3)
    (hR0 : 0 ≤ R) (hR : 2 * sb ^ 2 / ta ^ 2 + 2 * 0.6931471808 / ta ^ 7 +
      2 * (0.6931471808 + 2.302585094 + 2) / ta ^ 3 ≤ R ^ 2)
    (hlo0 : 0 ≤ lo) (hlo : lo * (tb * (6 / ta + 4 * sb ^ 2 / ta ^ 2 + 4 * 0.6931471808 / ta ^ 7 +
      1 / ta ^ 3 + R) * (2 * 0.6931471808)) ≤ (7 / 10 - 1 / ta - 4 / ta ^ 3) * sa)
    (hR'0 : 0 ≤ R') (hR' : R' ^ 2 ≤ 2 * sa ^ 2 / tb ^ 2 + 2 * 0.6931471803 / tb ^ 7 +
      2 * (0.6931471803 + 2.302585092 + 2) / tb ^ 3)
    (hhi : (7 / 10 - 1 / tb - 4 / tb ^ 3) * sb ≤ hi * (ta * (6 / tb + 4 * sa ^ 2 / tb ^ 2 +
      4 * 0.6931471803 / tb ^ 7 + 1 / tb ^ 3 + R') * (2 * 0.6931471803))) :
    lo ≤ tableBound ℓ ∧ tableBound ℓ ≤ hi := by
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have hc : log (20 * exp 2) = log 2 + log 10 + 2 := by
    rw [log_mul (by norm_num) (exp_pos 2).ne', log_exp,
      show (20 : ℝ) = 2 * 10 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hL4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  obtain ⟨ht1, ht2⟩ := cbrt_between (ta := ta) (tb := tb) (by linarith) (by linarith)
    (h1.trans hea) (heb.trans h2)
  have hl0 : 0 ≤ log ℓ := log_nonneg hℓ.le
  obtain ⟨hs1, hs2⟩ := cbrt_between (ta := sa) (tb := sb) hl0 hsa (by rw [hlog]; nlinarith)
    (by rw [hlog]; nlinarith)
  rw [tableBound_eq hℓ]
  constructor
  · exact tableBoundTS_ge (l2b := 0.6931471808) (cb := 0.6931471808 + 2.302585094 + 2)
      (L4b := 2 * 0.6931471808) hta ht1 ht2 hsa hs1 hs2 (by linarith) l2b.le
      (by rw [hc]; linarith) (by rw [hc]; linarith) (by rw [hL4]; linarith)
      (by rw [hL4]; linarith) hR0 hR hnum hlo0 hlo
  · exact tableBoundTS_le (l2a := 0.6931471803) (ca := 0.6931471803 + 2.302585092 + 2)
      (L4a := 2 * 0.6931471803) hta ht1 ht2 hsa hs1 hs2 (by norm_num) l2a.le (by norm_num)
      (by rw [hc]; linarith) (by norm_num) (by rw [hL4]; linarith) hR'0 hR' hnum hhi

/-- Table of §5.3, `ℓ = 10^{2.5}`: the bound lies in `[0.0652, 0.0653]`, so the entry `0.065` is
a lower bound. -/
theorem table_2_5 : (652 / 10000 : ℝ) ≤ tableBound ((10 : ℝ) ^ ((5 : ℝ) / 2)) ∧
    tableBound ((10 : ℝ) ^ ((5 : ℝ) / 2)) ≤ 653 / 10000 := by
  have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ ((5 : ℝ) / 2) := rpow_nonneg (by norm_num) _
  have hsq : ((10 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hea : (316.2277660168379331 : ℝ) ≤ (10 : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hpos (by norm_num : (2 : ℕ) ≠ 0), hsq]; norm_num
  have heb : (10 : ℝ) ^ ((5 : ℝ) / 2) ≤ 316.2277660168379332 := by
    rw [← pow_le_pow_iff_left₀ hpos (by norm_num) (by norm_num : (2 : ℕ) ≠ 0), hsq]; norm_num
  exact table_entry (k := 5 / 2) (ta := 6.8129206905796128) (tb := 6.8129206905796129)
    (sa := 1.792194880460441) (sb := 1.7921948809793347) (R := 0.4123070315078905)
    (R' := 0.4123070313915278) (by linarith) hea heb
    (by rw [log_rpow (by norm_num)]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table of §5.3, `ℓ = 10^3`: the entry `0.079` is a lower bound. -/
theorem table_3 : (792 / 10000 : ℝ) ≤ tableBound ((10 : ℝ) ^ 3) ∧
    tableBound ((10 : ℝ) ^ 3) ≤ 793 / 10000 :=
  table_entry (k := 3) (ta := 10) (tb := 10) (sa := 1.9044912473664929)
    (sb := 1.9044912479178997) (R := 0.2872861664733507) (R' := 0.28728616639154)
    (by norm_num) le_rfl le_rfl (by rw [log_pow]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Table of §5.3, `ℓ = 10^4`: the entry `0.100` is a lower bound. -/
theorem table_4 : (1001 / 10000 : ℝ) ≤ tableBound ((10 : ℝ) ^ 4) ∧
    tableBound ((10 : ℝ) ^ 4) ≤ 1002 / 10000 :=
  table_entry (k := 4) (ta := 21.5443469003188372) (tb := 21.5443469003188373)
    (sa := 2.0961638483202466) (sb := 2.0961638489271483) (R := 0.1411803834946684)
    (R' := 0.1411803834540706)
    (by norm_num) le_rfl le_rfl (by rw [log_pow]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Table of §5.3, `ℓ = 10^6`: the entry `0.123` is a lower bound; `0.124` would not be
(the value is `≤ 0.12392`). -/
theorem table_6 : (1239 / 10000 : ℝ) ≤ tableBound ((10 : ℝ) ^ 6) ∧
    tableBound ((10 : ℝ) ^ 6) ≤ 12392 / 100000 :=
  table_entry (k := 6) (ta := 100) (tb := 100) (sa := 2.3995086118975884)
    (sb := 2.3995086125923174) (R := 0.0340810765813583) (R' := 0.0340810765715022)
    (by norm_num) le_rfl le_rfl (by rw [log_pow]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Table of §5.3, `ℓ = 10^{10}`: the entry `0.143` is a lower bound. -/
theorem table_10 : (1430 / 10000 : ℝ) ≤ tableBound ((10 : ℝ) ^ 10) ∧
    tableBound ((10 : ℝ) ^ 10) ≤ 1431 / 10000 :=
  table_entry (k := 10) (ta := 2154.4346900318837217) (tb := 2154.4346900318837218)
    (sa := 2.8449320385749256) (sb := 2.8449320393986179) (R := 0.001867737180297)
    (R' := 0.0018677371797561)
    (by norm_num) le_rfl le_rfl (by rw [log_pow]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Table of §5.3, `ℓ = 10^{20}`: the entry `0.163` is a lower bound; `0.164` would not be
(the value is `≤ 0.16352`). -/
theorem table_20 : (1635 / 10000 : ℝ) ≤ tableBound ((10 : ℝ) ^ 20) ∧
    tableBound ((10 : ℝ) ^ 20) ≤ 16352 / 100000 :=
  table_entry (k := 20) (ta := 4641588.83361277889241) (tb := 4641588.8336127788924101)
    (sa := 3.5843897609208821) (sb := 3.5843897619586693) (R := 0.0000010921029433)
    (R' := 0.0000010921029429)
    (by norm_num) le_rfl le_rfl (by rw [log_pow]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Table of §5.3, `ℓ = 10^{30}`: the entry `0.175` is a lower bound; `0.176` would not be
(the value is `≤ 0.17555`). -/
theorem table_30 : (1755 / 10000 : ℝ) ≤ tableBound ((10 : ℝ) ^ 30) ∧
    tableBound ((10 : ℝ) ^ 30) ≤ 17555 / 100000 :=
  table_entry (k := 30) (ta := 10000000000) (tb := 10000000000) (sa := 4.1031020101884658)
    (sb := 4.1031020113764356) (R := 0.0000000005802663) (R' := 0.0000000005802662)
    (by norm_num) le_rfl le_rfl (by rw [log_pow]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The Langevin bound `(18.01)^{-1} h ℓ L₂*/log L₂*` in units of
`g = h ℓ^{4/3}/(log ℓ)^{1/3}`. -/
noncomputable def langevinAtSwitch (ℓ : ℝ) : ℝ :=
  1 / 18.01 * ℓ * logLogSwitch ℓ / log (logLogSwitch ℓ) /
      (ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3))

/-- `langevinAtSwitch ℓ = 3 / (18.01 (1 + 2 log₂ ℓ / log ℓ))`. -/
theorem langevinAtSwitch_eq {ℓ : ℝ} (hℓ : exp 1 < ℓ) :
    langevinAtSwitch ℓ = 3 / (18.01 * (1 + 2 * (log (log ℓ) / log ℓ))) := by
  have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
  have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
  have hu0 : 0 < log ℓ := by linarith
  have hlogu : 0 < log (log ℓ) := log_pos hu1
  unfold langevinAtSwitch logLogSwitch
  have hlogL : log (ℓ ^ ((1 : ℝ) / 3) * log ℓ ^ ((2 : ℝ) / 3)) =
      log ℓ / 3 + 2 / 3 * log (log ℓ) := by
    rw [log_mul (rpow_pos_of_pos hℓ0 _).ne' (rpow_pos_of_pos hu0 _).ne', log_rpow hℓ0,
      log_rpow hu0]
    ring
  rw [hlogL]
  have h4 : ℓ ^ ((4 : ℝ) / 3) = ℓ * ℓ ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, rpow_add hℓ0, rpow_one]
  have h3 : log ℓ ^ ((2 : ℝ) / 3) * log ℓ ^ ((1 : ℝ) / 3) = log ℓ := by
    rw [← rpow_add hu0]; norm_num
  have ht0 : 0 < ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hℓ0 _
  have hs0 : 0 < log ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hu0 _
  have hD : 0 < log ℓ / 3 + 2 / 3 * log (log ℓ) := by positivity
  rw [h4]
  have key : 1 / 18.01 * ℓ * (ℓ ^ ((1 : ℝ) / 3) * log ℓ ^ ((2 : ℝ) / 3)) /
      (log ℓ / 3 + 2 / 3 * log (log ℓ)) / (ℓ * ℓ ^ ((1 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3)) =
      1 / 18.01 * (log ℓ ^ ((2 : ℝ) / 3) * log ℓ ^ ((1 : ℝ) / 3)) /
        (log ℓ / 3 + 2 / 3 * log (log ℓ)) := by
    field_simp
  rw [key, h3]
  field_simp

/-- `log 10^{2.5} = 2.5 log 10`, and the endpoints of the range of `ℓ`. -/
theorem log_rpow_ten {ℓ : ℝ} (h1 : (10 : ℝ) ^ ((5 : ℝ) / 2) ≤ ℓ) (h2 : ℓ ≤ 10 ^ 30) :
    5 / 2 * log 10 ≤ log ℓ ∧ log ℓ ≤ 30 * log 10 ∧ exp 1 < ℓ := by
  have hpos : 0 < (10 : ℝ) ^ ((5 : ℝ) / 2) := rpow_pos_of_pos (by norm_num) _
  have h100 : (100 : ℝ) ≤ (10 : ℝ) ^ ((5 : ℝ) / 2) := by
    calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  refine ⟨?_, ?_, by linarith⟩
  · rw [← log_rpow (by norm_num)]; exact log_le_log hpos h1
  · have := log_le_log (by linarith) h2
    rw [log_pow] at this; push_cast at this; exact this

/-- **Langevin range** (paper, corrected): for `10^{2.5} ≤ ℓ ≤ 10^{30}`,
`0.10 ≤ (18.01)^{-1} ℓ L₂*/log L₂* / (g/h) ≤ 0.149`. -/
theorem langevin_range {ℓ : ℝ} (h1 : (10 : ℝ) ^ ((5 : ℝ) / 2) ≤ ℓ) (h2 : ℓ ≤ 10 ^ 30) :
    1 / 10 ≤ langevinAtSwitch ℓ ∧ langevinAtSwitch ℓ ≤ 149 / 1000 := by
  obtain ⟨hua, hub, hℓe⟩ := log_rpow_ten h1 h2
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  rw [langevinAtSwitch_eq hℓe]
  set u₀ := 5 / 2 * log 10 with hu₀
  set u₁ := 30 * log 10 with hu₁
  set u := log ℓ with hu
  have hu0e : exp 1 ≤ u₀ := by linarith
  -- `y(u) ≤ y(u₀)` and `y(u) ≥ y(u₁)`, `y = log ∘ (·) / ·` antitone on `[e, ∞)`
  have hyU : log u / u ≤ log u₀ / u₀ :=
    Real.log_div_self_antitoneOn hu0e (by linarith : exp 1 ≤ u) hua
  have hyL : log u₁ / u₁ ≤ log u / u :=
    Real.log_div_self_antitoneOn (by linarith : exp 1 ≤ u) (by linarith : exp 1 ≤ u₁) hub
  -- `log u₀ ≤ log 4 + (u₀/4 - 1)`
  have hl0 : log u₀ ≤ 2 * log 2 + (u₀ / 4 - 1) := by
    have := log_le_sub_one_of_pos (by linarith : 0 < u₀ / 4)
    rw [log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at this
    push_cast at this; linarith
  have hy0 : log u₀ / u₀ ≤ 33 / 100 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  -- `log u₁ ≥ log 64 = 6 log 2`
  have hl1 : 6 * log 2 ≤ log u₁ := by
    have := log_le_log (by norm_num) (show (64 : ℝ) ≤ u₁ by linarith)
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow] at this; push_cast at this; linarith
  have hy1 : 6 / 100 ≤ log u₁ / u₁ := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hy : 0 ≤ log u / u := div_nonneg (log_nonneg (by linarith)) (by linarith)
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- **The earlier printed upper bound `0.148` was too small**: at `ℓ = 10^{30}` the Langevin
bound exceeds `0.148 g` (the paper now prints `0.149`). -/
theorem langevin_gt_148 : 148 / 1000 < langevinAtSwitch ((10 : ℝ) ^ 30) := by
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  rw [langevinAtSwitch_eq (by norm_num; linarith), log_pow]
  push_cast
  set u₁ := 30 * log 10 with hu₁
  have hl1 : log u₁ ≤ 6 * log 2 + (u₁ / 64 - 1) := by
    have := log_le_sub_one_of_pos (by linarith : 0 < u₁ / 64)
    rw [log_div (by linarith) (by norm_num), show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow] at this
    push_cast at this; linarith
  have hy1 : log u₁ / u₁ ≤ 62 / 1000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hy : 0 ≤ log u₁ / u₁ := div_nonneg (log_nonneg (by linarith)) (by linarith)
  rw [lt_div_iff₀ (by positivity)]; linarith

end LargePrimeGaps
