/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Variance
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sturmian energy — Van der Corput discrepancy identity (Béjian–Faure)

Formalizes the Béjian–Faure series identity in Rolando’s Theorem 1.4(3) and §5.3, and the
discrepancy maximizer classification in the concluding part of Theorem 1.4:
- `distToInt x`: distance `‖x‖ = min (fract x) (1 - fract x)` to the nearest integer,
  proved equal to the minimum of `|x - k|` over `k : ℤ`.
- `bejianFaureDiscrepancy t`: the Béjian–Faure series `∑' j : ℕ, ‖t / 2^(j+1)‖`.
- `hasSum_bejianFaure`: `HasSum (fun j => ‖t / 2^(j+1)‖) (|A| - H(2, A))` where `A =
  binarySupport t`.
- `two_mul_bejianFaureDiscrepancy`: `2 * d_t = 2 * |A| - 2 * H(2, A)`, linking directly to
  the variance limit `V(t)` of Theorem T4.
- `bejianFaure_maximizers`: classification of all maximizers of `bejianFaureDiscrepancy t`
  under `t < 2^s` and `s2 t = r` (`2 ≤ r ≤ s`), with uniqueness when `gcd(s, r - 1) = 1`.
-/

@[expose] public section

namespace SturmianEnergy

/-- Distance from a real number `x` to the nearest integer: `‖x‖ = min (fract x) (1 - fract x)`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  unfold distToInt
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

lemma distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| := by
  unfold distToInt
  have hf_eq : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_or_gt k ⌊x⌋ with hle | hgt
  · have hle' : (k : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hle
    have hdiff : Int.fract x ≤ x - (k : ℝ) := by linarith
    exact (min_le_left _ _).trans (hdiff.trans (le_abs_self _))
  · have hge : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr hgt)
    have hdiff : 1 - Int.fract x ≤ (k : ℝ) - x := by linarith
    have habs : (k : ℝ) - x ≤ |x - (k : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact (min_le_right _ _).trans (hdiff.trans habs)

lemma exists_int_abs_sub_eq_distToInt (x : ℝ) : ∃ k : ℤ, |x - (k : ℝ)| = distToInt x := by
  unfold distToInt
  have hf_eq : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases h : Int.fract x ≤ 1 - Int.fract x
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h, ← hf_eq, abs_of_nonneg hf0]
  · push Not at h
    refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right (le_of_lt h)]
    have hsub : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
      push_cast; linarith
    rw [hsub, abs_neg, abs_of_pos (by linarith)]

/-- For `t : ℕ` and bit position `j`, the remainder `t % 2^j` equals the sum of `2^i`
over `i ∈ binarySupport t` with `i < j`. -/
lemma mod_two_pow_eq_sum_binarySupport (t j : ℕ) :
    t % 2 ^ j = ∑ i ∈ (binarySupport t).filter (· < j), 2 ^ i := by
  have hgeom : ∑ i ∈ Finset.range j, 2 ^ i + 1 = 2 ^ j := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]; omega
  have hsplit : t = (∑ i ∈ (binarySupport t).filter (· < j), 2 ^ i) +
      (∑ i ∈ (binarySupport t).filter (fun i => ¬ i < j), 2 ^ i) := by
    conv_lhs => rw [← sum_two_pow_binarySupport t]
    exact (Finset.sum_filter_add_sum_filter_not (binarySupport t) (· < j) (fun i => 2 ^ i)).symm
  have hdvd : 2 ^ j ∣ ∑ i ∈ (binarySupport t).filter (fun i => ¬ i < j), 2 ^ i := by
    apply Finset.dvd_sum
    intro i hi
    have hge : j ≤ i := by
      have := (Finset.mem_filter.mp hi).2; omega
    exact pow_dvd_pow 2 hge
  have hlt : ∑ i ∈ (binarySupport t).filter (· < j), 2 ^ i < 2 ^ j := by
    have hsub : (binarySupport t).filter (· < j) ⊆ Finset.range j := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hle : ∑ i ∈ (binarySupport t).filter (· < j), 2 ^ i ≤ ∑ i ∈ Finset.range j, 2 ^ i :=
      Finset.sum_le_sum_of_subset hsub
    omega
  rcases hdvd with ⟨q, hq⟩
  conv_lhs =>
    rw [hsplit, hq, show (∑ i ∈ (binarySupport t).filter (· < j), 2 ^ i) + 2 ^ j * q =
      (∑ i ∈ (binarySupport t).filter (· < j), 2 ^ i) + q * 2 ^ j by ring]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Normalized carry term `c_j(t) = (t % 2^j) / 2^j = ∑_{i ∈ A, i < j} 1 / 2^(j - i)`. -/
noncomputable def carryFrac (t j : ℕ) : ℝ :=
  ∑ i ∈ (binarySupport t).filter (· < j), (1 : ℝ) / (2 : ℝ) ^ (j - i)

lemma carryFrac_eq_mod_div (t j : ℕ) :
    carryFrac t j = ((t % 2 ^ j : ℕ) : ℝ) / (2 : ℝ) ^ j := by
  unfold carryFrac
  rw [mod_two_pow_eq_sum_binarySupport t j, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i < j := (Finset.mem_filter.mp hi).2
  have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ i * (2 : ℝ) ^ (j - i) := by
    rw [← pow_add]; congr 1; omega
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow, ← div_eq_mul_inv]
  have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
  have h2ji : (2 : ℝ) ^ (j - i) ≠ 0 := by positivity
  field_simp

lemma carryFrac_nonneg (t j : ℕ) : 0 ≤ carryFrac t j := by
  rw [carryFrac_eq_mod_div]; positivity

lemma carryFrac_lt_one (t j : ℕ) : carryFrac t j < 1 := by
  rw [carryFrac_eq_mod_div, div_lt_one (by positivity)]
  exact_mod_cast Nat.mod_lt t (by positivity : 0 < 2 ^ j)

/-- Indicator of bit `j` of `t` as a real number in `{0, 1}`. -/
noncomputable def bitReal (t j : ℕ) : ℝ :=
  if j ∈ binarySupport t then 1 else 0

lemma bitReal_eq_mod_div (t j : ℕ) :
    bitReal t j = (((t / 2 ^ j) % 2 : ℕ) : ℝ) := by
  unfold bitReal
  by_cases h : j ∈ binarySupport t
  · simp only [h, ↓reduceIte]
    rw [mem_binarySupport_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    simp [h]
  · simp only [h, ↓reduceIte]
    rw [mem_binarySupport_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    have h0 : (t / 2 ^ j) % 2 = 0 := by omega
    simp [h0]

/-- Pointwise Béjian–Faure identity:
`2 * ‖t / 2^(j+1)‖ = t_j + c_j - 2 * t_j * c_j`. -/
lemma two_mul_distToInt_div_two_pow (t j : ℕ) :
    2 * distToInt ((t : ℝ) / (2 : ℝ) ^ (j + 1)) =
      bitReal t j + carryFrac t j - 2 * bitReal t j * carryFrac t j := by
  have hdecomp : t = (t / 2 ^ (j + 1)) * 2 ^ (j + 1) +
      ((t / 2 ^ j) % 2) * 2 ^ j + (t % 2 ^ j) := by
    have h1 : t = (t / 2 ^ j) * 2 ^ j + t % 2 ^ j := by
      have := Nat.div_add_mod t (2 ^ j); linarith
    have h2 : t / 2 ^ j = (t / 2 ^ (j + 1)) * 2 + (t / 2 ^ j) % 2 := by
      have hdiv : t / 2 ^ (j + 1) = (t / 2 ^ j) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv]
      have := Nat.div_add_mod (t / 2 ^ j) 2
      linarith
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    calc t = (t / 2 ^ j) * 2 ^ j + t % 2 ^ j := h1
      _ = ((t / 2 ^ (j + 1)) * 2 + (t / 2 ^ j) % 2) * 2 ^ j + t % 2 ^ j := by
            conv_lhs => rw [h2]
      _ = (t / 2 ^ (j + 1)) * (2 * 2 ^ j) + ((t / 2 ^ j) % 2) * 2 ^ j + t % 2 ^ j := by ring
      _ = (t / 2 ^ (j + 1)) * 2 ^ (j + 1) + ((t / 2 ^ j) % 2) * 2 ^ j + t % 2 ^ j := by
            rw [← hpow]
  have hreal : (t : ℝ) / (2 : ℝ) ^ (j + 1) =
      ((t / 2 ^ (j + 1) : ℕ) : ℝ) + (bitReal t j + carryFrac t j) / 2 := by
    rw [bitReal_eq_mod_div, carryFrac_eq_mod_div]
    have hcast : (t : ℝ) = ((t / 2 ^ (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) +
        (((t / 2 ^ j) % 2 : ℕ) : ℝ) * (2 : ℝ) ^ j + ((t % 2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast hdecomp
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    have h2j1 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := pow_succ (2 : ℝ) j
    rw [hcast, h2j1]
    field_simp
    ring
  have hc0 : 0 ≤ carryFrac t j := carryFrac_nonneg t j
  have hc1 : carryFrac t j < 1 := carryFrac_lt_one t j
  have hfract : Int.fract ((t : ℝ) / (2 : ℝ) ^ (j + 1)) = (bitReal t j + carryFrac t j) / 2 := by
    rw [hreal]
    have hcast_int : ((t / 2 ^ (j + 1) : ℕ) : ℝ) = ((t / 2 ^ (j + 1) : ℤ) : ℝ) := by norm_cast
    rw [hcast_int, Int.fract_intCast_add]
    apply Int.fract_eq_self.mpr
    unfold bitReal
    split_ifs <;> constructor <;> linarith
  unfold distToInt
  rw [hfract]
  unfold bitReal
  split_ifs with h
  · have hmin : min ((1 + carryFrac t j) / 2) (1 - (1 + carryFrac t j) / 2) =
        1 - (1 + carryFrac t j) / 2 := min_eq_right (by linarith)
    rw [hmin]; ring
  · have hmin : min ((0 + carryFrac t j) / 2) (1 - (0 + carryFrac t j) / 2) =
        (0 + carryFrac t j) / 2 := min_eq_left (by linarith)
    rw [hmin]; ring

/-- The Béjian–Faure discrepancy series `d_t = ∑' j : ℕ, ‖t / 2^(j+1)‖`. -/
noncomputable def bejianFaureDiscrepancy (t : ℕ) : ℝ :=
  ∑' j : ℕ, distToInt ((t : ℝ) / (2 : ℝ) ^ (j + 1))

lemma hasSum_bitReal (t : ℕ) :
    HasSum (bitReal t) ((binarySupport t).card : ℝ) := by
  have hfin : HasSum (bitReal t) (∑ j ∈ binarySupport t, bitReal t j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp [bitReal, hj]
  have heq : ∑ j ∈ binarySupport t, bitReal t j = ((binarySupport t).card : ℝ) := by
    calc ∑ j ∈ binarySupport t, bitReal t j
        = ∑ j ∈ binarySupport t, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro j hj; simp [bitReal, hj]
      _ = ((binarySupport t).card : ℝ) := by simp
  rwa [heq] at hfin

lemma hasSum_bitReal_mul_carryFrac (t : ℕ) :
    HasSum (fun j => bitReal t j * carryFrac t j) (H 2 (binarySupport t)) := by
  have hfin : HasSum (fun j => bitReal t j * carryFrac t j)
      (∑ j ∈ binarySupport t, bitReal t j * carryFrac t j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp [bitReal, hj]
  have heq : ∑ j ∈ binarySupport t, bitReal t j * carryFrac t j = H 2 (binarySupport t) := by
    calc ∑ j ∈ binarySupport t, bitReal t j * carryFrac t j
        = ∑ j ∈ binarySupport t, ∑ i ∈ (binarySupport t).filter (· < j),
            (1 : ℝ) / (2 : ℝ) ^ (j - i) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [bitReal, hj, carryFrac]
      _ = ∑ i ∈ binarySupport t, ∑ j ∈ (binarySupport t).filter (i < ·),
            (1 : ℝ) / (2 : ℝ) ^ (j - i) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
      _ = H 2 (binarySupport t) := rfl
  rwa [heq] at hfin

lemma hasSum_carryFrac (t : ℕ) :
    HasSum (carryFrac t) ((binarySupport t).card : ℝ) := by
  have hterm : ∀ j : ℕ, carryFrac t j =
      ∑ i ∈ binarySupport t, (if i < j then (1 : ℝ) / (2 : ℝ) ^ (j - i) else 0) := by
    intro j
    unfold carryFrac
    rw [Finset.sum_filter]
  have hfun : carryFrac t = fun j =>
      ∑ i ∈ binarySupport t, (if i < j then (1 : ℝ) / (2 : ℝ) ^ (j - i) else 0) :=
    funext hterm
  rw [hfun]
  have hsingle : ∀ i ∈ binarySupport t,
      HasSum (fun j : ℕ => if i < j then (1 : ℝ) / (2 : ℝ) ^ (j - i) else 0) (1 : ℝ) := by
    intro i _
    have hgeom : HasSum (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (k + 1)) (1 : ℝ) := by
      have h0 : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ k) 2 := by
        have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 : ℝ) / 2 < 1)
        convert this using 1
        norm_num
      have h1 := h0.mul_left ((1 : ℝ) / 2)
      convert h1 using 1
      · ext k
        rw [pow_succ', one_div, one_div, mul_inv, inv_pow]
      · norm_num
    rw [← hasSum_nat_add_iff' (i + 1)]
    have hzero : ∑ j ∈ Finset.range (i + 1),
        (if i < j then (1 : ℝ) / (2 : ℝ) ^ (j - i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hji : ¬ i < j := by have := Finset.mem_range.mp hj; omega
      simp [hji]
    rw [hzero, sub_zero]
    convert hgeom using 1
    ext k
    have hlt : i < k + (i + 1) := by omega
    simp only [hlt, ↓reduceIte]
    have hsub : k + (i + 1) - i = k + 1 := by omega
    rw [hsub]
  have hsum := hasSum_sum hsingle
  convert hsum using 1
  simp

/-- Exact `HasSum` theorem for the Béjian–Faure discrepancy series:
`∑' j : ℕ, ‖t / 2^(j+1)‖ = |A| - H(2, A)` where `A = binarySupport t`. -/
theorem hasSum_bejianFaure (t : ℕ) :
    HasSum (fun j : ℕ => distToInt ((t : ℝ) / (2 : ℝ) ^ (j + 1)))
      (((binarySupport t).card : ℝ) - H 2 (binarySupport t)) := by
  have hcomb : HasSum
      (fun j : ℕ => bitReal t j + carryFrac t j - 2 * (bitReal t j * carryFrac t j))
      (((binarySupport t).card : ℝ) + ((binarySupport t).card : ℝ) -
        2 * H 2 (binarySupport t)) :=
    ((hasSum_bitReal t).add (hasSum_carryFrac t)).sub
      ((hasSum_bitReal_mul_carryFrac t).mul_left 2)
  have hhalf := hcomb.mul_left ((1 : ℝ) / 2)
  convert hhalf using 1
  · ext j
    have hpt := two_mul_distToInt_div_two_pow t j
    linarith
  · ring

/-- Exact identity `2 * d_t = 2 * |A| - 2 * H(2, A)`, matching the variance limit `V(t)`
of Theorem T4. -/
theorem two_mul_bejianFaureDiscrepancy (t : ℕ) :
    2 * bejianFaureDiscrepancy t =
      2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t) := by
  unfold bejianFaureDiscrepancy
  rw [(hasSum_bejianFaure t).tsum_eq]
  ring

/-- The Béjian–Faure discrepancy `d_t` equals half the variance limit of `s₂(n + t) - s₂(n)`. -/
theorem tendsto_varN_eq_two_mul_bejianFaure (t : ℕ) :
    Filter.Tendsto (varN t) Filter.atTop (nhds (2 * bejianFaureDiscrepancy t)) := by
  rw [two_mul_bejianFaureDiscrepancy t]
  exact theorem_T4 t

/-- The discrepancy maximizer classification at the end of Rolando’s Theorem 1.4.
Under `2 ≤ r ≤ s`, `t < 2^s`, and `s2 t = r`, `bejianFaureDiscrepancy t` is maximized
if and only if `binarySupport t = AStar s r` or `binarySupport t = R s (AStar s r)`. -/
theorem bejianFaure_maximizers {s r t : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (ht : t < 2 ^ s) (hs2 : s2 t = r) :
    (∀ t' : ℕ, t' < 2 ^ s → s2 t' = r →
      bejianFaureDiscrepancy t' ≤ bejianFaureDiscrepancy t) ↔
    (binarySupport t = AStar s r ∨ binarySupport t = R s (AStar s r)) := by
  have h_equiv :
      (∀ t' : ℕ, t' < 2 ^ s → s2 t' = r →
        bejianFaureDiscrepancy t' ≤ bejianFaureDiscrepancy t) ↔
      (∀ t' : ℕ, t' < 2 ^ s → s2 t' = r →
        2 * ((binarySupport t').card : ℝ) - 2 * H 2 (binarySupport t') ≤
        2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t)) := by
    constructor <;> intro h t' ht' hs2'
    · rw [← two_mul_bejianFaureDiscrepancy t', ← two_mul_bejianFaureDiscrepancy t]
      linarith [h t' ht' hs2']
    · have h2 := h t' ht' hs2'
      rw [← two_mul_bejianFaureDiscrepancy t', ← two_mul_bejianFaureDiscrepancy t] at h2
      linarith
  rw [h_equiv]
  exact arithmetic_variance_maximizers hr hrs ht hs2

/-- Uniqueness of the Béjian–Faure discrepancy maximizer when `gcd(s, r - 1) = 1`. -/
theorem bejianFaure_maximizer_unique {s r t : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hgcd : Nat.gcd s (r - 1) = 1) (ht : t < 2 ^ s) (hs2 : s2 t = r) :
    (∀ t' : ℕ, t' < 2 ^ s → s2 t' = r →
      bejianFaureDiscrepancy t' ≤ bejianFaureDiscrepancy t) ↔
    binarySupport t = AStar s r := by
  rw [bejianFaure_maximizers hr hrs ht hs2]
  have hsym := AStar_eq_R_iff hr hrs |>.mpr hgcd
  rw [← hsym, or_self]

end SturmianEnergy
