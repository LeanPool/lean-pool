/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMissingBitSelectedError

/-! # Cubic Missing Bit Rate -/

@[expose] public section

namespace U1.Chi

private theorem square_le_two_pow (t : ℕ) (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    have hstep : (t + 1) * (t + 1) ≤ 2 * (t * t) :=
      by
      have h := Nat.mul_le_mul_right t (show 3 ≤ t by omega)
      nlinarith
    omega

private theorem half_pow_double (k t : ℕ) :
    (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ ((2 * k + 1) * t) = (1 / 2 : ℝ) ^ (2 * k * t) :=
  by
  rw [add_mul, one_mul, pow_add, mul_left_comm, ← mul_pow]
  norm_num

private theorem missingBitEnvelope_bound (ρ b : ℝ) (hρ : 0 ≤ ρ) (hs : ρ < 1) (hb : 0 ≤ b)
    (k K B t : ℕ) (hb' : b ≤ (1 / 2 : ℝ) ^ (4 * k + 2))
    (hB : ρ ^ B ≤ (1 / 2 : ℝ) ^ (2 * k + 1)) :
    (2 : ℝ) ^ t * b ^ ((t + 1) / 2) + (4 * (K : ℝ) * t) * (ρ ^ (B * t) / (1 - ρ)) ≤
      (1 + 4 * (K : ℝ) / (1 - ρ)) * (1 / 2 : ℝ) ^ (2 * k * t) :=
  by
  have he : (2 * k + 1) * t ≤ (4 * k + 2) * ((t + 1) / 2) :=
    by
    have hm := Nat.mul_le_mul_left (2 * k + 1) (show t ≤ 2 * ((t + 1) / 2) by omega)
    convert hm using 1; ring
  have hfirst : (2 : ℝ) ^ t * b ^ ((t + 1) / 2) ≤ (1 / 2 : ℝ) ^ (2 * k * t) := by
    calc
      _ ≤ (2 : ℝ) ^ t * ((1 / 2 : ℝ) ^ (4 * k + 2)) ^ ((t + 1) / 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hb' _) (by positivity)
      _ ≤ (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ ((2 * k + 1) * t) :=
        by
        rw [← pow_mul]
        exact
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) he)
            (by positivity)
      _ = _ := half_pow_double k t
  have ht : (t : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := t))
  have hsecond :
    (4 * (K : ℝ) * t) * (ρ ^ (B * t) / (1 - ρ)) ≤
      (4 * (K : ℝ) / (1 - ρ)) * (1 / 2 : ℝ) ^ (2 * k * t) :=
    by
    have hd : 0 < 1 - ρ := sub_pos.mpr hs
    calc
      _ = (4 * (K : ℝ) / (1 - ρ)) * ((t : ℝ) * (ρ ^ B) ^ t) := by rw [pow_mul]; ring
      _ ≤ (4 * (K : ℝ) / (1 - ρ)) * ((2 : ℝ) ^ t * ((1 / 2 : ℝ) ^ (2 * k + 1)) ^ t) := by
        gcongr
      _ = _ := by rw [← pow_mul, half_pow_double]
  linarith only [hfirst, hsecond]

private theorem missingBitDyadicFit (K n t l : ℕ) (hnt : n ≤ t)
    (hf : 2 ^ (2 * t + K + 3) ≤ l) : 2 * missingBitMaxTop n K t ≤ l / 2 :=
  by
  by_cases ht : t = 0
  · simp [ht, missingBitMaxTop]
  unfold missingBitMaxTop
  rw [ite_eq_right ht]
  have h : 2 * (2 ^ t * 2 ^ (K + 2 + (t - 1))) * 2 ≤ l :=
    by
    rw [show 2 * (2 ^ t * 2 ^ (K + 2 + (t - 1))) * 2 = 2 ^ (2 * t + K + 3)
        by
        rw [show 2 * t + K + 3 = 1 + (t + (K + 2 + (t - 1))) + 1 by omega]
        simp only [pow_add, pow_one]]
    exact hf
  have hm :=
    Nat.mul_le_mul_right (2 ^ (K + 2 + (t - 1)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hnt)
  omega

/-- For any power, the native two-level error envelope can be made at most
a constant times (l+1)⁻ᵏ with all leaves in the square of side l/2.
The choice is uniform in the anchor and ground field. -/
theorem missingBitEnvelope_polynomial (ρ a : ℝ) (hρ : 0 ≤ ρ) (hs : ρ < 1) (ha : 0 < a)
    (k : ℕ) :
    ∃ K L : ℕ,
      0 < K ∧
        0 < L ∧
          ∃ D : ℝ,
            0 < D ∧
              ∀ l : ℕ,
                L ≤ l →
                  ∃ t n M : ℕ,
                    2 * missingBitMaxTop n K t ≤ l / 2 ∧
                      3 * M < 2 ^ n ∧
                        (2 : ℝ) ^ t * (2 * Real.exp (-a * (K : ℝ))) ^ ((t + 1) / 2) +
                            (4 * (K : ℝ) * t) * (ρ ^ M / (1 - ρ)) ≤
                          D / (1 + (l : ℝ)) ^ k :=
  by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hb₁ : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  obtain ⟨K, hK'⟩ := exists_pow_lt_of_lt_one (half_pos (pow_pos hr (4 * k + 2))) hb₁
  have hK : 0 < K := by
    by_contra! h
    have hz : K = 0 := by omega
    rw [hz, pow_zero] at hK'
    have h := pow_le_one₀ hr.le (by norm_num [r]) (n := 4 * k + 2)
    linarith
  have hb : 2 * Real.exp (-a * (K : ℝ)) ≤ r ^ (4 * k + 2) :=
    by
    rw [mul_comm (-a), Real.exp_natCast_mul]
    linarith only [hK']
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one (pow_pos hr (2 * k + 1)) hs
  let T := 3 * B + 4
  let L := 2 ^ (2 * T + K + 3)
  let A : ℝ := 1 + 4 * (K : ℝ) / (1 - ρ)
  let D := A * (2 : ℝ) ^ ((K + 5) * k)
  have hA : 0 < A := by
    dsimp [A]
    exact
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) (sub_pos.mpr hs).le)
  have hD : 0 < D := by positivity
  refine ⟨K, L, hK, by dsimp [L]; positivity, D, hD, ?_⟩
  intro l hl
  have hl₀ : 0 < l := lt_of_lt_of_le (by dsimp [L]; positivity) hl
  have hlog : 2 * T + K + 3 ≤ l.log2 := (Nat.le_log2 hl₀.ne').2 hl
  let t := (l.log2 - (K + 3)) / 2
  have htT : T ≤ t := by dsimp [t]; omega
  have ht₁ : 2 * t + K + 3 ≤ l.log2 := by dsimp [t]; omega
  have ht₂ : l.log2 < 2 * t + K + 5 := by dsimp [t]; omega
  have hl_low : 2 ^ (2 * t + K + 3) ≤ l := (Nat.le_log2 hl₀.ne').1 ht₁
  have hl_high : l + 1 ≤ 2 ^ (2 * t + K + 5) :=
    by
    have := (Nat.log2_lt hl₀.ne').1 ht₂
    omega
  have hMs : 3 * (B * t) < 2 ^ t :=
    by
    have ht₀ : 4 ≤ t := by dsimp [T] at htT; omega
    have htB : 3 * B < t := by dsimp [T] at htT; omega
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right htB (by omega)).trans_le (square_le_two_pow t ht₀)
  let n := (3 * (B * t)).log2 + 1
  have hn : n ≤ t := by
    by_cases hz : 3 * (B * t) = 0
    · simp [n, hz]
      dsimp [T] at htT
      omega
    · have := (Nat.log2_lt hz).2 hMs
      dsimp [n]
      omega
  have hspacing : 3 * (B * t) < 2 ^ n :=
    by
    by_cases hz : 3 * (B * t) = 0
    · rw [hz]; positivity
    · exact (Nat.log2_lt hz).1 (by dsimp [n]; omega)
  refine ⟨t, n, B * t, missingBitDyadicFit K n t l hn hl_low, hspacing, ?_⟩
  have hpoly := missingBitEnvelope_bound ρ _ hρ hs (by positivity) k K B t hb hB.le
  refine hpoly.trans ?_
  have hbase : 1 + (l : ℝ) ≤ (2 : ℝ) ^ (2 * t + K + 5) := by
    exact_mod_cast (show 1 + l ≤ (2 : ℕ) ^ (2 * t + K + 5) by omega)
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  apply (le_div_iff₀ (by positivity : 0 < (1 + (l : ℝ)) ^ k)).2
  calc
    _ ≤ (A * r ^ (2 * k * t)) * ((2 : ℝ) ^ (2 * t + K + 5)) ^ k :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = D := by
      have hexp : (2 * t + K + 5) * k = (K + 5) * k + 2 * k * t := by ring
      rw [← pow_mul, hexp, pow_add]
      dsimp [D]
      calc
        _ = A * (2 : ℝ) ^ ((K + 5) * k) * ((r * 2) ^ (2 * k * t)) := by rw [mul_pow]; ring
        _ = _ := by norm_num [r]

end U1.Chi
