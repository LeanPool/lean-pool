/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Base101Graph
public import LeanPool.SparseCirculantTwists.Base101Trig

/-! # Base101 -/

@[expose] public section

noncomputable section
namespace Twist
section Scale

variable {m : ℕ}

private theorem first_zero101 {p : ZMod (101 ^ m)} (hp : p ≠ 0) :
    ∃ ℓ : ℕ, ℓ < m ∧ p * (↑(101 ^ ℓ : ℕ)) ≠ 0 ∧ p * (↑(101 ^ (ℓ + 1) : ℕ)) = 0 := by
  have h : ∃ i : ℕ, p * (↑(101 ^ i : ℕ)) = 0 := ⟨m, by simp⟩
  have hmin := Nat.find_spec h
  have hle : Nat.find h ≤ m := Nat.find_min' h (by simp)
  cases he : Nat.find h with
  | zero =>
    rw [he] at hmin
    simp [hp] at hmin
  | succ ℓ =>
    rw [he] at hmin hle
    exact ⟨ℓ, hle, Nat.find_min h (by omega), hmin⟩


private theorem pick_digit101 {z : ZMod (101 ^ m)} {r : ℕ} (hr : r + 1 = m)
    (hne : z ≠ 0) (hz : z * 101 = 0) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 50 ∧
      (z = ↑(t * 101 ^ r : ℕ) ∨ z = -↑(t * 101 ^ r : ℕ)) := by
  have hd : (101 : ℕ) ^ m ∣ z.val * 101 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [hz]
  have hpow : (101 : ℕ) ^ m = 101 ^ r * 101 := by rw [← hr, pow_succ]
  have hd₀ : 101 ^ r * 101 ∣ z.val * 101 := dvd_trans (dvd_of_eq hpow.symm) hd
  have hd' := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < (101 : ℕ)) hd₀
  obtain ⟨u, hu⟩ := hd'
  have hu' : z.val = u * 101 ^ r := hu.trans (Nat.mul_comm _ _)
  have hlt : u < 101 := by
    have hv := z.val_lt
    rw [hu', hpow, Nat.mul_comm (101 ^ r) 101] at hv
    exact lt_of_mul_lt_mul_right hv (Nat.zero_le _)
  have he : z = ↑(u * 101 ^ r : ℕ) := by rw [← hu', ZMod.natCast_zmod_val]
  have hu0 : u ≠ 0 := by intro h; simp [h] at he; contradiction
  by_cases h : u ≤ 50
  · exact ⟨u, by omega, h, Or.inl he⟩
  · refine ⟨101 - u, by omega, by omega, Or.inr ?_⟩
    rw [eq_neg_iff_add_eq_zero, he, ← Nat.cast_add, ← add_mul,
      Nat.add_sub_of_le hlt.le, mul_comm, ← hpow, ZMod.natCast_self]


private theorem pow_end {r : ℕ} (hr : r + 1 = m) :
    (101 : ZMod (101 ^ m)) ^ r * 101 = 0 := by
  rw [← pow_succ, hr]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self (101 ^ m))

private theorem active_digit {p : ZMod (101 ^ m)} (hp : p ≠ 0) :
    ∃ ℓ t : ℕ, ℓ < m ∧ 1 ≤ t ∧ t ≤ 50 ∧
      (p * ↑(level101 m ℓ) = ↑(t * 101 ^ (m - 1) : ℕ) ∨
       p * ↑(level101 m ℓ) = -↑(t * 101 ^ (m - 1) : ℕ)) := by
  obtain ⟨ℓ, hl, h₀, h₁⟩ := first_zero101 hp
  have hne : p * (↑(level101 m ℓ)) ≠ 0 := by
    rw [level101, Nat.cast_mul, ← mul_assoc, Nat.cast_pow 3, Nat.cast_ofNat]
    intro h
    exact h₀ (((unit_three101 m).pow (m - 1 - ℓ)).mul_right_cancel (by rw [zero_mul]; exact h))
  have hz : p * (↑(level101 m ℓ)) * 101 = 0 := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc] at h₁
    rw [level101, Nat.cast_mul, ← mul_assoc, mul_right_comm, h₁, zero_mul]
  obtain ⟨t, ht, ht', he⟩ := pick_digit101 (r := m - 1) (by omega) hne hz
  exact ⟨ℓ, t, hl, ht, ht', he⟩

/-- The representative s = digit101 t is congruent to ±3t modulo 101. -/
private theorem digit_reduction {t r : ℕ} (ht : t ≤ 50) (hr : r + 1 = m) :
    (↑(digit101 t) * (101 : ZMod (101 ^ m)) ^ r = ↑t * 101 ^ r * 3 ∨
     ↑(digit101 t) * (101 : ZMod (101 ^ m)) ^ r = -(↑t * 101 ^ r * 3)) := by
  have h : digit101 t = 3 * t ∨ digit101 t + 3 * t = 101 ∨ 3 * t = digit101 t + 101 := by
    unfold digit101
    omega
  have hzero := pow_end hr
  rcases h with h | h | h
  · left
    rw [h, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · right
    rw [eq_neg_iff_add_eq_zero]
    have he : (digit101 t : ZMod (101 ^ m)) + 3 * ↑t = 101 := by
      simpa using congrArg (fun z : ℕ => (z : ZMod (101 ^ m))) h
    linear_combination (101: ZMod (101 ^ m)) ^ r * he + hzero
  · left
    have he : (3: ZMod (101 ^ m)) * ↑t = ↑(digit101 t) + 101 := by
      simpa using congrArg (fun z : ℕ => (z : ZMod (101 ^ m))) h
    linear_combination - (101: ZMod (101 ^ m)) ^ r * he - hzero

private theorem level_mode {ℓ t : ℕ} (hl : ℓ < m) (ht : t ≤ 50) :
    ∃ k : ZMod (101 ^ m),
    (k * ↑(level101 m ℓ) = ↑(t * 101 ^ (m - 1) : ℕ) ∨
     k * ↑(level101 m ℓ) = -↑(t * 101 ^ (m - 1) : ℕ)) ∧
    (∀ i, ℓ < i → k * ↑(level101 m i) = 0) ∧
    ∀ i, i < ℓ → k * ↑(level101 m i) =
      ↑(digit101 t * 101 ^ (m - 1 - ℓ + i) * 3 ^ (ℓ - 1 - i) : ℕ) := by
  let d := m - 1 - ℓ
  have hd : d + ℓ + 1 = m := by unfold d; omega
  obtain ⟨u, hu⟩ := (unit_three101 m).pow (d + 1)
  let k : ZMod (101 ^ m) := (↑(digit101 t) * 101 ^ d) * ↑(u⁻¹)
  have hk : k * 3 ^ (d + 1) = ↑(digit101 t) * 101 ^ d := by
    unfold k
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨k, ?_, ?_, ?_⟩
  · have he : k * ↑(level101 m ℓ) * 3 = ↑(digit101 t) * 101 ^ (m - 1) := by
      simp only [level101, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show m - 1 = d + ℓ by omega, Nat.add_sub_cancel, pow_add]
      rw [pow_succ] at hk
      linear_combination (101: ZMod (101 ^ m)) ^ ℓ * hk
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rcases digit_reduction ht (r := m - 1) (m := m) (by omega) with h | h
    · exact Or.inl ((unit_three101 m).mul_right_cancel (he.trans h))
    · right
      apply (unit_three101 m).mul_right_cancel
      rw [neg_mul]
      exact he.trans h
  · intro i hi
    have hz : (101: ZMod (101 ^ m)) ^ (d + i) = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show m ≤ d + i by omega)
      rw [hr, pow_add, show (101 : ZMod (101 ^ m)) ^ m = 0 by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self (101 ^ m)), zero_mul]
    simp only [level101, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, k]
    rw [pow_add] at hz
    linear_combination (↑(digit101 t) * (↑(u⁻¹) : ZMod (101 ^ m)) * 3 ^ (m - 1 - i)) * hz
  · intro i hi
    simp only [level101, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show m - 1 - i = d + 1 + (ℓ - 1 - i) by omega, pow_add 3, pow_add 101]
    unfold d at hk ⊢
    linear_combination (101: ZMod (101 ^ m)) ^ i * 3 ^ (ℓ - 1 - i) * hk

end Scale

section Terms

variable {m : ℕ}

private theorem castCos {n : ℕ} [NeZero n] (p a : ZMod n) (w : ℕ)
    (h : p * a = (↑w : ZMod n) ∨ p * a = -↑w) :
    Real.cos (twist p a) = Real.cos (2 * Real.pi * w / n) := by
  have hm : Real.cos (angle (↑w : ZMod n)) = Real.cos (2 * Real.pi * w / n) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    have hd : (↑(w % n) : ℝ) + (n : ℝ) * ↑(w / n) = (w : ℝ) := by exact_mod_cast Nat.mod_add_div w n
    rw [← Real.cos_add_nat_mul_two_pi _ (w / n)]
    unfold angle
    rw [ZMod.val_natCast]
    congr 1
    rw [show (↑(w % n) : ℝ) = (w : ℝ) - n * ↑(w / n) by linarith only [hd]]
    field_simp
    ring
  rcases h with he | he
  · rw [twist, he, hm]
  · have e : Real.cos (angle (-(↑w : ZMod n))) = Real.cos (angle (↑w : ZMod n)) := by
      simpa only [twist, one_mul] using cos_neg_jump (1 : ZMod n) (↑w)
    rw [twist, he, e, hm]

private theorem topCos {p a : ZMod (101 ^ m)} {t : ℕ} (hm : 1 ≤ m) (c : ℕ)
    (h : p * a = ↑(t * 101 ^ (m - 1) : ℕ) ∨ p * a = -↑(t * 101 ^ (m - 1) : ℕ)) :
    Real.cos (twist p (↑c * a)) = Real.cos (2 * Real.pi * ↑(c * t : ℕ) / 101) := by
  have hh : p * (↑c * a) = ↑(c * t * 101 ^ (m - 1) : ℕ) ∨
      p * (↑c * a) = -↑(c * t * 101 ^ (m - 1) : ℕ) := by
    rw [mul_left_comm, mul_assoc c, Nat.cast_mul c]
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, mul_neg])
  rw [castCos _ _ _ hh, Nat.cast_mul (c * t)]
  push_cast
  have hp : (101 : ℝ) ^ m = 101 ^ (m - 1) * 101 := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hp]
  congr 1
  field_simp

private def unit101 (p k : ZMod (101 ^ m)) (i c : ℕ) : ℝ :=
  Real.cos (twist p (↑c * ↑(level101 m i))) *
    (1 - Real.cos (twist k (↑c * ↑(level101 m i))))

private def lowerPhase (ℓ t i : ℕ) : ℝ :=
  2 * Real.pi * t * 101 ^ i * 3 ^ (ℓ - 1 - i) / 101 ^ (ℓ + 1)

private theorem lower_term {k : ZMod (101 ^ m)} {i ℓ t : ℕ} (p : ZMod (101 ^ m))
    (hl : ℓ < m) (hk : k * ↑(level101 m i) = ↑(t * 101 ^ (m - 1 - ℓ + i) * 3 ^ (ℓ - 1 - i) : ℕ))
    (c : ℕ) : unit101 p k i c ≤ ((c : ℝ) * lowerPhase ℓ t i) ^ 2 / 2 := by
  have he : k * (↑c * ↑(level101 m i)) = ↑(c * (t * 101 ^ (m - 1 - ℓ + i) * 3 ^
    (ℓ - 1 - i)) : ℕ) := by
    rw [mul_left_comm, hk, Nat.cast_mul c]
  have hc : Real.cos (twist k (↑c * ↑(level101 m i))) =
      Real.cos ((c : ℝ) * lowerPhase ℓ t i) := by
    rw [castCos _ _ _ (Or.inl he)]
    congr 1
    unfold lowerPhase
    push_cast
    have hp : (101 : ℝ) ^ m = 101 ^ (m - 1 - ℓ) * 101 ^ (ℓ + 1) := by
      rw [← pow_add, show m - 1 - ℓ + (ℓ + 1) = m by omega]
    rw [hp, pow_add 101 (m - 1 - ℓ)]
    field_simp
  unfold unit101
  rw [hc]
  apply le_trans (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _)) (Real.cos_le_one _))
  linarith only [Real.one_sub_sq_div_two_le_cos (x := (c : ℝ) * lowerPhase ℓ t i)]

private theorem sum_digits (g : ℕ → ℝ) :
    ∑ c ∈ digits101, g c = g 1 + g 3 + g 10 + g 30 := by
  simp [digits101, add_assoc]

end Terms

private theorem lower101_estimate (ℓ s : ℕ) (f : ℕ → ℝ)
    (h : ∀ i < ℓ, f i ≤ 505 * (lowerPhase ℓ s i) ^ 2) :
    (∑ i ∈ Finset.range ℓ, f i) ≤ 2 * ((s : ℝ) / 101) ^ 2 := by
  let y (i : ℕ) := 2 * Real.pi * s * 101 ^ i * 3 ^ (ℓ - i) / 101 ^ (ℓ + 1)
  have hsum : 20 * (∑ i ∈ Finset.range ℓ, f i) ≤ y ℓ ^ 2 - y 0 ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => y i ^ 2)]
    apply Finset.sum_le_sum
    intro i hi
    have hlt := Finset.mem_range.mp hi
    have h₁ : y i = 3 * lowerPhase ℓ s i := by
      unfold y lowerPhase
      rw [show ℓ - i = ℓ - 1 - i + 1 by omega, pow_succ 3]
      ring
    have h₂ : y (i + 1) = 101 * lowerPhase ℓ s i := by
      unfold y lowerPhase
      rw [show ℓ - (i + 1) = ℓ - 1 - i by omega, pow_succ 101 i]
      ring
    rw [h₂, h₁]
    linarith only [h i hlt, sq_nonneg (lowerPhase ℓ s i)]
  have htop : y ℓ = 2 * Real.pi * s / 101 := by
    unfold y
    rw [Nat.sub_self, pow_zero, pow_succ]
    field_simp
  rw [htop] at hsum
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  linarith only [hsum, sq_nonneg (y 0), mul_le_mul_of_nonneg_right hpi (sq_nonneg (s : ℝ))]

section Results

variable {m : ℕ}

/-- Every nonzero twist has a strictly negative mode. -/
theorem block101_mode_negative {p : ZMod (101 ^ m)} (hp : p ≠ 0) :
    ∃ k : ZMod (101 ^ m), k ≠ 0 ∧ modeSum (block101 m) p k < 0 := by
  obtain ⟨ℓ, t, hl, ht, ht', hp₁⟩ := active_digit hp
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := level_mode hl ht'
  let f (i : ℕ) := ∑ c ∈ digits101, unit101 p k i c
  have hsum : modeSum (block101 m) p k = 2 * ∑ i ∈ Finset.range m, f i := by
    unfold modeSum
    exact block101_sum _ (by intro a; simp only [cos_neg_jump])
  have hz (i : ℕ) (hi : ℓ < i) : f i = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have h : k * (↑c * ↑(level101 m i)) = 0 := by
      rw [mul_left_comm, hk₂ i hi, mul_zero]
    unfold unit101 twist
    rw [h]
    simp [angle]
  have he : (∑ i ∈ Finset.range (ℓ + 1), f i) = ∑ i ∈ Finset.range m, f i := by
    apply Finset.sum_subset (Finset.range_mono hl)
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact hz i (by omega)
  have htop : f ℓ + 2 * ((digit101 t: ℝ) / 101) ^ 2 < 0 := by
    have hs (c : ℕ) : unit101 p k ℓ c = leading101 (c * t) := by
      unfold unit101 leading101
      rw [topCos (by omega) c hp₁, topCos (by omega) c hk₁]
    unfold f
    rw [sum_digits, hs, hs, hs, hs, one_mul]
    exact leading101_bound ht ht'
  have hlow := lower101_estimate ℓ (digit101 t) f (by
    intro i hi
    have b := lower_term p hl (hk₃ i hi)
    unfold f
    rw [sum_digits]
    have ht₀ := add_le_add (add_le_add (add_le_add (b 1) (b 3)) (b 10)) (b 30)
    apply ht₀.trans
    push_cast
    linarith)
  have hneg : modeSum (block101 m) p k < 0 := by
    rw [hsum, ← he, Finset.sum_range_succ]
    linarith only [htop, hlow]
  refine ⟨k, ?_, hneg⟩
  intro hk
  simp [hk, modeSum, twist, angle] at hneg


theorem block101_negative_direction {p : ZMod (101 ^ m)} (hp : p ≠ 0) :
    ∃ x : ZMod (101 ^ m) → ℝ, x ≠ 0 ∧ ∑ u, x u = 0 ∧
      form (circulant (block101 m)) (twist p) x < 0 := by
  obtain ⟨k, _, hk⟩ := block101_mode_negative hp
  exact negative_direction_of_mode hk

theorem block101_unstable {p : ZMod (101 ^ m)} (hp : p ≠ 0) :
    ¬ Stable (block101 m) p := by
  obtain ⟨x, hx, hsum, hneg⟩ := block101_negative_direction hp
  exact fun hs => (not_lt_of_ge hneg.le) (hs x hx hsum)

theorem block101_family (hm : 1 ≤ m) :
    (circulant (block101 m)).Connected ∧
    (∀ u, (circulant (block101 m)).degree u = 8 * m) ∧
    ∀ p : ZMod (101 ^ m), p ≠ 0 → ¬ Stable (block101 m) p :=
  ⟨block101_connected hm, block101_degree m, fun _ hp => block101_unstable hp⟩

theorem block101_min_bounds (hm : 1 ≤ m) :
    ⌈Real.logb 2 (Nat.cast ((101 : ℕ) ^ m) : ℝ)⌉₊ ≤ minNoStableDegree (101 ^ m) ∧
    minNoStableDegree (101 ^ m) ≤ 8 * m := by
  have h : 8 * m ∈ noStableDegrees (101 ^ m) :=
    ⟨block101 m, block101_connected hm, block101_degree m 0, fun _ hp => block101_unstable hp⟩
  exact ⟨lower_minNoStableDegree ⟨_, h⟩, Nat.sInf_le h⟩

/-- The bound on the block101 subsequence has a coefficient strictly below 2. -/
theorem block101_ratio (hm : 1 ≤ m) :
    (minNoStableDegree (101 ^ m) : ℝ) / Real.logb 2 (Nat.cast ((101 : ℕ) ^ m) : ℝ)
      ≤ 8 / Real.logb 2 101 ∧ 8 / Real.logb 2 101 < 2 := by
  have hlog : 4 < Real.logb 2 101 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 101)]
    norm_num [show (4 : ℝ) = Nat.cast 4 by norm_num, Real.rpow_natCast]
  have hpos : 0 < Real.logb 2 101 := by linarith only [hlog]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  constructor
  · rw [div_le_div_iff₀ (mul_pos hm' hpos) hpos, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hpos.le
    exact_mod_cast (block101_min_bounds hm).2
  · rw [div_lt_iff₀ hpos]
    linarith only [hlog]

end Results

/-- The block101 subsequence controls the lower limit, without an assertion
about the upper limit. -/
theorem liminf_degreeLogRatio_block101 :
    Filter.liminf degreeLogRatio Filter.atTop ≤ 8 / Real.logb 2 101 ∧
    8 / Real.logb 2 101 < 4 / Real.logb 2 10 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hsmall : 0 < Real.logb 2 10 := Real.logb_pos hb (by norm_num)
  have hbig : 0 < Real.logb 2 101 := Real.logb_pos hb (by norm_num)
  have hlog : Real.logb 2 ((10 : ℝ) ^ 2) < Real.logb 2 101 :=
    Real.logb_lt_logb hb (by norm_num) (by norm_num)
  rw [Real.logb_pow, Nat.cast_ofNat] at hlog
  refine ⟨?_, (div_lt_div_iff₀ hbig hsmall).mpr (by linarith only [hlog])⟩
  apply Filter.liminf_le_of_le
  · apply Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
    apply Filter.Eventually.of_forall
    intro n
    unfold degreeLogRatio
    split
    · exact le_rfl
    · rename_i h
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact div_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hn)
  · intro b hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb
    have hpow : N ≤ (101 : ℕ) ^ (N + 1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_self (by decide : 1 < (101 : ℕ))).le
    have h := hN _ hpow
    rw [degreeLogRatio, dite_eq_right (pow_ne_zero _ (by decide : (101 : ℕ) ≠ 0))] at h
    exact h.trans (block101_ratio (m := N + 1) (by omega)).1

end Twist
