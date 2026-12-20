/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Ternary
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.IntervalCases

/-! Decimal circulants use the two jumps 10^i and 3·10^i at each scale. -/

@[expose] public section

noncomputable section
namespace Twist

/-- One scaled family of decimal place values in the cyclic group of order `10 ^ m`. -/
def decimalBlock (m c : ℕ) : Finset (ZMod (10 ^ m)) :=
  (Finset.range m).image fun i => ((c * 10 ^ i : ℕ) : ZMod (10 ^ m))

/-- The decimal construction with two jumps at each place value. -/
def decimal (m : ℕ) : Finset (ZMod (10 ^ m)) := decimalBlock m 1 ∪ decimalBlock m 3

section Graph
variable {m : ℕ}

private theorem digit_bound {c i : ℕ} (hc : c ≤ 3) (hi : i < m) :
    2 * (c * 10 ^ i) < 10 ^ m := by
  have h : (10 : ℕ) ^ (i + 1) ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hi
  rw [pow_succ] at h
  have : 0 < (10 : ℕ) ^ i := by positivity
  nlinarith [Nat.mul_le_mul_right (10 ^ i) hc]

private theorem digit_val {c i : ℕ} (hc : c ≤ 3) (hi : i < m) :
    (↑(c * 10 ^ i : ℕ) : ZMod (10 ^ m)).val = c * 10 ^ i :=
  ZMod.val_natCast_of_lt (by have := digit_bound hc hi; omega)

private theorem decimal_inj (m c : ℕ) (hp : 0 < c) (hc : c ≤ 3) :
    Set.InjOn (fun i : ℕ => ((c * 10 ^ i : ℕ) : ZMod (10 ^ m))) (Finset.range m) := by
  intro i hi j hj h
  have he := congrArg ZMod.val h
  dsimp only at he
  rw [digit_val hc (Finset.mem_range.mp hi), digit_val hc (Finset.mem_range.mp hj)] at he
  exact (pow_right_strictMono₀ (by decide : 1 < (10 : ℕ))).injective
    (Nat.eq_of_mul_eq_mul_left hp he)

private theorem blocks_disjoint (m : ℕ) :
    Disjoint (decimalBlock m 1) (decimalBlock m 3) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hb
  have h := congrArg ZMod.val he
  rw [digit_val (by decide : 3 ≤ 3) (Finset.mem_range.mp hj),
    digit_val (by decide : 1 ≤ 3) (Finset.mem_range.mp hi)] at h
  rcases lt_or_ge j i with hji | hji
  · have := digit_bound (by decide : 3 ≤ 3) hji
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hji
    have : 0 < (10 : ℕ) ^ i := by positivity
    omega

private theorem decimal_val {a : ZMod (10 ^ m)} (ha : a ∈ decimal m) :
    a ≠ 0 ∧ 2 * a.val < 10 ^ m := by
  have aux (c : ℕ) (hp : 0 < c) (hc : c ≤ 3) (h : a ∈ decimalBlock m c) :
      a ≠ 0 ∧ 2 * a.val < 10 ^ m := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rw [Ne, ← ZMod.val_eq_zero, digit_val hc (Finset.mem_range.mp hi)]
    exact ⟨by positivity, digit_bound hc (Finset.mem_range.mp hi)⟩
  exact (Finset.mem_union.mp ha).elim (aux 1 (by decide) (by decide)) (aux 3 (by decide)
    (by decide))

private theorem decimal_disjoint (m : ℕ) :
    Disjoint (decimal m) ((decimal m).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
  have ⟨hne, hlt⟩ := decimal_val hb
  have h := (decimal_val ha).2
  rw [ZMod.neg_val, ite_eq_right hne] at h
  omega

private theorem decimal_jumps (m : ℕ) :
    (circulant (decimal m)).neighborFinset 0 =
      decimal m ∪ (decimal m).image Neg.neg := by
  ext a
  rw [mem_jumps, Finset.mem_union]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inr (Finset.mem_image.mpr ⟨-a, h, neg_neg a⟩)
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨(decimal_val h).1, Or.inr h⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact ⟨neg_ne_zero.mpr (decimal_val hb).1, Or.inl (by rwa [neg_neg])⟩


theorem decimal_degree (m : ℕ) (u : ZMod (10 ^ m)) :
    (circulant (decimal m)).degree u = 4 * m := by
  rw [degree_eq_zero_vertex, ← SimpleGraph.card_neighborFinset_eq_degree, decimal_jumps,
    Finset.card_union_of_disjoint (decimal_disjoint m),
    Finset.card_image_of_injective _ neg_injective, decimal,
    Finset.card_union_of_disjoint (blocks_disjoint m)]
  have h (c : ℕ) (hp : 0 < c) (hc : c ≤ 3) : (decimalBlock m c).card = m := by
    rw [decimalBlock, Finset.card_image_of_injOn (decimal_inj m c hp hc), Finset.card_range]
  rw [h 1 (by decide) (by decide), h 3 (by decide) (by decide)]
  omega

theorem decimal_connected (hm : 1 ≤ m) : (circulant (decimal m)).Connected := by
  have hn : 1 < (10 : ℕ) ^ m := one_lt_pow₀ (by decide) (by omega)
  let : Fact (1 < (10 : ℕ) ^ m) := ⟨hn⟩
  let : NeZero (1 : ZMod (10 ^ m)) := ⟨one_ne_zero⟩
  apply connected_of_one
  apply Finset.mem_union.mpr
  exact Or.inl (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp⟩)

private theorem decimal_sum (f : ZMod (10 ^ m) → ℝ) (hf : ∀ a, f (-a) = f a) :
    (∑ a ∈ (circulant (decimal m)).neighborFinset 0, f a) =
    2 * ∑ i ∈ Finset.range m, (f (↑(10 ^ i : ℕ)) + f (3 * ↑(10 ^ i : ℕ))) := by
  rw [decimal_jumps, Finset.sum_union (decimal_disjoint m),
    Finset.sum_image neg_injective.injOn]
  simp only [hf, ← two_mul]
  rw [decimal, Finset.sum_union (blocks_disjoint m), decimalBlock, decimalBlock,
    Finset.sum_image (decimal_inj m 1 (by decide) (by decide)),
    Finset.sum_image (decimal_inj m 3 (by decide) (by decide)), Finset.sum_add_distrib]
  simp

end Graph

private theorem leading_decimal {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 5)
    (x : ℝ) (hx : x = Real.pi * t / 5) :
    Real.cos x * (1 - Real.cos x) + Real.cos (3 * x) * (1 - Real.cos (3 * x)) <
      -(t : ℝ) ^ 2 / 45 := by
  have ha := Real.cos_pi_div_five
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hb : Real.cos (2 * (Real.pi / 5)) = (Real.sqrt 5 - 1) / 4 := by
    rw [Real.cos_two_mul, ha]
    nlinarith
  have h3 : Real.cos (3 * (Real.pi / 5)) = -((Real.sqrt 5 - 1) / 4) := by
    rw [show 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) by ring, Real.cos_pi_sub, hb]
  have h4 : Real.cos (4 * (Real.pi / 5)) = -((1 + Real.sqrt 5) / 4) := by
    rw [show 4 * (Real.pi / 5) = Real.pi - (Real.pi / 5) by ring, Real.cos_pi_sub, ha]
  interval_cases t <;> norm_num at hx ⊢
  · rw [show x = Real.pi / 5 by linarith, ha, h3]
    nlinarith only [hs]
  · rw [show 3 * x = Real.pi / 5 + Real.pi by linarith, Real.cos_add_pi, ha,
      show x = 2 * (Real.pi / 5) by linarith, hb]
    nlinarith only [hs]
  · rw [show 3 * x = 2 * Real.pi - Real.pi / 5 by linarith, Real.cos_two_pi_sub, ha,
      show x = 3 * (Real.pi / 5) by linarith, h3]
    nlinarith only [hs]
  · rw [show 3 * x = 2 * (Real.pi / 5) + 2 * Real.pi by linarith, Real.cos_add_two_pi, hb,
      show x = 4 * (Real.pi / 5) by linarith, h4]
    nlinarith only [hs]
  · rw [show 3 * x = Real.pi + 2 * Real.pi by linarith, Real.cos_add_two_pi,
      show x = Real.pi by linarith, Real.cos_pi]
    norm_num

private theorem gap_decimal (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  nlinarith [Real.sin_sq_add_cos_sq (x / 2), Real.sin_sq_le_sq (x := x / 2)]

private theorem decimal_estimate {m ℓ t : ℕ} (hl : ℓ < m) (f x : ℕ → ℝ)
    (hx : x ℓ = Real.pi * t / 5)
    (hinc : ∀ i, x (i + 1) = 10 * x i)
    (hsmall : ∀ i < ℓ, f i ≤ 5 * (x i) ^ 2)
    (hneg : f ℓ < -(t : ℝ) ^ 2 / 45) (hz : ∀ i, ℓ < i → f i = 0) :
    (∑ i ∈ Finset.range m, f i) < 0 := by
  have hfirst : 99 * (∑ i ∈ Finset.range ℓ, f i) ≤ 5 * (x ℓ) ^ 2 - 5 * (x 0) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => 5 * (x i) ^ 2)]
    apply Finset.sum_le_sum
    intro i hi
    rw [hinc]
    linarith only [hsmall i (Finset.mem_range.mp hi)]
  have he : (∑ i ∈ Finset.range (ℓ + 1), f i) = ∑ i ∈ Finset.range m, f i := by
    apply Finset.sum_subset (Finset.range_mono hl)
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact hz i (by omega)
  rw [← he, Finset.sum_range_succ]
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  rw [hx] at hfirst
  nlinarith only [hfirst, hneg, sq_nonneg (x 0), sq_nonneg (t : ℝ),
    mul_le_mul_of_nonneg_right hpi (sq_nonneg (t : ℝ))]

section Scale

variable {m : ℕ}

private theorem first_zero_decimal {p : ZMod (10 ^ m)} (hp : p ≠ 0) :
    ∃ ℓ : ℕ, ℓ < m ∧ p * (↑(10 ^ ℓ : ℕ)) ≠ 0 ∧ p * (↑(10 ^ (ℓ + 1) : ℕ)) = 0 := by
  have h : ∃ i : ℕ, p * (↑(10 ^ i : ℕ)) = 0 := ⟨m, by simp⟩
  have hmin := Nat.find_spec h
  have hle : Nat.find h ≤ m := Nat.find_min' h (by simp)
  cases he : Nat.find h with
  | zero =>
    rw [he] at hmin
    simp [hp] at hmin
  | succ ℓ =>
    rw [he] at hmin hle
    exact ⟨ℓ, hle, Nat.find_min h (by omega), hmin⟩


private theorem pick_digit {z : ZMod (10 ^ m)} {r : ℕ} (hr : r + 1 = m)
    (hne : z ≠ 0) (hz : z * 10 = 0) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 5 ∧
      (z = ↑(t * 10 ^ r : ℕ) ∨ z = -↑(t * 10 ^ r : ℕ)) := by
  have hd : (10 : ℕ) ^ m ∣ z.val * 10 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [hz]
  have hpow : (10 : ℕ) ^ m = 10 ^ r * 10 := by rw [← hr, pow_succ]
  have hd₀ : 10 ^ r * 10 ∣ z.val * 10 := dvd_trans (dvd_of_eq hpow.symm) hd
  have hd' := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < (10 : ℕ)) hd₀
  obtain ⟨u, hu⟩ := hd'
  have hu' : z.val = u * 10 ^ r := hu.trans (Nat.mul_comm _ _)
  have hlt : u < 10 := by
    have hv := z.val_lt
    rw [hu', hpow, Nat.mul_comm (10 ^ r) 10] at hv
    exact lt_of_mul_lt_mul_right hv (Nat.zero_le _)
  have he : z = ↑(u * 10 ^ r : ℕ) := by rw [← hu', ZMod.natCast_zmod_val]
  have hu0 : u ≠ 0 := by intro h; simp [h] at he; contradiction
  by_cases h : u ≤ 5
  · exact ⟨u, by omega, h, Or.inl he⟩
  · refine ⟨10 - u, by omega, by omega, Or.inr ?_⟩
    rw [eq_neg_iff_add_eq_zero, he, ← Nat.cast_add, ← add_mul,
      Nat.add_sub_of_le hlt.le, mul_comm, ← hpow, ZMod.natCast_self]

private theorem decimal_angle {d ℓ t i : ℕ} (hd : d + ℓ + 1 = m) (ht : t ≤ 5) (hi : i ≤ ℓ) :
    twist (↑(t * 10 ^ d : ℕ) : ZMod (10 ^ m)) (↑(10 ^ i : ℕ)) =
      Real.pi * t / 5 * (10 : ℝ) ^ i / (10 : ℝ) ^ ℓ := by
  have hb : t * (10 : ℕ) ^ (d + i) < 10 ^ m := by
    calc
      _ < 10 * (10 : ℕ) ^ (d + i) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = (10 : ℕ) ^ (d + i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold twist angle
  rw [← Nat.cast_mul, mul_assoc t, ← pow_add, ZMod.val_natCast_of_lt hb]
  push_cast
  have hh : (10 : ℝ) ^ m = 10 ^ d * 10 ^ ℓ * 10 := by rw [← hd, pow_succ, pow_add]
  rw [hh, pow_add]
  field_simp
  ring

end Scale

section Angles

variable {n : ℕ} [NeZero n]

private theorem triple_cos_decimal (p a : ZMod n) :
    Real.cos (twist p (a + a + a)) =
      4 * Real.cos (twist p a) ^ 3 - 3 * Real.cos (twist p a) := by
  have hs : Real.sin (twist p (-a)) = -Real.sin (twist p a) := by
    simpa [twist, angle] using (sin_diff p 0 a).symm
  rw [← sub_neg_eq_add (a + a), ← cos_diff, Real.cos_sub, cos_neg_jump, hs,
    ← sub_neg_eq_add a a, ← cos_diff, ← sin_diff, Real.cos_sub, Real.sin_sub,
    cos_neg_jump, hs]
  linear_combination - 3 * Real.cos (twist p a) * Real.sin_sq_add_cos_sq (twist p a)

private theorem cos_triple_decimal (p a : ZMod n) :
    Real.cos (twist p (3 * a)) = Real.cos (3 * twist p a) := by
  rw [show 3 * a = a + a + a by ring, triple_cos_decimal, Real.cos_three_mul]

private theorem cos_congr_decimal {p k a : ZMod n}
    (h : p * a = k * a ∨ p * a = -(k * a)) :
    Real.cos (twist p a) = Real.cos (twist k a) := by
  rcases h with h | h
  · rw [twist, twist, h]
  · rw [← cos_neg_jump k, twist, twist, h, mul_neg]

end Angles

section Results

variable {m : ℕ}

/-- Every nontrivial twist has a negative mode on the decimal family. -/
theorem decimal_mode_negative {p : ZMod (10 ^ m)} (hp : p ≠ 0) :
    ∃ k : ZMod (10 ^ m), k ≠ 0 ∧ modeSum (decimal m) p k < 0 := by
  obtain ⟨ℓ, hl, hp₁, hp₂⟩ := first_zero_decimal hp
  let d := m - (ℓ + 1)
  have hd : d + ℓ + 1 = m := by unfold d; omega
  have hp₃ : p * ↑(10 ^ ℓ : ℕ) * 10 = 0 := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc] at hp₂
    exact hp₂
  obtain ⟨t, ht, ht', he⟩ := pick_digit hd hp₁ hp₃
  let k := ((↑(t * 10 ^ d : ℕ)) : ZMod (10 ^ m))
  let a (i : ℕ) := ((↑(10 ^ i : ℕ)) : ZMod (10 ^ m))
  have hprod (i : ℕ) : k * a i = ↑(t * 10 ^ (d + i) : ℕ) := by
    unfold k a
    rw [← Nat.cast_mul, mul_assoc, ← pow_add]
  rw [← hprod] at he
  change p * a ℓ = k * a ℓ ∨ p * a ℓ = -(k * a ℓ) at he
  have hk : k ≠ 0 := by
    intro e
    apply hp₁
    simpa [e, a] using he
  refine ⟨k, hk, ?_⟩
  let w (b : ZMod (10 ^ m)) := Real.cos (twist p b) * (1 - Real.cos (twist k b))
  let f (i : ℕ) := w (a i) + w (3 * a i)
  let x (i : ℕ) := Real.pi * t / 5 * (10 : ℝ) ^ i / (10 : ℝ) ^ ℓ
  have hx : x ℓ = Real.pi * t / 5 := by unfold x; field_simp
  have hxk (i : ℕ) (hi : i ≤ ℓ) : twist k (a i) = x i := decimal_angle hd ht' hi
  have hw (b : ZMod (10 ^ m)) : w (-b) = w b := by simp [w, cos_neg_jump]
  change (∑ b ∈ (circulant (decimal m)).neighborFinset 0, w b) < 0
  rw [decimal_sum w hw]
  apply mul_neg_of_pos_of_neg (by norm_num)
  apply decimal_estimate hl f x hx
  · intro i
    unfold x
    rw [pow_succ]
    ring
  · intro i hi
    have hbound (b : ZMod (10 ^ m)) :
        w b ≤ 1 - Real.cos (twist k b) :=
      mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _)) (Real.cos_le_one _)
    unfold f
    apply le_trans (add_le_add (hbound _) (hbound _))
    rw [cos_triple_decimal, hxk i hi.le]
    linarith only [gap_decimal (x i), gap_decimal (3 * x i)]
  · have he' : p * (3 * a ℓ) = k * (3 * a ℓ) ∨ p * (3 * a ℓ) = -(k * (3 * a ℓ)) := by
      rw [mul_left_comm p, mul_left_comm k]
      rcases he with h | h
      · exact Or.inl (congrArg (fun z => 3 * z) h)
      · exact Or.inr (by rw [h, mul_neg])
    unfold f w
    rw [cos_congr_decimal he, cos_congr_decimal he', cos_triple_decimal, hxk ℓ le_rfl]
    exact leading_decimal ht ht' _ hx
  · intro i hi
    have hz : k * a i = 0 := by
      rw [hprod, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have hz' : k * (3 * a i) = 0 := by rw [mul_left_comm, hz, mul_zero]
    unfold f w twist
    rw [hz, hz']
    simp [angle]

theorem decimal_negative_direction {p : ZMod (10 ^ m)} (hp : p ≠ 0) :
    ∃ x : ZMod (10 ^ m) → ℝ, x ≠ 0 ∧ ∑ u, x u = 0 ∧
      form (circulant (decimal m)) (twist p) x < 0 := by
  obtain ⟨k, _, hk⟩ := decimal_mode_negative hp
  exact negative_direction_of_mode hk

theorem decimal_unstable {p : ZMod (10 ^ m)} (hp : p ≠ 0) :
    ¬ Stable (decimal m) p := by
  obtain ⟨x, hx, hsum, hneg⟩ := decimal_negative_direction hp
  exact fun hs => (not_lt_of_ge hneg.le) (hs x hx hsum)

theorem decimal_family (hm : 1 ≤ m) :
    (circulant (decimal m)).Connected ∧
    (∀ u, (circulant (decimal m)).degree u = 4 * m) ∧
    ∀ p : ZMod (10 ^ m), p ≠ 0 → ¬ Stable (decimal m) p :=
  ⟨decimal_connected hm, decimal_degree m, fun _ hp => decimal_unstable hp⟩

theorem decimal_min_bounds (hm : 1 ≤ m) :
    ⌈Real.logb 2 (Nat.cast ((10 : ℕ) ^ m) : ℝ)⌉₊ ≤ minNoStableDegree (10 ^ m) ∧
    minNoStableDegree (10 ^ m) ≤ 4 * m := by
  have h : 4 * m ∈ noStableDegrees (10 ^ m) :=
    ⟨decimal m, decimal_connected hm, decimal_degree m 0, fun _ hp => decimal_unstable hp⟩
  exact ⟨lower_minNoStableDegree ⟨_, h⟩, Nat.sInf_le h⟩

/-- The bound on the decimal subsequence has a coefficient strictly below 2. -/
theorem decimal_ratio (hm : 1 ≤ m) :
    (minNoStableDegree (10 ^ m) : ℝ) / Real.logb 2 (Nat.cast ((10 : ℕ) ^ m) : ℝ)
      ≤ 4 / Real.logb 2 10 ∧ 4 / Real.logb 2 10 < 2 := by
  have hlog : 2 < Real.logb 2 10 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 10)]
    norm_num [show (2 : ℝ) = Nat.cast 2 by norm_num, Real.rpow_natCast]
  have hpos : 0 < Real.logb 2 10 := by linarith only [hlog]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  constructor
  · rw [div_le_div_iff₀ (mul_pos hm' hpos) hpos, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hpos.le
    exact_mod_cast (decimal_min_bounds hm).2
  · rw [div_lt_iff₀ hpos]
    linarith only [hlog]

end Results

/-- The decimal subsequence controls the lower limit, without an assertion
about the upper limit. -/
theorem liminf_degreeLogRatio_decimal :
    Filter.liminf degreeLogRatio Filter.atTop ≤ 4 / Real.logb 2 10 ∧
    4 / Real.logb 2 10 < 2 / Real.logb 2 3 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h₃ : 0 < Real.logb 2 3 := Real.logb_pos hb (by norm_num)
  have h₁₀ : 0 < Real.logb 2 10 := Real.logb_pos hb (by norm_num)
  have hlog : Real.logb 2 ((3 : ℝ) ^ 2) < Real.logb 2 10 :=
    Real.logb_lt_logb hb (by norm_num) (by norm_num)
  rw [Real.logb_pow, Nat.cast_ofNat] at hlog
  refine ⟨?_, (div_lt_div_iff₀ h₁₀ h₃).mpr (by linarith only [hlog])⟩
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
    have hpow : N ≤ (10 : ℕ) ^ (N + 1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_self (by decide : 1 < (10 : ℕ))).le
    have h := hN _ hpow
    rw [degreeLogRatio, dite_eq_right (pow_ne_zero _ (by decide : (10 : ℕ) ≠ 0))] at h
    exact h.trans (decimal_ratio (m := N + 1) (by omega)).1

end Twist
