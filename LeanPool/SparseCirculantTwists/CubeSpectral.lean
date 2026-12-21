/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Additive

/-! One negative cosine is harmless when the remaining coordinates are separated. -/

@[expose] public section

noncomputable section
namespace Twist.Slice
open Lower Real Finset
variable {n h : ℕ} [NeZero n]

private theorem short_pos {u : ZMod n} (hu : u ≠ 0) (hr : 12 * u.val < n)
    {q : ℕ} (hq : 1 ≤ q) (hq' : q ≤ 3) :
    (q: ZMod n) * u ≠ 0 ∧ rho ((q: ZMod n) * u) ≤ 1 / 4 := by
  have h1 : q * u.val ≤ 3 * u.val := Nat.mul_le_mul_right _ hq'
  have h2 : 0 < q * u.val := Nat.mul_pos hq (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero u).mp hu))
  have he : ((q: ZMod n) * u).val = q * u.val := by
    rw [← ZMod.val_natCast_of_lt (n:=n) (show q * u.val < n by omega)]
    simp
  rw [Ne, ← ZMod.val_eq_zero, rho, he, div_le_div_iff₀ (by exact_mod_cast NeZero.pos n)
    (by norm_num)]
  exact ⟨h2.ne', by exact_mod_cast (show min (q * u.val) (n - q * u.val) * 4 ≤ 1 * n by omega)⟩

private theorem short_mult {u : ZMod n} (hu : u ≠ 0) (hr : rho u < 1 / 12)
    {q : ℕ} (hq : 1 ≤ q) (hq' : q ≤ 3) :
    (q: ZMod n) * u ≠ 0 ∧ rho ((q: ZMod n) * u) ≤ 1 / 4 := by
  have hm : 12 * min u.val (n - u.val) < n := by
    rw [rho, div_lt_div_iff₀ (by exact_mod_cast NeZero.pos n) (by norm_num)] at hr
    exact_mod_cast (show (12 : ℝ) * (min u.val (n - u.val): ℕ) < n by linarith)
  by_cases hv : 12 * u.val < n
  · exact short_pos hu hv hq hq'
  have hh : 12 * (-u).val < n := by rw [ZMod.neg_val, ite_eq_right hu]; omega
  simpa only [mul_neg, neg_ne_zero, rho_neg] using short_pos (neg_ne_zero.mpr hu) hh hq hq'

private theorem quarter_mult (u : ZMod n) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 3 ∧ rho ((q: ZMod n) * u) ≤ 1 / 4 := by
  by_contra! hf
  have H (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 3) :
      n < 4 * ((q * u.val) % n) ∧ 4 * ((q * u.val) % n) < 3 * n := by
    have h := hf q h1 h2
    have he : (q: ZMod n) * u = ↑(q * u.val : ℕ) := by simp
    have hp : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    rw [he, rho, ZMod.val_natCast, div_lt_div_iff₀ (by norm_num) hp] at h
    have h' : 1 * n < min ((q * u.val) % n) (n - (q * u.val) % n) * 4 := by exact_mod_cast h
    omega
  have hu := u.val_lt
  have h1 := H 1 (by decide) (by decide)
  rw [one_mul, Nat.mod_eq_of_lt hu] at h1
  have h2 := H 2 (by decide) (by decide)
  have h3 := H 3 (by decide) (by decide)
  by_cases h : 2 * u.val < n
  · rw [Nat.mod_eq_of_lt h] at h2
    by_cases h' : 3 * u.val < n
    · rw [Nat.mod_eq_of_lt h'] at h3
      omega
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ 3 * u.val), Nat.mod_eq_of_lt (by omega)] at h3
    omega
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ 2 * u.val), Nat.mod_eq_of_lt (by omega)] at h2
  by_cases h' : 3 * u.val - n < n
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ 3 * u.val), Nat.mod_eq_of_lt h'] at h3
    omega
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ 3 * u.val),
    Nat.mod_eq_sub_mod (by omega : n ≤ 3 * u.val - n), Nat.mod_eq_of_lt (by omega)] at h3
  omega

private theorem other_mode {T : Finset (ZMod n)} (hcard : 2 ≤ (reps T).card)
    (hu : ∀ b ∈ reps T, IsUnit b)
    (hsep : ∀ p : ZMod n, p ≠ 0 → ∃ b ∈ reps T, 1 / 4 < rho (p * b))
    (a k : ZMod n) (hk : k ≠ 0) :
    ∃ b ∈ reps T, b ≠ a ∧ 1 / 12 ≤ rho (k * b) := by
  by_contra! hf
  obtain ⟨q, h1, h2, h3⟩ := quarter_mult (k * a)
  have H (b : ZMod n) (hb : b ∈ reps T) (hne : b ≠ a) :
      (q: ZMod n) * k * b ≠ 0 ∧ rho ((q: ZMod n) * k * b) ≤ 1 / 4 := by
    have hk' : k * b ≠ 0 := by
      intro hh
      exact hk ((hu b hb).mul_left_inj.mp (hh.trans (zero_mul b).symm))
    rw [mul_assoc]
    exact short_mult hk' (hf b hb hne) h1 h2
  obtain ⟨b, hb, hne⟩ : ∃ b ∈ reps T, b ≠ a := by
    obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard
    by_cases hua : u = a
    · exact ⟨v, hv, fun hva => huv (hua.trans hva.symm)⟩
    · exact ⟨u, hu, hua⟩
  have hq : (q: ZMod n) * k ≠ 0 := by
    intro he
    exact (H b hb hne).1 (by rw [he, zero_mul])
  obtain ⟨c, hc, hc'⟩ := hsep _ hq
  by_cases he : c = a
  · rw [he, mul_assoc] at hc'
    exact not_le_of_gt hc' h3
  exact not_le_of_gt hc' (H c hc he).2



private theorem distinguished_cos (hn : n + 1 = 4 * h) (hh : 171 ≤ h) :
    -(π / (2 * n)) ≤ cos (angle (h: ZMod n)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : (4 : ℝ) * h = n + 1 := by exact_mod_cast hn.symm
  have ha : angle (h: ZMod n) = π / 2 + π / (2 * n) := by
    rw [angle, ZMod.val_natCast_of_lt (by omega)]
    field_simp
    norm_num
    linarith only [he]
  rw [ha, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub]
  exact neg_le_neg (Real.sin_le (by positivity))

private theorem margin_cos (hn : n + 1 = 4 * h) (hh : 171 ≤ h)
    (y : ZMod n) (hy : min y.val (n - y.val) + 5 ≤ h) :
    17 * (π / (2 * n)) ≤ cos (angle y) := by
  have hn' : (683 : ℝ) ≤ n := by exact_mod_cast (show 683 ≤ n by omega)
  have hp : (0 : ℝ) < n := by linarith
  let D := π / (2 * n)
  have hD : 0 < D := by unfold D; positivity
  have hD' : 19 * D ≤ 1 / 2 := by
    have h' : D ≤ 1 / 38 := by
      unfold D
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.pi_lt_d2]
    linarith
  have hl : 17 * D ≤ sin (19 * D) := by
    have hl := Real.sin_gt_sub_cube (show 0 < 19 * D by positivity)
    have h1 : (19 * D) ^ 2 ≤ (1 / 2: ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hD' _
    linarith only [hl, hD, mul_le_mul_of_nonneg_right h1 hD.le]
  rw [← cos_rho, ← Real.sin_pi_div_two_sub]
  refine hl.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [mul_nonneg pi_pos.le (rho_nn y)]) ?_)
  have hd : (4 : ℝ)*↑(min y.val (n - y.val)) + 19 ≤ n := by
    exact_mod_cast (show 4 * min y.val (n - y.val) + 19 ≤ n by omega)
  unfold rho D
  generalize y.val = m at hd ⊢
  push_cast at hd
  field_simp
  norm_num
  linarith only [hd]

private theorem mode_gain (hn : n + 1 = 4 * h) {k b : ZMod n}
    (hu : 1 / 12 ≤ rho (k * b)) : 1 / 8 ≤ modeWeight k b := by
  have hx : k * b ≠ 0 := by intro e; norm_num [e, rho] at hu
  have ha : -b ≠ b := by
    intro he
    have hy := ZMod.neg_val (k * b)
    rw [ite_eq_right hx, ← mul_neg, he] at hy
    have := (k * b).val_lt
    omega
  rw [modeWeight, ite_eq_right ha, twist, ← cos_rho]
  have hp : π / 6 ≤ 2 * π * rho (k * b) := by nlinarith [pi_pos]
  have hq : 2 * π * rho (k * b) ≤ π := by nlinarith [pi_pos, rho_half (k * b)]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / 6 by positivity) hq hp
  rw [Real.cos_pi_div_six] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- A quarter-separated system with a distinguished boundary coordinate and a
    five - step margin in all of the other coordinates has a stable twist. -/
theorem saturated_stable_of_bounds (hn : n + 1 = 4 * h) (hh : 171 ≤ h)
    {T : Finset (ZMod n)} (hcard : 2 ≤ (reps T).card)
    (hu : ∀ b ∈ reps T, IsUnit b)
    (hsep : ∀ p : ZMod n, p ≠ 0 → ∃ b ∈ reps T, 1 / 4 < rho (p * b))
    {a p : ZMod n} (ha : a ∈ reps T) (hp : p * a = (h: ZMod n))
    (hb : ∀ b ∈ reps T, b ≠ a → min (p * b).val (n - (p * b).val) + 5 ≤ h) : Stable T p := by
  rw [stable_iff_modes]
  intro k hk
  rw [half_mode]
  apply mul_pos (by norm_num)
  let D := π / (2 * n)
  have hnr : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let f (b : ZMod n) := modeWeight k b * cos (angle (p * b))
  have hD : 0 < D := by unfold D; positivity
  have ha' : -2 * D ≤ f a := by
    obtain ⟨h0, h2⟩ := modeWeight_bounds k a
    have hl : -D ≤ cos (angle (p * a)) := by rw [hp]; exact distinguished_cos hn hh
    unfold f
    linarith only [mul_le_mul_of_nonneg_left hl h0, mul_le_mul_of_nonneg_right h2 hD.le]
  have hl (b : ZMod n) (h : b ∈ (reps T).erase a) : 17 * D ≤ cos (angle (p * b)) :=
    margin_cos hn hh _ (hb b (mem_erase.mp h).2 (mem_erase.mp h).1)
  have hnneg (b : ZMod n) (h : b ∈ (reps T).erase a) : 0 ≤ f b :=
    mul_nonneg (modeWeight_bounds k b).1 ((by positivity : 0 ≤ 17 * D).trans (hl b h))
  obtain ⟨b, hb', hne, hd⟩ := other_mode hcard hu hsep a k hk
  have he : b ∈ (reps T).erase a := mem_erase.mpr ⟨hne, hb'⟩
  have hgain : 1 / 8 * (17 * D) ≤ f b :=
    mul_le_mul (mode_gain hn hd) (hl b he) (by positivity) (modeWeight_bounds k b).1
  have hs : 1 / 8 * (17 * D) ≤ ∑ c ∈ (reps T).erase a, f c :=
    hgain.trans (single_le_sum (f := f) hnneg he)
  change 0 < ∑ b ∈ reps T, f b
  rw [← add_sum_erase _ _ ha]
  linarith only [ha', hD, hs]

end Twist.Slice
