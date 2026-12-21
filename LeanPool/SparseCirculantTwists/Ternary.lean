/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Dyadic

/-!
# Ternary circulants without stable nontrivial twists

The signed jumps ±3 ^ i are all distinct. Given a twist p, the first vanishing
multiple p 3 ^ (ℓ + 1) selects a mode k = 3 ^ (m - 1 - ℓ). Beyond ℓ the test mode
is constant on the jump, at ℓ it contributes − 3 / 4 per orientation, and
below ℓ a triple - angle inequality controls all contributions together.
-/

@[expose] public section

noncomputable section
namespace Twist

/-- The powers of three below `3 ^ m`, interpreted as cyclic jump residues. -/
def ternary (m : ℕ) : Finset (ZMod (3 ^ m)) :=
  (Finset.range m).image fun i => ((3 ^ i : ℕ) : ZMod (3 ^ m))

section Graph

variable {m : ℕ}

private theorem ternary_inj (m : ℕ) :
    Set.InjOn (fun i : ℕ => ((3 ^ i : ℕ) : ZMod (3 ^ m))) (Finset.range m) := by
  intro i hi j hj h
  have hlt (k : ℕ) (hk : k ∈ Finset.range m) : 3 ^ k < (3 : ℕ) ^ m :=
    Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hk)
  have he := congrArg ZMod.val h
  change ((↑(3 ^ i : ℕ) : ZMod (3 ^ m))).val = (↑(3 ^ j : ℕ) : ZMod (3 ^ m)).val at he
  rw [ZMod.val_natCast_of_lt (hlt i hi), ZMod.val_natCast_of_lt (hlt j hj)] at he
  exact (pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective he

private theorem ternary_val {a : ZMod (3 ^ m)} (ha : a ∈ ternary m) :
    a ≠ 0 ∧ 2 * a.val < 3 ^ m := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have h := Finset.mem_range.mp hi
  have hp : (3 : ℕ) ^ i < 3 ^ m := Nat.pow_lt_pow_right (by decide) h
  have hb : (3 : ℕ) ^ (i + 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) h
  rw [pow_succ] at hb
  rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hp]
  have : 0 < (3 : ℕ) ^ i := by positivity
  omega

private theorem ternary_disjoint (m : ℕ) :
    Disjoint (ternary m) ((ternary m).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
  have ⟨hne, hlt⟩ := ternary_val hb
  have h := (ternary_val ha).2
  rw [ZMod.neg_val, ite_eq_right hne] at h
  omega

private theorem ternary_jumps (m : ℕ) :
    (circulant (ternary m)).neighborFinset 0 =
      ternary m ∪ (ternary m).image Neg.neg := by
  ext a
  rw [mem_jumps, Finset.mem_union]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inr (Finset.mem_image.mpr ⟨-a, h, neg_neg a⟩)
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨(ternary_val h).1, Or.inr h⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact ⟨neg_ne_zero.mpr (ternary_val hb).1, Or.inl (by rwa [neg_neg])⟩

theorem ternary_degree (m : ℕ) (u : ZMod (3 ^ m)) :
    (circulant (ternary m)).degree u = 2 * m := by
  rw [degree_eq_zero_vertex, ← SimpleGraph.card_neighborFinset_eq_degree, ternary_jumps,
    Finset.card_union_of_disjoint (ternary_disjoint m),
    Finset.card_image_of_injective _ neg_injective, ternary,
    Finset.card_image_of_injOn (ternary_inj m), Finset.card_range, two_mul]

theorem ternary_connected (hm : 1 ≤ m) : (circulant (ternary m)).Connected := by
  have hn : 1 < (3 : ℕ) ^ m := one_lt_pow₀ (by decide) (by omega)
  let : Fact (1 < (3 : ℕ) ^ m) := ⟨hn⟩
  let : NeZero (1 : ZMod (3 ^ m)) := ⟨one_ne_zero⟩
  apply connected_of_one
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp⟩

private theorem ternary_sum (p k : ZMod (3 ^ m)) :
    modeSum (ternary m) p k =
    2 * ∑ i ∈ Finset.range m, Real.cos (twist p (↑(3 ^ i : ℕ))) *
      (1 - Real.cos (twist k (↑(3 ^ i : ℕ)))) := by
  unfold modeSum
  rw [ternary_jumps, Finset.sum_union (ternary_disjoint m),
    Finset.sum_image neg_injective.injOn]
  simp only [cos_neg_jump, ternary, Finset.sum_image (ternary_inj m), two_mul]

end Graph

section Angles

variable {n : ℕ} [NeZero n]

private theorem triple_cos (p a : ZMod n) :
    Real.cos (twist p (a + a + a)) =
      4 * Real.cos (twist p a) ^ 3 - 3 * Real.cos (twist p a) := by
  have hs : Real.sin (twist p (-a)) = -Real.sin (twist p a) := by
    simpa [twist, angle] using (sin_diff p 0 a).symm
  rw [← sub_neg_eq_add (a + a), ← cos_diff, Real.cos_sub, cos_neg_jump, hs,
    ← sub_neg_eq_add a a, ← cos_diff, ← sin_diff, Real.cos_sub, Real.sin_sub,
    cos_neg_jump, hs]
  linear_combination - 3 * Real.cos (twist p a) * Real.sin_sq_add_cos_sq (twist p a)

private theorem order_three_cos (p a : ZMod n) (h : p * a ≠ 0)
    (hz : p * (a + a + a) = 0) : Real.cos (twist p a) = -(1 / 2) := by
  have hlt : Real.cos (twist p a) < 1 := by
    obtain ⟨h₁, h₂, _⟩ := nonzero_twist h
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (x := twist (p * a) 1 / 2) (by linarith) (by linarith)
    have hd := Real.cos_two_mul (twist (p * a) 1 / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hd
    rw [show twist p a = twist (p * a) 1 by simp [twist]]
    nlinarith [Real.sin_sq_add_cos_sq (twist (p * a) 1 / 2)]
  have hc := triple_cos p a
  have hz' : Real.cos (twist p (a + a + a)) = 1 := by simp [twist, hz, angle]
  rw [hz'] at hc
  have hf : (1 - Real.cos (twist p a)) * (1 + 2 * Real.cos (twist p a)) ^ 2 = 0 := by
    linear_combination hc
  have he := (mul_eq_zero.mp hf).resolve_left (sub_pos.mpr hlt).ne'
  nlinarith

end Angles

section Scale

variable {m : ℕ}

private theorem first_zero {p : ZMod (3 ^ m)} (hp : p ≠ 0) :
    ∃ ℓ : ℕ, ℓ < m ∧ p * (↑(3 ^ ℓ : ℕ)) ≠ 0 ∧ p * (↑(3 ^ (ℓ + 1) : ℕ)) = 0 := by
  have h : ∃ i : ℕ, p * (↑(3 ^ i : ℕ)) = 0 := ⟨m, by simp⟩
  have hmin := Nat.find_spec h
  have hle : Nat.find h ≤ m := Nat.find_min' h (by simp)
  cases he : Nat.find h with
  | zero =>
    rw [he] at hmin
    simp [hp] at hmin
  | succ ℓ =>
    rw [he] at hmin hle
    exact ⟨ℓ, hle, Nat.find_min h (by omega), hmin⟩

private theorem scale_prod (d i : ℕ) :
    ((↑(3 ^ d : ℕ)) : ZMod (3 ^ m)) * (↑(3 ^ i : ℕ)) =
      ↑(3 ^ (d + i) : ℕ) := by rw [pow_add, Nat.cast_mul]

private theorem scale_zero {d i : ℕ} (hi : m ≤ d + i) :
    ((↑(3 ^ d : ℕ)) : ZMod (3 ^ m)) * (↑(3 ^ i : ℕ)) = 0 := by
  rw [scale_prod]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
  rw [hj, pow_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem small_cos {d i : ℕ} (hi : d + i + 2 ≤ m) :
    1 / 2 ≤ Real.cos (twist (↑(3 ^ d : ℕ) : ZMod (3 ^ m)) (↑(3 ^ i : ℕ))) := by
  have hlt : (3 : ℕ) ^ (d + i) < 3 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn : (0 : ℝ) < ↑((3 : ℕ) ^ m) := by positivity
  have h₉ : 9 * (3 : ℕ) ^ (d + i) ≤ 3 ^ m := by
    rw [mul_comm, show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hi
  have h₉' : 9 * (↑((3 : ℕ) ^ (d + i)) : ℝ) ≤ ↑((3 : ℕ) ^ m) := by exact_mod_cast h₉
  unfold twist angle
  rw [scale_prod, ZMod.val_natCast_of_lt hlt, ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rw [div_le_iff₀ hn]
  nlinarith only [mul_le_mul_of_nonneg_left h₉' Real.pi_pos.le,
    show (0 : ℝ) ≤ Real.pi * ↑((3 : ℕ) ^ (d + i)) by positivity]

end Scale

section Tail

private theorem triple_jump {m : ℕ} (p : ZMod (3 ^ m)) (i : ℕ) :
    Real.cos (twist p (↑(3 ^ (i + 1) : ℕ))) =
      4 * Real.cos (twist p (↑(3 ^ i : ℕ))) ^ 3 -
      3 * Real.cos (twist p (↑(3 ^ i : ℕ))) := by
  rw [show (3 : ℕ) ^ (i + 1) = 3 ^ i + 3 ^ i + 3 ^ i by rw [pow_succ]; omega,
    Nat.cast_add, Nat.cast_add, triple_cos]

private theorem triple_gap {m : ℕ} (k : ZMod (3 ^ m)) (i : ℕ)
    (hc : 1 / 2 ≤ Real.cos (twist k (↑(3 ^ i : ℕ)))) :
    4 * (1 - Real.cos (twist k (↑(3 ^ i : ℕ)))) ≤
      1 - Real.cos (twist k (↑(3 ^ (i + 1) : ℕ))) := by
  let c := Real.cos (twist k (↑(3 ^ i : ℕ)))
  have h : 4 ≤ (1 + 2 * c) ^ 2 := by
    change 1 / 2 ≤ c at hc
    nlinarith
  have hpos : 0 ≤ 1 - c := sub_nonneg.mpr (Real.cos_le_one _)
  have he := mul_le_mul_of_nonneg_left h hpos
  rw [triple_jump]
  change 4 * (1 - c) ≤ 1 - (4 * c ^ 3 - 3 * c)
  linear_combination he

private theorem sum_negative {m ℓ : ℕ} (hl : ℓ < m)
    (c b : ℕ → ℝ) (hn : ∀ i, 0 ≤ b i) (hc : ∀ i, c i ≤ 1)
    (hinc : ∀ i < ℓ, 4 * b i ≤ b (i + 1))
    (hterm : c ℓ = -(1 / 2)) (hgap : b ℓ = 3 / 2)
    (htail : ∀ i, ℓ < i → b i = 0) :
    (∑ i ∈ Finset.range m, c i * b i) < 0 := by
  have hfirst : 3 * (∑ i ∈ Finset.range ℓ, c i * b i) ≤ b ℓ - b 0 := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub]
    apply Finset.sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_right (hc i) (hn i), hinc i (Finset.mem_range.mp hi)]
  have he : (∑ i ∈ Finset.range (ℓ + 1), c i * b i) = ∑ i ∈ Finset.range m, c i * b i := by
    apply Finset.sum_subset (Finset.range_mono hl)
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [htail i (by omega), mul_zero]
  rw [← he, Finset.sum_range_succ, hterm, hgap]
  linarith only [hfirst, hgap, hn 0]

end Tail

section Results

variable {m : ℕ}

/-- For each p ≠ 0 the frequency k = 3^(m-ℓ-1) produces a negative mode. -/
theorem ternary_mode_negative {p : ZMod (3 ^ m)} (hp : p ≠ 0) :
    ∃ k : ZMod (3 ^ m), k ≠ 0 ∧ modeSum (ternary m) p k < 0 := by
  obtain ⟨ℓ, hl, hp₁, hp₂⟩ := first_zero hp
  let d := m - (ℓ + 1)
  let k := ((↑(3 ^ d : ℕ)) : ZMod (3 ^ m))
  have hd : d + ℓ + 1 = m := by unfold d; omega
  have hkn : k * (↑(3 ^ ℓ : ℕ)) ≠ 0 := by
    unfold k
    rw [scale_prod, Ne, ← ZMod.val_eq_zero,
      ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ))
        (show d + ℓ < m by omega))]
    positivity
  have hcos (q : ZMod (3 ^ m)) (hne : q * (↑(3 ^ ℓ : ℕ)) ≠ 0)
      (hz : q * (↑(3 ^ (ℓ + 1) : ℕ)) = 0) :
      Real.cos (twist q (↑(3 ^ ℓ : ℕ))) = -(1 / 2) := by
    apply order_three_cos q _ hne
    rw [show (3 : ℕ) ^ (ℓ + 1) = 3 ^ ℓ + 3 ^ ℓ + 3 ^ ℓ by rw [pow_succ]; omega,
      Nat.cast_add, Nat.cast_add] at hz
    exact hz
  refine ⟨k, fun e => hkn (by rw [e, zero_mul]), ?_⟩
  rw [ternary_sum]
  apply mul_neg_of_pos_of_neg (by norm_num)
  apply sum_negative hl
    (fun i => Real.cos (twist p (↑(3 ^ i : ℕ))))
    (fun i => 1 - Real.cos (twist k (↑(3 ^ i : ℕ))))
  · exact fun _ => sub_nonneg.mpr (Real.cos_le_one _)
  · exact fun _ => Real.cos_le_one _
  · intro i hi
    exact triple_gap k i (small_cos (d := d) (by omega))
  · exact hcos p hp₁ hp₂
  · have hz : k * (↑(3 ^ (ℓ + 1) : ℕ)) = 0 := scale_zero (d := d) (by omega)
    rw [hcos k hkn hz]
    norm_num
  · intro i hi
    have hz : k * (↑(3 ^ i : ℕ)) = 0 := scale_zero (d := d) (by omega)
    unfold twist
    rw [hz]
    simp [angle]

theorem ternary_negative_direction {p : ZMod (3 ^ m)} (hp : p ≠ 0) :
    ∃ x : ZMod (3 ^ m) → ℝ, x ≠ 0 ∧ ∑ u, x u = 0 ∧
      form (circulant (ternary m)) (twist p) x < 0 := by
  obtain ⟨k, _, hk⟩ := ternary_mode_negative hp
  exact negative_direction_of_mode hk

theorem ternary_unstable {p : ZMod (3 ^ m)} (hp : p ≠ 0) :
    ¬ Stable (ternary m) p := by
  obtain ⟨x, hx, hsum, hneg⟩ := ternary_negative_direction hp
  exact fun hs => (not_lt_of_ge hneg.le) (hs x hx hsum)

theorem ternary_family (hm : 1 ≤ m) :
    (circulant (ternary m)).Connected ∧
    (∀ u, (circulant (ternary m)).degree u = 2 * m) ∧
    ∀ p : ZMod (3 ^ m), p ≠ 0 → ¬ Stable (ternary m) p :=
  ⟨ternary_connected hm, ternary_degree m, fun _ hp => ternary_unstable hp⟩

theorem ternary_min_bounds (hm : 1 ≤ m) :
    ⌈Real.logb 2 (Nat.cast ((3 : ℕ) ^ m) : ℝ)⌉₊ ≤ minNoStableDegree (3 ^ m) ∧
    minNoStableDegree (3 ^ m) ≤ 2 * m := by
  have h : 2 * m ∈ noStableDegrees (3 ^ m) :=
    ⟨ternary m, ternary_connected hm, ternary_degree m 0, fun _ hp => ternary_unstable hp⟩
  exact ⟨lower_minNoStableDegree ⟨_, h⟩, Nat.sInf_le h⟩

/-- The bound on the ternary subsequence has a coefficient strictly below 2. -/
theorem ternary_ratio (hm : 1 ≤ m) :
    (minNoStableDegree (3 ^ m) : ℝ) / Real.logb 2 (Nat.cast ((3 : ℕ) ^ m) : ℝ)
      ≤ 2 / Real.logb 2 3 ∧ 2 / Real.logb 2 3 < 2 := by
  have hlog : 1 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hpos : 0 < Real.logb 2 3 := by linarith only [hlog]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  constructor
  · rw [div_le_div_iff₀ (mul_pos hm' hpos) hpos, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hpos.le
    exact_mod_cast (ternary_min_bounds hm).2
  · rw [div_lt_iff₀ hpos]
    linarith only [hlog]

end Results

/-- Extend f(n) / log₂(n) by zero at n = 0. Real division gives zero at n = 1. -/
def degreeLogRatio (n : ℕ) : ℝ :=
  if h : n = 0 then 0
  else
    letI : NeZero n := ⟨h⟩
    (minNoStableDegree n : ℝ) / Real.logb 2 (n : ℝ)

/-- The ternary subsequence controls the lower limit, without an assertion
about the upper limit. -/
theorem liminf_degreeLogRatio :
    Filter.liminf degreeLogRatio Filter.atTop ≤ 2 / Real.logb 2 3 ∧
    2 / Real.logb 2 3 < 2 := by
  refine ⟨?_, (ternary_ratio (m := 1) (by decide)).2⟩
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
    have hpow : N ≤ (3 : ℕ) ^ (N + 1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_self (by decide : 1 < (3 : ℕ))).le
    have h := hN _ hpow
    rw [degreeLogRatio, dite_eq_right (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))] at h
    exact h.trans (ternary_ratio (m := N + 1) (by omega)).1

end Twist
