/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LightBounceMassFeedback.Attainment

/-! # Gain regimes: critical, overshoot, unstable,
one-way, and feedback off

Candidate model only. Claims only what Lean proves.
The gain sum `a + b` decides the regime, and every
boundary is exact. Sum one is critical: consensus in
a single step. Sum above one flips the sign of the
disagreement every step. Sum two preserves the
disagreement magnitude exactly while flipping it.
Sum above two grows the disagreement strictly: the
feedback is unstable and the channels drive each
other apart. One gain at zero is one-way coupling:
the silent channel never moves and the other relaxes
to it exactly. Both gains at zero is feedback off:
the pair is frozen and disagreement never resolves.
No added numbers: gains and estimates are declared.
-/

namespace LeanPool.LightBounceMassFeedback

public section

theorem factor_eq_zero_iff {a b : Rat} :
    factor a b = 0 ↔ a + b = 1 := by
  unfold factor
  constructor <;> intro h <;> grind

theorem critical_one_step {a b p q : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (hcrit : a + b = 1) :
    evolve a b p q 1
      = (consensus a b p q, consensus a b p q) := by
  have hab : a + b ≠ 0 := by rw [hcrit]; grind
  have hf : factor a b = 0 :=
    factor_eq_zero_iff.mpr hcrit
  have h1 := evolve_fst_closed (p := p) (q := q) hab 1
  have h2 := evolve_snd_closed (p := p) (q := q) hab 1
  rw [hf] at h1 h2
  simp only [powR, Rat.zero_mul, Rat.mul_zero,
    Rat.add_zero] at h1 h2
  exact Prod.ext h1 (by grind)

theorem overshoot_sign_flip {a b p q : Rat}
    (hover : 1 < a + b) (hpq : p < q) :
    (evolve a b p q 1).2 < (evolve a b p q 1).1 := by
  have hd := evolve_diff a b p q 1
  simp only [powR, Rat.mul_one] at hd
  unfold factor at hd
  have hneg : (1 - a - b) * (p - q) > 0 := by
    have h1 : (0 : Rat) < a + b - 1 := by grind
    have h2 : (0 : Rat) < q - p := by grind
    have h3 := Rat.mul_pos h1 h2
    grind
  grind

theorem no_flip_below_critical {a b p q : Rat}
    (hbelow : a + b < 1) (hpq : p < q) :
    (evolve a b p q 1).1 < (evolve a b p q 1).2 := by
  have hd := evolve_diff a b p q 1
  simp only [powR, Rat.mul_one] at hd
  unfold factor at hd
  have hneg : (1 - a - b) * (p - q) < 0 := by
    have h1 : (0 : Rat) < 1 - a - b := by grind
    have h2 : (0 : Rat) < q - p := by grind
    have h3 := Rat.mul_pos h1 h2
    grind
  grind

theorem boundary_two_preserves {a b p q : Rat}
    (hbound : a + b = 2) (t : Nat) :
    absR ((evolve a b p q t).1
        - (evolve a b p q t).2)
      = absR (p - q) := by
  rw [evolve_diff, absR_mul, absR_powR]
  have hf : factor a b = -1 := by
    unfold factor; grind
  rw [hf]
  have h1 : absR (-1 : Rat) = 1 := by
    rw [absR_of_nonpos (by grind)]; grind
  rw [h1]
  induction t with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; grind

theorem unstable_grows {a b p q : Rat}
    (hunst : 2 < a + b) (hpq : p ≠ q) :
    absR (p - q)
      < absR ((evolve a b p q 1).1
          - (evolve a b p q 1).2) := by
  have hd := evolve_diff a b p q 1
  simp only [powR, Rat.mul_one] at hd
  rw [hd, absR_mul]
  have hf : 1 < absR (factor a b) := by
    unfold factor
    rw [absR_of_nonpos (by grind)]
    grind
  have hpos : 0 < absR (p - q) := by
    have h1 := absR_nonneg (p - q)
    have h2 : absR (p - q) ≠ 0 := by
      intro hc
      rw [absR_eq_zero] at hc
      exact hpq (by grind)
    grind
  have h := (Rat.mul_lt_mul_right hpos).mpr hf
  grind

theorem unstable_variance_grows {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (hunst : 2 < a + b)
    (hpq : p ≠ q) :
    varOf a b (consensus a b p q) p q
      < varOf a b (consensus a b p q)
          (evolve a b p q 1).1 (evolve a b p q 1).2 := by
  have hab : a + b ≠ 0 := by grind
  rw [varOf_evolve hab 1]
  simp only [powR, Rat.mul_one]
  have hvar : 0 < varOf a b (consensus a b p q) p q := by
    have hnn := varOf_nonneg (by grind : (0:Rat) ≤ a)
      (by grind : (0:Rat) ≤ b)
      (c := consensus a b p q) (p := p) (q := q)
    have hne : varOf a b (consensus a b p q) p q
        ≠ 0 := by
      intro hc
      rw [varOf_eq_zero ha hb] at hc
      obtain ⟨h1, h2⟩ := hc
      exact hpq (by grind)
    grind
  have hf : 1 < factor a b * factor a b := by
    unfold factor
    have e : (1 - a - b) * (1 - a - b) - 1
        = (a + b) * (a + b - 2) := by grind
    have hpos : 0 < (a + b) * (a + b - 2) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  have h := (Rat.mul_lt_mul_right hvar).mpr hf
  grind

/-! ## One-way and feedback off -/

theorem evolve_snd_of_a_zero (b p q : Rat) (t : Nat) :
    (evolve 0 b p q t).2 = q := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    unfold stepQ
    rw [ih]; grind

theorem evolve_fst_of_a_zero (b p q : Rat) (t : Nat) :
    (evolve 0 b p q t).1
      = q + powR (1 - b) t * (p - q) := by
  induction t with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    rw [evolve_snd_of_a_zero, ih]
    unfold stepP
    rw [powR_succ]
    grind

theorem evolve_fst_of_b_zero (a p q : Rat) (t : Nat) :
    (evolve a 0 p q t).1 = p := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    unfold stepP
    rw [ih]; grind

theorem evolve_snd_of_b_zero (a p q : Rat) (t : Nat) :
    (evolve a 0 p q t).2
      = p + powR (1 - a) t * (q - p) := by
  induction t with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    rw [evolve_fst_of_b_zero, ih]
    unfold stepQ
    rw [powR_succ]
    grind

private theorem one_way_error_eventually_small {g d : Rat}
    (hg0 : 0 < g) (hg2 : g < 2) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, ∀ t : Nat, n ≤ t → absR (powR (1 - g) t * d) < eps := by
  have hr0 := absR_nonneg (1 - g)
  have hr1 : absR (1 - g) < 1 := by
    by_cases h : 0 ≤ 1 - g
    · rw [absR_of_nonneg h]; grind
    · rw [absR_of_nonpos (by grind)]; grind
  have hd := absR_nonneg d
  have hden : 0 < absR d + 1 := by grind
  obtain ⟨n, hn⟩ := powR_tendsto_zero hr0 hr1 (div_pos_of_pos_of_pos heps hden)
  have hbound : ∀ k : Nat, powR (absR (1 - g)) (n + k) < eps / (absR d + 1) := by
    intro k
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [Nat.add_succ, powR_succ]
      have hle := Rat.mul_le_mul_of_nonneg_right
        (show absR (1 - g) ≤ 1 by grind) (powR_nonneg hr0 (n + k))
      grind
  refine ⟨n, ?_⟩
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [absR_mul, absR_powR]
  have hlt := (Rat.mul_lt_mul_right hden).mpr (hbound k)
  rw [Rat.div_mul_cancel (by grind)] at hlt
  have hle := Rat.mul_le_mul_of_nonneg_left
    (show absR d ≤ absR d + 1 by grind) (powR_nonneg hr0 (n + k))
  grind only

/-- The moving mass estimate converges to the fixed optical estimate for `0 < b < 2`. -/
theorem one_way_mass_converges {b p q : Rat} (hb0 : 0 < b) (hb2 : b < 2) :
    ∀ eps : Rat, 0 < eps → ∃ n : Nat, ∀ t : Nat, n ≤ t →
      absR ((evolve 0 b p q t).1 - q) < eps := by
  intro eps heps
  obtain ⟨n, hn⟩ := one_way_error_eventually_small (d := p - q) hb0 hb2 heps
  refine ⟨n, fun t ht => ?_⟩
  have h : (evolve 0 b p q t).1 - q = powR (1 - b) t * (p - q) := by
    rw [evolve_fst_of_a_zero]
    grind
  rw [h]
  exact hn t ht

/-- The moving optical estimate converges to the fixed mass estimate for `0 < a < 2`. -/
theorem one_way_light_converges {a p q : Rat} (ha0 : 0 < a) (ha2 : a < 2) :
    ∀ eps : Rat, 0 < eps → ∃ n : Nat, ∀ t : Nat, n ≤ t →
      absR ((evolve a 0 p q t).2 - p) < eps := by
  intro eps heps
  obtain ⟨n, hn⟩ := one_way_error_eventually_small (d := q - p) ha0 ha2 heps
  refine ⟨n, fun t ht => ?_⟩
  have h : (evolve a 0 p q t).2 - p = powR (1 - a) t * (q - p) := by
    rw [evolve_snd_of_b_zero]
    grind
  rw [h]
  exact hn t ht

theorem evolve_frozen (p q : Rat) (t : Nat) :
    evolve 0 0 p q t = (p, q) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, ih]
    simp only []
    unfold stepP stepQ
    grind

/-! ## Main: critical and unstable regimes -/

theorem critical_and_unstable_regimes
    {a b p q : Rat} (ha : 0 < a) (hb : 0 < b) :
    (a + b = 1
      → evolve a b p q 1
        = (consensus a b p q, consensus a b p q))
    ∧ (1 < a + b → p < q
        → (evolve a b p q 1).2
          < (evolve a b p q 1).1)
    ∧ (a + b < 1 → p < q
        → (evolve a b p q 1).1
          < (evolve a b p q 1).2)
    ∧ (a + b = 2 → ∀ t : Nat,
        absR ((evolve a b p q t).1
            - (evolve a b p q t).2)
          = absR (p - q))
    ∧ (2 < a + b → p ≠ q
        → absR (p - q)
          < absR ((evolve a b p q 1).1
              - (evolve a b p q 1).2)
          ∧ varOf a b (consensus a b p q) p q
            < varOf a b (consensus a b p q)
                (evolve a b p q 1).1
                (evolve a b p q 1).2) := by
  refine ⟨fun h => critical_one_step ha hb h,
    fun h hpq => overshoot_sign_flip h hpq,
    fun h hpq => no_flip_below_critical h hpq,
    fun h t => boundary_two_preserves h t,
    fun h hpq => ⟨unstable_grows h hpq,
      unstable_variance_grows ha hb h hpq⟩⟩

/-! ## Main: feedback off and one-way coupling -/

theorem feedback_off_and_one_way
    {a b p q : Rat} :
    (∀ t : Nat, (evolve 0 b p q t).2 = q
      ∧ (evolve 0 b p q t).1
        = q + powR (1 - b) t * (p - q))
    ∧ (∀ t : Nat, (evolve a 0 p q t).1 = p
      ∧ (evolve a 0 p q t).2
        = p + powR (1 - a) t * (q - p))
    ∧ (∀ t : Nat, evolve 0 0 p q t = (p, q))
    ∧ (stepP b p q = p ↔ b = 0 ∨ p = q)
    ∧ (stepQ a p q = q ↔ a = 0 ∨ p = q)
    ∧ (0 < b → b < 2 → ∀ eps : Rat, 0 < eps →
        ∃ n : Nat, ∀ t : Nat, n ≤ t → absR ((evolve 0 b p q t).1 - q) < eps)
    ∧ (0 < a → a < 2 → ∀ eps : Rat, 0 < eps →
        ∃ n : Nat, ∀ t : Nat, n ≤ t → absR ((evolve a 0 p q t).2 - p) < eps) := by
  refine ⟨fun t => ⟨evolve_snd_of_a_zero b p q t,
      evolve_fst_of_a_zero b p q t⟩,
    fun t => ⟨evolve_fst_of_b_zero a p q t,
      evolve_snd_of_b_zero a p q t⟩,
    fun t => evolve_frozen p q t,
    stepP_eq_self_iff, stepQ_eq_self_iff, one_way_mass_converges, one_way_light_converges⟩

end

end LeanPool.LightBounceMassFeedback
