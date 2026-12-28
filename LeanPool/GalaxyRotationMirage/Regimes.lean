/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GalaxyRotationMirage.Attainment

/-! # Gain regimes and budget obstruction

Candidate model only. Claims only what Lean proves.
No added numbers: gains and states are declared.

Every gain boundary is exact. Gain sum one flattens
in one step. Above one the gap flips sign each step.
Sum two preserves gap magnitude forever. Above two
the gap grows strictly: unstable sector feedback
cannot hold a flat curve. One gain zero freezes that
shell while the other still evolves; both zero
freezes the pair. A fixed sector budget determines
the flat level uniquely, so budget and level cannot
be chosen independently: that is the budget
obstruction on any flat profile.
-/

namespace LeanPool.GalaxyRotationMirage

public section

theorem powR_gt_one {r : Rat} (hr : 1 < r)
    {n : Nat} (hn : 0 < n) : 1 < powR r n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [powR_succ]
    by_cases hk : k = 0
    · rw [hk]; grind [powR]
    · have hlt := ih (by omega)
      have hpos : (0 : Rat) < powR r k := by grind
      have h := (Rat.mul_lt_mul_right hpos).mpr hr
      grind

theorem gap_sign_flip {p q b1 b2 x y : Rat}
    (hsum : 1 < p + q) (hg : gap b1 b2 x y ≠ 0) :
    gap b1 b2 (stepX p b1 b2 x y)
        (stepY q b1 b2 x y) * gap b1 b2 x y < 0 := by
  rw [gap_step]
  have hf := factor_neg_of_sum_gt_one hsum
  have hsq : 0 < gap b1 b2 x y * gap b1 b2 x y :=
    sq_pos_of_ne hg
  have h := Rat.mul_pos (show (0 : Rat)
    < - factor p q by grind) hsq
  grind

theorem gap_no_flip_of_sum_le_one
    {p q b1 b2 x y : Rat} (hsum : p + q ≤ 1) :
    0 ≤ gap b1 b2 (stepX p b1 b2 x y)
        (stepY q b1 b2 x y) * gap b1 b2 x y := by
  rw [gap_step]
  have hf := factor_nonneg_of_sum_le_one hsum
  have h := Rat.mul_nonneg hf (sq_nonneg (gap b1 b2 x y))
  grind

theorem gap_abs_preserved_sum_two
    {p q b1 b2 x y : Rat} (hsum : p + q = 2) :
    gap b1 b2 (evolve p q b1 b2 x y 1).1
        (evolve p q b1 b2 x y 1).2
      = - gap b1 b2 x y
    ∧ absR (gap b1 b2 (evolve p q b1 b2 x y 1).1
        (evolve p q b1 b2 x y 1).2)
      = absR (gap b1 b2 x y) := by
  rw [gap_evolve, factor_of_sum_two hsum]
  constructor
  · grind [powR]
  · rw [show powR (-1 : Rat) 1 * gap b1 b2 x y
        = - gap b1 b2 x y by grind [powR]]
    exact absR_neg _

theorem gap_abs_grows_sum_gt_two
    {p q b1 b2 x y : Rat}
    (hsum : 2 < p + q) (hg : gap b1 b2 x y ≠ 0) :
    absR (gap b1 b2 x y)
      < absR (gap b1 b2 (evolve p q b1 b2 x y 1).1
          (evolve p q b1 b2 x y 1).2) := by
  rw [absR_gap_evolve p q b1 b2 x y 1]
  have hf : 1 < absR (factor p q) := by
    unfold factor
    rw [absR_of_nonpos (by grind)]
    grind
  have hpos : 0 < absR (gap b1 b2 x y) := by
    have h1 := absR_nonneg (gap b1 b2 x y)
    have h2 : absR (gap b1 b2 x y) ≠ 0 := by
      intro hc; exact hg (absR_eq_zero.mp hc)
    grind
  have h := (Rat.mul_lt_mul_right hpos).mpr hf
  grind [powR]

theorem gap_abs_grows_evolve
    {p q b1 b2 x y : Rat}
    (hsum : 2 < p + q) (hg : gap b1 b2 x y ≠ 0)
    {n : Nat} (hn : 0 < n) :
    absR (gap b1 b2 x y)
      < absR (gap b1 b2 (evolve p q b1 b2 x y n).1
          (evolve p q b1 b2 x y n).2) := by
  rw [absR_gap_evolve p q b1 b2 x y n]
  have hf : 1 < absR (factor p q) := by
    unfold factor
    rw [absR_of_nonpos (by grind)]
    grind
  have hpow := powR_gt_one hf hn
  have hpos : 0 < absR (gap b1 b2 x y) := by
    have h1 := absR_nonneg (gap b1 b2 x y)
    have h2 : absR (gap b1 b2 x y) ≠ 0 := by
      intro hc; exact hg (absR_eq_zero.mp hc)
    grind
  have h := (Rat.mul_lt_mul_right hpos).mpr hpow
  grind

theorem gap_abs_decays_stable
    {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (hstab : p + q < 2)
    (hg : gap b1 b2 x y ≠ 0) :
    absR (gap b1 b2 (evolve p q b1 b2 x y 1).1
        (evolve p q b1 b2 x y 1).2)
      < absR (gap b1 b2 x y) := by
  rw [absR_gap_evolve p q b1 b2 x y 1]
  have hf := factor_abs_lt_one hp hq hstab
  have hpos : 0 < absR (gap b1 b2 x y) := by
    have h1 := absR_nonneg (gap b1 b2 x y)
    have h2 : absR (gap b1 b2 x y) ≠ 0 := by
      intro hc; exact hg (absR_eq_zero.mp hc)
    grind
  have h := (Rat.mul_lt_mul_right hpos).mpr hf
  grind [powR]

theorem flat_level_of_budget {b1 b2 x y V : Rat}
    (hflat : gap b1 b2 x y = 0)
    (hlev : level b1 b2 x y = V) :
    budget x y = 2 * V - b1 - b2 := by
  unfold gap level budget at *
  grind

theorem budget_determines_level
    {b1 b2 x y V W : Rat}
    (hV : budget x y = 2 * V - b1 - b2)
    (hW : budget x y = 2 * W - b1 - b2) :
    V = W := by
  grind

theorem flat_state_of_level_budget
    {b1 b2 x y V : Rat}
    (hflat : gap b1 b2 x y = 0)
    (hlev : level b1 b2 x y = V) :
    x = excessFor V b1 ∧ y = excessFor V b2 := by
  unfold gap level excessFor at *
  constructor <;> grind

theorem one_way_inner_frozen (q b1 b2 x y : Rat)
    (n : Nat) :
    (evolve 0 q b1 b2 x y n).1 = x
    ∧ gap b1 b2 (evolve 0 q b1 b2 x y n).1
        (evolve 0 q b1 b2 x y n).2
      = powR (factor 0 q) n * gap b1 b2 x y :=
  ⟨evolve_fst_of_p_zero q b1 b2 x y n,
    gap_evolve 0 q b1 b2 x y n⟩

theorem one_way_outer_frozen (p b1 b2 x y : Rat)
    (n : Nat) :
    (evolve p 0 b1 b2 x y n).2 = y
    ∧ gap b1 b2 (evolve p 0 b1 b2 x y n).1
        (evolve p 0 b1 b2 x y n).2
      = powR (factor p 0) n * gap b1 b2 x y :=
  ⟨evolve_snd_of_q_zero p b1 b2 x y n,
    gap_evolve p 0 b1 b2 x y n⟩

theorem overshoot_outer_fast {p q b1 b2 x y : Rat}
    (hsum : 1 < p + q) (hg : 0 < gap b1 b2 x y) :
    gap b1 b2 (stepX p b1 b2 x y)
      (stepY q b1 b2 x y) < 0 := by
  rw [gap_step]
  have hf := factor_neg_of_sum_gt_one hsum
  have h := Rat.mul_pos (show (0 : Rat)
    < - factor p q by grind) hg
  grind

theorem budget_change_sign {p q b1 b2 x y : Rat}
    (h : q < p) (hg : 0 < gap b1 b2 x y) :
    budget x y
      < budget (stepX p b1 b2 x y)
          (stepY q b1 b2 x y) := by
  rw [budget_step]
  have := Rat.mul_pos (show (0 : Rat) < p - q
    by grind) hg
  grind

theorem evolve_fst_of_p_eq_zero {p q b1 b2 x y : Rat}
    (h : p = 0) (n : Nat) :
    (evolve p q b1 b2 x y n).1 = x := by
  rw [h]
  exact evolve_fst_of_p_zero q b1 b2 x y n

theorem evolve_snd_of_q_eq_zero {p q b1 b2 x y : Rat}
    (h : q = 0) (n : Nat) :
    (evolve p q b1 b2 x y n).2 = y := by
  rw [h]
  exact evolve_snd_of_q_zero p b1 b2 x y n

theorem evolve_of_gains_eq_zero {p q b1 b2 x y : Rat}
    (h : p = 0 ∧ q = 0) (n : Nat) :
    evolve p q b1 b2 x y n = (x, y) := by
  rw [h.1, h.2]
  exact evolve_zero_gains b1 b2 x y n


theorem gain_regimes
    {p q b1 b2 x y : Rat} (hg : gap b1 b2 x y ≠ 0) :
    (p + q = 1
        → gap b1 b2 (evolve p q b1 b2 x y 1).1
            (evolve p q b1 b2 x y 1).2 = 0)
      ∧ (1 < p + q
          → gap b1 b2 (stepX p b1 b2 x y)
              (stepY q b1 b2 x y)
              * gap b1 b2 x y < 0)
      ∧ (p + q = 2
          → gap b1 b2 (evolve p q b1 b2 x y 1).1
              (evolve p q b1 b2 x y 1).2
            = - gap b1 b2 x y)
      ∧ (2 < p + q
          → absR (gap b1 b2 x y)
            < absR (gap b1 b2
                (evolve p q b1 b2 x y 1).1
                (evolve p q b1 b2 x y 1).2))
      ∧ (p = 0 → ∀ n : Nat,
          (evolve p q b1 b2 x y n).1 = x)
      ∧ (q = 0 → ∀ n : Nat,
          (evolve p q b1 b2 x y n).2 = y)
      ∧ (p = 0 ∧ q = 0 → ∀ n : Nat,
          evolve p q b1 b2 x y n = (x, y)) := by
  refine ⟨fun h => critical_one_step_flat h,
    fun h => gap_sign_flip h hg,
    fun h => (gap_abs_preserved_sum_two h).1,
    fun h => gap_abs_grows_sum_gt_two h hg,
    fun h n => evolve_fst_of_p_eq_zero h n,
    fun h n => evolve_snd_of_q_eq_zero h n,
    fun h n => evolve_of_gains_eq_zero h n⟩
