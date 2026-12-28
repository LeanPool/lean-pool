/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GalaxyRotationMirage.Evolution

/-! # Flatness attainment and driven level

Candidate model only. Claims only what Lean proves.
No added numbers: tolerances, targets, and drives
are declared inputs.

At positive gains with `p + q < 2` the gap factor
has absolute value below one, so the coupled
evolution attains flatness within every declared
tolerance and both shells attain their limit flat
profile within every tolerance. Exact finite-step
flatness happens only from an already flat start or
at the critical gain sum. A common declared drive
added to both shells leaves the gap untouched,
shifts the level by exactly the drive, and a unique
drive attains any declared level target in one step.
-/

namespace LeanPool.GalaxyRotationMirage

public section

/-- Limit flat level the evolution tends to:
initial level plus the exact total level drift. -/
@[expose] def limitLevel (p q b1 b2 x y : Rat) :
    Rat :=
  level b1 b2 x y
    + (p - q) * gap b1 b2 x y / (2 * (p + q))

/-- Limit inner excess on the flat profile. -/
@[expose] def limitX (p q b1 b2 x y : Rat) : Rat :=
  excessFor (limitLevel p q b1 b2 x y) b1

/-- Limit outer excess on the flat profile. -/
@[expose] def limitY (p q b1 b2 x y : Rat) : Rat :=
  excessFor (limitLevel p q b1 b2 x y) b2

theorem factor_abs_lt_one {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) (hstab : p + q < 2) :
    absR (factor p q) < 1 := by
  unfold factor
  by_cases h : 0 ≤ 1 - p - q
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem limitX_eq {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) :
    limitX p q b1 b2 x y
      = x + p * gap b1 b2 x y / (p + q) := by
  unfold limitX limitLevel excessFor level gap
  grind

theorem limitY_eq {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) :
    limitY p q b1 b2 x y
      = y - q * gap b1 b2 x y / (p + q) := by
  unfold limitY limitLevel excessFor level gap
  grind

theorem gap_limit (p q b1 b2 x y : Rat) :
    gap b1 b2 (limitX p q b1 b2 x y)
        (limitY p q b1 b2 x y) = 0 := by
  unfold limitX limitY
  exact gap_excessFor _ b1 b2

theorem speedSq_limitX (p q b1 b2 x y : Rat) :
    speedSq b1 (limitX p q b1 b2 x y)
      = limitLevel p q b1 b2 x y := by
  unfold limitX
  exact speedSq_excessFor _ b1

theorem speedSq_limitY (p q b1 b2 x y : Rat) :
    speedSq b2 (limitY p q b1 b2 x y)
      = limitLevel p q b1 b2 x y := by
  unfold limitY
  exact speedSq_excessFor _ b2

theorem evolve_fst_sub_limitX {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    (evolve p q b1 b2 x y n).1
        - limitX p q b1 b2 x y
      = - (p * gap b1 b2 x y
          * powR (factor p q) n / (p + q)) := by
  rw [evolve_fst_closed h n, limitX_eq h]
  grind

theorem evolve_snd_sub_limitY {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    (evolve p q b1 b2 x y n).2
        - limitY p q b1 b2 x y
      = q * gap b1 b2 x y
          * powR (factor p q) n / (p + q) := by
  rw [evolve_snd_closed h n, limitY_eq h]
  grind

theorem absR_neg (x : Rat) : absR (-x) = absR x := by
  by_cases h : 0 ≤ x
  · rw [absR_of_nonpos (by grind), absR_of_nonneg h]
    grind
  · rw [absR_of_nonneg (by grind),
      absR_of_nonpos (by grind)]

theorem absR_div_of_pos {a b : Rat} (hb : 0 < b) :
    absR (a / b) = absR a / b := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h,
      absR_of_nonneg
        (div_nonneg_of_nonneg_of_pos h hb)]
  · have hle : a / b ≤ 0 := by
      by_cases hc : a = 0
      · rw [hc]; grind
      · have hpos : 0 < (-a) / b :=
          div_pos_of_pos_of_pos (by grind) hb
        have e : (-a) / b = - (a / b) := by grind
        grind
    rw [absR_of_nonpos hle, absR_of_nonpos (by grind)]
    grind

theorem coeff_abs_le {p q : Rat}
    (hp : 0 < p) (hq : 0 < q) :
    p / (p + q) ≤ 1 ∧ q / (p + q) ≤ 1 := by
  constructor
  · exact div_le_one_of_le_of_pos (by grind) (by grind)
  · exact div_le_one_of_le_of_pos (by grind) (by grind)

theorem fst_abs_error {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (n : Nat) :
    absR ((evolve p q b1 b2 x y n).1
        - limitX p q b1 b2 x y)
      ≤ powR (absR (factor p q)) n
        * absR (gap b1 b2 x y) := by
  have h : p + q ≠ 0 := by grind
  rw [evolve_fst_sub_limitX h n, absR_neg]
  have e : p * gap b1 b2 x y
        * powR (factor p q) n / (p + q)
      = (p / (p + q))
        * (powR (factor p q) n * gap b1 b2 x y) := by
    grind
  rw [e, absR_mul, absR_mul, absR_powR]
  have hc : absR (p / (p + q)) ≤ 1 := by
    rw [absR_of_nonneg
      (div_nonneg_of_nonneg_of_pos (by grind)
        (by grind))]
    exact (coeff_abs_le hp hq).1
  have hnn : 0 ≤ powR (absR (factor p q)) n
      * absR (gap b1 b2 x y) :=
    Rat.mul_nonneg (powR_nonneg (absR_nonneg _) n)
      (absR_nonneg _)
  have hle := Rat.mul_le_mul_of_nonneg_right hc hnn
  grind

theorem snd_abs_error {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (n : Nat) :
    absR ((evolve p q b1 b2 x y n).2
        - limitY p q b1 b2 x y)
      ≤ powR (absR (factor p q)) n
        * absR (gap b1 b2 x y) := by
  have h : p + q ≠ 0 := by grind
  rw [evolve_snd_sub_limitY h n]
  have e : q * gap b1 b2 x y
        * powR (factor p q) n / (p + q)
      = (q / (p + q))
        * (powR (factor p q) n * gap b1 b2 x y) := by
    grind
  rw [e, absR_mul, absR_mul, absR_powR]
  have hc : absR (q / (p + q)) ≤ 1 := by
    rw [absR_of_nonneg
      (div_nonneg_of_nonneg_of_pos (by grind)
        (by grind))]
    exact (coeff_abs_le hp hq).2
  have hnn : 0 ≤ powR (absR (factor p q)) n
      * absR (gap b1 b2 x y) :=
    Rat.mul_nonneg (powR_nonneg (absR_nonneg _) n)
      (absR_nonneg _)
  have hle := Rat.mul_le_mul_of_nonneg_right hc hnn
  grind

theorem flatness_tolerance {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (hstab : p + q < 2)
    {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat,
      absR (gap b1 b2 (evolve p q b1 b2 x y n).1
          (evolve p q b1 b2 x y n).2) < eps
      ∧ absR ((evolve p q b1 b2 x y n).1
          - limitX p q b1 b2 x y) < eps
      ∧ absR ((evolve p q b1 b2 x y n).2
          - limitY p q b1 b2 x y) < eps := by
  have hr := factor_abs_lt_one hp hq hstab
  have hD : (0 : Rat) < absR (gap b1 b2 x y) + 1 := by
    have := absR_nonneg (gap b1 b2 x y); grind
  obtain ⟨n, hn⟩ := powR_tendsto_zero
    (absR_nonneg _) hr
    (div_pos_of_pos_of_pos heps hD)
  have hbound : powR (absR (factor p q)) n
        * absR (gap b1 b2 x y) < eps := by
    have hpow : 0 ≤ powR (absR (factor p q)) n :=
      powR_nonneg (absR_nonneg _) n
    have hmul : powR (absR (factor p q)) n
          * absR (gap b1 b2 x y)
        ≤ powR (absR (factor p q)) n
          * (absR (gap b1 b2 x y) + 1) := by
      have h := Rat.mul_le_mul_of_nonneg_left
        (show absR (gap b1 b2 x y)
          ≤ absR (gap b1 b2 x y) + 1 by grind) hpow
      grind
    have hlt : powR (absR (factor p q)) n
          * (absR (gap b1 b2 x y) + 1) < eps := by
      have h := (Rat.mul_lt_mul_right hD).mpr hn
      have e : eps / (absR (gap b1 b2 x y) + 1)
          * (absR (gap b1 b2 x y) + 1) = eps := by grind
      grind
    grind
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [absR_gap_evolve]; exact hbound
  · have := fst_abs_error (b1 := b1) (b2 := b2)
      (x := x) (y := y) hp hq n
    grind
  · have := snd_abs_error (b1 := b1) (b2 := b2)
      (x := x) (y := y) hp hq n
    grind

theorem finite_arrival_iff {p q b1 b2 x y : Rat}
    (n : Nat) :
    gap b1 b2 (evolve p q b1 b2 x y n).1
        (evolve p q b1 b2 x y n).2 = 0
      ↔ gap b1 b2 x y = 0
        ∨ (factor p q = 0 ∧ 0 < n) := by
  rw [gap_evolve]
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl hp =>
      by_cases hn : n = 0
      · rw [hn] at hp; grind [powR]
      · exact Or.inr
          ⟨(powR_eq_zero_iff (by omega)).mp hp,
            by omega⟩
    | inr hp => exact Or.inl hp
  · intro h
    cases h with
    | inl hg => rw [hg]; grind
    | inr hc =>
      obtain ⟨hf, hn⟩ := hc
      have hpow : powR (factor p q) n = 0 := by
        rw [hf]
        cases n with
        | zero => omega
        | succ k => grind [powR]
      rw [hpow]; grind

theorem critical_one_step_flat {p q b1 b2 x y : Rat}
    (h : p + q = 1) :
    gap b1 b2 (evolve p q b1 b2 x y 1).1
        (evolve p q b1 b2 x y 1).2 = 0 := by
  rw [gap_evolve, factor_of_sum_one h]
  grind [powR]

theorem gap_drive (b1 b2 x y d : Rat) :
    gap b1 b2 (x + d) (y + d) = gap b1 b2 x y := by
  unfold gap
  grind

theorem level_drive (b1 b2 x y d : Rat) :
    level b1 b2 (x + d) (y + d)
      = level b1 b2 x y + d := by
  unfold level
  grind

theorem budget_drive (x y d : Rat) :
    budget (x + d) (y + d) = budget x y + 2 * d := by
  unfold budget
  grind

theorem drive_unique {b1 b2 x y target d : Rat}
    (h : level b1 b2 (x + d) (y + d) = target) :
    d = target - level b1 b2 x y := by
  rw [level_drive] at h
  grind

theorem limitLevel_symmetric (p b1 b2 x y : Rat) :
    limitLevel p p b1 b2 x y = level b1 b2 x y := by
  unfold limitLevel
  grind

theorem limitX_symmetric {p b1 b2 x y : Rat} :
    limitX p p b1 b2 x y
      = excessFor (level b1 b2 x y) b1 := by
  unfold limitX
  rw [limitLevel_symmetric]


theorem flatness_attainment_tolerance
    {p q b1 b2 x y eps : Rat} (hp : 0 < p) (hq : 0 < q) (hstab : p + q < 2) (heps : 0 < eps) :
    (∃ n : Nat,
        absR (gap b1 b2 (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2) < eps
        ∧ absR ((evolve p q b1 b2 x y n).1
            - limitX p q b1 b2 x y) < eps
        ∧ absR ((evolve p q b1 b2 x y n).2
            - limitY p q b1 b2 x y) < eps)
      ∧ gap b1 b2 (limitX p q b1 b2 x y)
          (limitY p q b1 b2 x y) = 0
      ∧ speedSq b1 (limitX p q b1 b2 x y)
          = limitLevel p q b1 b2 x y
      ∧ speedSq b2 (limitY p q b1 b2 x y)
          = limitLevel p q b1 b2 x y := by
  exact ⟨flatness_tolerance hp hq hstab heps,
    gap_limit p q b1 b2 x y,
    speedSq_limitX p q b1 b2 x y,
    speedSq_limitY p q b1 b2 x y⟩

theorem finite_arrival_obstruction
    {p q b1 b2 x y : Rat} {n : Nat}  :
    (gap b1 b2 (evolve p q b1 b2 x y n).1
          (evolve p q b1 b2 x y n).2 = 0
        ↔ gap b1 b2 x y = 0
          ∨ (factor p q = 0 ∧ 0 < n))
      ∧ (p + q = 1
          → gap b1 b2 (evolve p q b1 b2 x y 1).1
              (evolve p q b1 b2 x y 1).2 = 0)
      ∧ (gap b1 b2 x y = 0
          → ∀ m : Nat, evolve p q b1 b2 x y m = (x, y)) := by
  refine ⟨finite_arrival_iff n,
    fun h => critical_one_step_flat h,
    fun hg m => evolve_of_gap_zero hg m⟩

theorem driven_level_attainment
    {b1 b2 x y target : Rat}  :
    gap b1 b2 (x + (target - level b1 b2 x y))
          (y + (target - level b1 b2 x y))
        = gap b1 b2 x y
      ∧ level b1 b2 (x + (target - level b1 b2 x y))
          (y + (target - level b1 b2 x y)) = target
      ∧ (∀ d : Rat,
          level b1 b2 (x + d) (y + d) = target
            → d = target - level b1 b2 x y)
      ∧ budget (x + (target - level b1 b2 x y))
          (y + (target - level b1 b2 x y))
        = budget x y
          + 2 * (target - level b1 b2 x y) := by
  refine ⟨gap_drive b1 b2 x y _,
    by rw [level_drive]; grind,
    fun d h => drive_unique h,
    budget_drive x y _⟩
