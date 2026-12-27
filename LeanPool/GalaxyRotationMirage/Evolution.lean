/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GalaxyRotationMirage.Basic
public import LeanPool.PreparedStability.Dynamics

/-! # Coupled two-shell sector evolution

Candidate model only. Claims only what Lean proves.
No added numbers: gains, baryonic terms, and initial
excesses are declared inputs.

Specified dynamics: the inner excess moves by gain
`p` times the flatness gap and the outer excess
moves back by gain `q` times the gap. A positive
gap means the outer shell is fast relative to the
inner, so the inner excess rises and the outer
falls; a negative gap reverses both. The gap is
multiplied by exactly `1 - p - q` per step, budget
and level move by exact declared amounts, symmetric
gains conserve budget and level exactly, and both
shells have exact closed forms around the flat
profile they evolve toward. This evolution, not a
static profile identity, is the object: attainment,
finite-arrival obstruction, regimes, and kill
criteria are all statements about its iterates.
-/

namespace LeanPool.GalaxyRotationMirage

public section

/-- Gap factor per step at gains `p` and `q`. -/
@[expose] def factor (p q : Rat) : Rat := 1 - p - q

/-- Inner excess after one coupled step. -/
@[expose] def stepX (p b1 b2 x y : Rat) : Rat :=
  x + p * gap b1 b2 x y

/-- Outer excess after one coupled step. -/
@[expose] def stepY (q b1 b2 x y : Rat) : Rat :=
  y - q * gap b1 b2 x y

/-- Iterated coupled evolution of the two shells. -/
@[expose] def evolve (p q b1 b2 x y : Rat) :
    Nat → Rat × Rat
  | 0 => (x, y)
  | n + 1 =>
      let s := evolve p q b1 b2 x y n
      (stepX p b1 b2 s.1 s.2, stepY q b1 b2 s.1 s.2)

theorem evolve_zero (p q b1 b2 x y : Rat) :
    evolve p q b1 b2 x y 0 = (x, y) := rfl

theorem evolve_succ (p q b1 b2 x y : Rat) (n : Nat) :
    evolve p q b1 b2 x y (n + 1)
      = (stepX p b1 b2 (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2,
          stepY q b1 b2 (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2) := rfl

theorem evolve_one (p q b1 b2 x y : Rat) :
    evolve p q b1 b2 x y 1
      = (stepX p b1 b2 x y, stepY q b1 b2 x y) := rfl

theorem gap_step (p q b1 b2 x y : Rat) :
    gap b1 b2 (stepX p b1 b2 x y)
        (stepY q b1 b2 x y)
      = factor p q * gap b1 b2 x y := by
  have hG : gap b1 b2 x y = b2 + y - (b1 + x) := rfl
  unfold gap stepX stepY factor
  grind

theorem budget_step (p q b1 b2 x y : Rat) :
    budget (stepX p b1 b2 x y) (stepY q b1 b2 x y)
      = budget x y + (p - q) * gap b1 b2 x y := by
  unfold budget stepX stepY
  grind

theorem level_step (p q b1 b2 x y : Rat) :
    level b1 b2 (stepX p b1 b2 x y)
        (stepY q b1 b2 x y)
      = level b1 b2 x y
        + (p - q) / 2 * gap b1 b2 x y := by
  have hG : gap b1 b2 x y = b2 + y - (b1 + x) := rfl
  unfold level stepX stepY gap
  grind

theorem stepX_sub (p b1 b2 x y : Rat) :
    stepX p b1 b2 x y - x = p * gap b1 b2 x y := by
  unfold stepX
  grind

theorem stepY_sub (q b1 b2 x y : Rat) :
    stepY q b1 b2 x y - y = - q * gap b1 b2 x y := by
  unfold stepY
  grind

theorem stepX_ne_iff (p b1 b2 x y : Rat) :
    stepX p b1 b2 x y ≠ x
      ↔ p ≠ 0 ∧ gap b1 b2 x y ≠ 0 := by
  unfold stepX
  constructor
  · intro h
    constructor
    · intro hp; simp [hp] at h; exact h (by grind)
    · intro hg; simp [hg] at h; exact h (by grind)
  · intro h hc
    have : p * gap b1 b2 x y = 0 := by grind
    cases Rat.mul_eq_zero.mp this with
    | inl h1 => exact h.1 h1
    | inr h1 => exact h.2 h1

theorem stepY_ne_iff (q b1 b2 x y : Rat) :
    stepY q b1 b2 x y ≠ y
      ↔ q ≠ 0 ∧ gap b1 b2 x y ≠ 0 := by
  unfold stepY
  constructor
  · intro h
    constructor
    · intro hq; simp [hq] at h; exact h (by grind)
    · intro hg; simp [hg] at h; exact h (by grind)
  · intro h hc
    have : q * gap b1 b2 x y = 0 := by grind
    cases Rat.mul_eq_zero.mp this with
    | inl h1 => exact h.1 h1
    | inr h1 => exact h.2 h1

theorem stepX_gt_of_pos {p b1 b2 x y : Rat}
    (hp : 0 < p) (hg : 0 < gap b1 b2 x y) :
    x < stepX p b1 b2 x y := by
  unfold stepX
  have := Rat.mul_pos hp hg
  grind

theorem stepY_lt_of_pos {q b1 b2 x y : Rat}
    (hq : 0 < q) (hg : 0 < gap b1 b2 x y) :
    stepY q b1 b2 x y < y := by
  unfold stepY
  have := Rat.mul_pos hq hg
  grind

theorem stepX_lt_of_neg {p b1 b2 x y : Rat}
    (hp : 0 < p) (hg : gap b1 b2 x y < 0) :
    stepX p b1 b2 x y < x := by
  unfold stepX
  have h := Rat.mul_pos hp
    (show (0 : Rat) < - gap b1 b2 x y by grind)
  grind

theorem stepY_gt_of_neg {q b1 b2 x y : Rat}
    (hq : 0 < q) (hg : gap b1 b2 x y < 0) :
    y < stepY q b1 b2 x y := by
  unfold stepY
  have h := Rat.mul_pos hq
    (show (0 : Rat) < - gap b1 b2 x y by grind)
  grind

theorem step_fixed_of_gap_zero {p q b1 b2 x y : Rat}
    (hg : gap b1 b2 x y = 0) :
    stepX p b1 b2 x y = x
      ∧ stepY q b1 b2 x y = y := by
  unfold stepX stepY
  rw [hg]
  constructor <;> grind

theorem gap_evolve (p q b1 b2 x y : Rat) (n : Nat) :
    gap b1 b2 (evolve p q b1 b2 x y n).1
        (evolve p q b1 b2 x y n).2
      = powR (factor p q) n * gap b1 b2 x y := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    rw [gap_step, ih, powR_succ]
    grind

theorem evolve_of_gap_zero {p q b1 b2 x y : Rat}
    (hg : gap b1 b2 x y = 0) (n : Nat) :
    evolve p q b1 b2 x y n = (x, y) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, ih]
    simp only []
    have h := step_fixed_of_gap_zero
      (p := p) (q := q) hg
    rw [h.1, h.2]

/-- At symmetric gains, the two squared speeds evolve by the shared two-site relaxation. -/
theorem speedSq_evolve_symmetric_eq_relaxIter (p b1 b2 x y : Rat) (n : Nat) :
    (speedSq b1 (evolve p p b1 b2 x y n).1, speedSq b2 (evolve p p b1 b2 x y n).2) =
      PreparedStability.relaxIter (2 * p) n (speedSq b1 x, speedSq b2 y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve_succ, PreparedStability.relaxIter_succ, ← ih]
    apply Prod.ext
    · grind [speedSq, stepX, gap, PreparedStability.relaxStep]
    · grind [speedSq, stepY, gap, PreparedStability.relaxStep]

theorem budget_evolve_symmetric
    (p b1 b2 x y : Rat) (n : Nat) :
    budget (evolve p p b1 b2 x y n).1
        (evolve p p b1 b2 x y n).2
      = budget x y := by
  have hpair := speedSq_evolve_symmetric_eq_relaxIter p b1 b2 x y n
  have hsum := PreparedStability.relaxIter_sum (2 * p) (speedSq b1 x) (speedSq b2 y) n
  rw [← hpair] at hsum
  grind [budget, speedSq]

theorem level_evolve_symmetric
    (p b1 b2 x y : Rat) (n : Nat) :
    level b1 b2 (evolve p p b1 b2 x y n).1
        (evolve p p b1 b2 x y n).2
      = level b1 b2 x y := by
  have hbudget := budget_evolve_symmetric p b1 b2 x y n
  grind [level, budget, speedSq]

theorem evolve_fst_closed {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    (evolve p q b1 b2 x y n).1
      = x + p * gap b1 b2 x y
          * (1 - powR (factor p q) n) / (p + q) := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    have hstep : (evolve p q b1 b2 x y (k + 1)).1
        = (evolve p q b1 b2 x y k).1
          + p * gap b1 b2 (evolve p q b1 b2 x y k).1
              (evolve p q b1 b2 x y k).2 := rfl
    rw [hstep, gap_evolve, ih, powR_succ]
    unfold factor
    grind

theorem evolve_snd_closed {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    (evolve p q b1 b2 x y n).2
      = y - q * gap b1 b2 x y
          * (1 - powR (factor p q) n) / (p + q) := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    have hstep : (evolve p q b1 b2 x y (k + 1)).2
        = (evolve p q b1 b2 x y k).2
          - q * gap b1 b2 (evolve p q b1 b2 x y k).1
              (evolve p q b1 b2 x y k).2 := rfl
    rw [hstep, gap_evolve, ih, powR_succ]
    unfold factor
    grind

theorem budget_evolve {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    budget (evolve p q b1 b2 x y n).1
        (evolve p q b1 b2 x y n).2
      = budget x y + (p - q) * gap b1 b2 x y
          * (1 - powR (factor p q) n) / (p + q) := by
  rw [evolve_fst_closed h n, evolve_snd_closed h n]
  unfold budget
  grind

theorem level_evolve {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    level b1 b2 (evolve p q b1 b2 x y n).1
        (evolve p q b1 b2 x y n).2
      = level b1 b2 x y
        + (p - q) * gap b1 b2 x y
          * (1 - powR (factor p q) n)
          / (2 * (p + q)) := by
  rw [evolve_fst_closed h n, evolve_snd_closed h n]
  unfold level
  grind

theorem gap_sq_evolve (p q b1 b2 x y : Rat)
    (n : Nat) :
    gap b1 b2 (evolve p q b1 b2 x y n).1
          (evolve p q b1 b2 x y n).2
        * gap b1 b2 (evolve p q b1 b2 x y n).1
          (evolve p q b1 b2 x y n).2
      = powR (factor p q * factor p q) n
        * (gap b1 b2 x y * gap b1 b2 x y) := by
  induction n with
  | zero => grind [evolve, powR]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    rw [gap_step, powR_succ]
    have h := ih
    grind

theorem absR_powR (r : Rat) (t : Nat) :
    absR (powR r t) = powR (absR r) t := by
  induction t with
  | zero => grind [powR, absR]
  | succ k ih =>
    rw [powR_succ, powR_succ, absR_mul, ih]

theorem absR_gap_evolve (p q b1 b2 x y : Rat)
    (n : Nat) :
    absR (gap b1 b2 (evolve p q b1 b2 x y n).1
        (evolve p q b1 b2 x y n).2)
      = powR (absR (factor p q)) n
        * absR (gap b1 b2 x y) := by
  rw [gap_evolve, absR_mul, absR_powR]

theorem evolve_fst_of_p_zero (q b1 b2 x y : Rat)
    (n : Nat) :
    (evolve 0 q b1 b2 x y n).1 = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    unfold stepX
    rw [ih]
    grind

theorem evolve_snd_of_q_zero (p b1 b2 x y : Rat)
    (n : Nat) :
    (evolve p 0 b1 b2 x y n).2 = y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    unfold stepY
    rw [ih]
    grind

theorem evolve_zero_gains (b1 b2 x y : Rat)
    (n : Nat) :
    evolve 0 0 b1 b2 x y n = (x, y) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, ih]
    simp only []
    unfold stepX stepY
    grind

theorem factor_of_sum_one {p q : Rat}
    (h : p + q = 1) : factor p q = 0 := by
  unfold factor
  grind

theorem factor_of_sum_two {p q : Rat}
    (h : p + q = 2) : factor p q = -1 := by
  unfold factor
  grind

theorem factor_neg_of_sum_gt_one {p q : Rat}
    (h : 1 < p + q) : factor p q < 0 := by
  unfold factor
  grind

theorem factor_nonneg_of_sum_le_one {p q : Rat}
    (h : p + q ≤ 1) : 0 ≤ factor p q := by
  unfold factor
  grind

theorem speedSq_evolve_fst {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    speedSq b1 (evolve p q b1 b2 x y n).1
      = speedSq b1 x + p * gap b1 b2 x y
          * (1 - powR (factor p q) n) / (p + q) := by
  rw [evolve_fst_closed h n]
  unfold speedSq
  grind

theorem speedSq_evolve_snd {p q b1 b2 x y : Rat}
    (h : p + q ≠ 0) (n : Nat) :
    speedSq b2 (evolve p q b1 b2 x y n).2
      = speedSq b2 y - q * gap b1 b2 x y
          * (1 - powR (factor p q) n) / (p + q) := by
  rw [evolve_snd_closed h n]
  unfold speedSq
  grind


theorem coupled_step_gap_budget_level
    {p q b1 b2 x y : Rat}  :
    gap b1 b2 (stepX p b1 b2 x y) (stepY q b1 b2 x y)
        = factor p q * gap b1 b2 x y
      ∧ budget (stepX p b1 b2 x y)
          (stepY q b1 b2 x y)
        = budget x y + (p - q) * gap b1 b2 x y
      ∧ level b1 b2 (stepX p b1 b2 x y)
          (stepY q b1 b2 x y)
        = level b1 b2 x y
          + (p - q) / 2 * gap b1 b2 x y
      ∧ (stepX p b1 b2 x y ≠ x
          ↔ p ≠ 0 ∧ gap b1 b2 x y ≠ 0)
      ∧ (stepY q b1 b2 x y ≠ y
          ↔ q ≠ 0 ∧ gap b1 b2 x y ≠ 0) := by
  exact ⟨gap_step p q b1 b2 x y,
    budget_step p q b1 b2 x y,
    level_step p q b1 b2 x y,
    stepX_ne_iff p b1 b2 x y,
    stepY_ne_iff q b1 b2 x y⟩

theorem symmetric_budget_level_invariant
    {p b1 b2 x y : Rat} (hp : 0 < p) :
    ∀ n : Nat,
        budget (evolve p p b1 b2 x y n).1
            (evolve p p b1 b2 x y n).2
          = budget x y
        ∧ level b1 b2 (evolve p p b1 b2 x y n).1
            (evolve p p b1 b2 x y n).2
          = level b1 b2 x y
        ∧ gap b1 b2 (evolve p p b1 b2 x y n).1
            (evolve p p b1 b2 x y n).2
          = powR (factor p p) n * gap b1 b2 x y := by
  have hpref : (0 : Rat) < p := hp
  intro n
  exact ⟨budget_evolve_symmetric p b1 b2 x y n,
    level_evolve_symmetric p b1 b2 x y n,
    gap_evolve p p b1 b2 x y n⟩

theorem closed_form_evolution
    {p q b1 b2 x y : Rat} (h : p + q ≠ 0) :
    ∀ n : Nat,
        (evolve p q b1 b2 x y n).1
          = x + p * gap b1 b2 x y
              * (1 - powR (factor p q) n) / (p + q)
        ∧ (evolve p q b1 b2 x y n).2
          = y - q * gap b1 b2 x y
              * (1 - powR (factor p q) n) / (p + q)
        ∧ gap b1 b2 (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2
          = powR (factor p q) n * gap b1 b2 x y
        ∧ budget (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2
          = budget x y + (p - q) * gap b1 b2 x y
              * (1 - powR (factor p q) n) / (p + q) := by
  intro n
  exact ⟨evolve_fst_closed h n, evolve_snd_closed h n,
    gap_evolve p q b1 b2 x y n, budget_evolve h n⟩
