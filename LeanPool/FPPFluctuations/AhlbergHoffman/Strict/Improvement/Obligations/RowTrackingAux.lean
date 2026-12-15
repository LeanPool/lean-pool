/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Helper lemmas for `row_tracking`

The row-keeping rule: start on row zero, keep the current row `k t` while the polygon stays within
`b / 4` of it, and
otherwise move to the nearest row `round (y (t + 1) / σ)`. The rule is a recursive definition
`rows`, and the lemmas
below prove tracking, the change criterion, the count of changes (`≤ 5 V / b`, by a potential
argument) and the row
variation (`≤ 5 V / (2 σ)`).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.RowTrackingAux

/-- The row kept along the polygon `y`: row zero at time zero, the current row while within `b / 4`,
otherwise the nearest
row. -/
noncomputable def rows (σ b : ℝ) (y : ℕ → ℝ) : ℕ → ℤ
  | 0 => 0
  | t + 1 =>
      if |y (t + 1) - (rows σ b y t : ℝ) * σ| ≤ b / 4 then rows σ b y t else round (y (t + 1) / σ)

variable {σ b : ℝ} {y : ℕ → ℝ}

theorem rows_zero : rows σ b y 0 = 0 := rfl

theorem rows_succ_of_le {t : ℕ} (h : |y (t + 1) - (rows σ b y t : ℝ) * σ| ≤ b / 4) :
    rows σ b y (t + 1) = rows σ b y t := by
  change (if |y (t + 1) - (rows σ b y t : ℝ) * σ| ≤ b / 4 then rows σ b y t else round (y (t + 1) /
  σ)) = _
  simp only [h, ↓reduceIte]

theorem rows_succ_of_lt {t : ℕ} (h : b / 4 < |y (t + 1) - (rows σ b y t : ℝ) * σ|) :
    rows σ b y (t + 1) = round (y (t + 1) / σ) := by
  change (if |y (t + 1) - (rows σ b y t : ℝ) * σ| ≤ b / 4 then rows σ b y t else round (y (t + 1) /
  σ)) = _
  simp only [not_le.mpr h, ↓reduceIte]

/-- The nearest row to `x` is within `σ / 2` of `x`. -/
theorem abs_sub_round_mul_le (hσ : 0 < σ) (x : ℝ) :
    |x - (round (x / σ) : ℝ) * σ| ≤ σ / 2 := by
  have h := abs_sub_round (x / σ)
  have e : x - (round (x / σ) : ℝ) * σ = (x / σ - round (x / σ)) * σ := by
    field_simp
  rw [e, abs_mul, abs_of_pos hσ]
  calc |x / σ - round (x / σ)| * σ ≤ 1 / 2 * σ := mul_le_mul_of_nonneg_right h hσ.le
    _ = σ / 2 := by ring

/-- Tracking: the kept row is always within `b / 4` of the polygon. -/
theorem tracking (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (hy0 : y 0 = 0) (t : ℕ) :
    |y t - (rows σ b y t : ℝ) * σ| ≤ b / 4 := by
  rcases t with _ | t
  · simp only [rows_zero, hy0, Int.cast_zero, zero_mul, sub_zero, abs_zero]
    linarith
  · by_cases h : |y (t + 1) - (rows σ b y t : ℝ) * σ| ≤ b / 4
    · rw [rows_succ_of_le h]
      exact h
    · rw [rows_succ_of_lt (not_le.mp h)]
      have := abs_sub_round_mul_le hσ (y (t + 1))
      linarith

/-- The row changes at step `t` exactly when the polygon leaves the `b / 4`-band of the current row.
-/
theorem change_iff (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (t : ℕ) :
    (rows σ b y (t + 1) ≠ rows σ b y t ↔ b / 4 < |y (t + 1) - (rows σ b y t : ℝ) * σ|) := by
  constructor
  · intro hne
    by_contra hlt
    exact hne (rows_succ_of_le (not_lt.mp hlt))
  · intro hlt heq
    rw [rows_succ_of_lt hlt] at heq
    have := abs_sub_round_mul_le hσ (y (t + 1))
    rw [heq] at this
    linarith

/-- After a change the polygon is within `σ / 2` of the new row. -/
theorem change_close (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (t : ℕ) (hne : rows σ b y (t + 1) ≠ rows σ b y
t) :
    |y (t + 1) - (rows σ b y (t + 1) : ℝ) * σ| ≤ σ / 2 := by
  have hlt := (change_iff (y := y) hσ hσb t).mp hne
  rw [rows_succ_of_lt hlt]
  exact abs_sub_round_mul_le hσ (y (t + 1))

/-- The triangle inequality for the distance to a fixed row. -/
theorem abs_sub_row_le (t : ℕ) (k : ℝ) :
    |y (t + 1) - k| ≤ |y t - k| + |y (t + 1) - y t| := by
  calc |y (t + 1) - k| = |(y t - k) + (y (t + 1) - y t)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-- The number of row changes among the first `n` steps, as a real number. -/
noncomputable def changes (σ b : ℝ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, (if rows σ b y (t + 1) ≠ rows σ b y t then (1 : ℝ) else 0)

theorem changes_nonneg (n : ℕ) : 0 ≤ changes σ b y n := by
  unfold changes
  exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num

/-- The potential inequality: each change costs `b / 4 - σ / 2` of variation, and the current
distance
to the kept row is also paid for. -/
theorem potential (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (hy0 : y 0 = 0) (n : ℕ) :
    (b / 4 - σ / 2) * changes σ b y n + |y n - (rows σ b y n : ℝ) * σ| ≤
      ∑ t ∈ Finset.range n, |y (t + 1) - y t| := by
  induction n with
  | zero => simp [changes, hy0, rows_zero]
  | succ n ih =>
    unfold changes at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have htri := abs_sub_row_le (y := y) n ((rows σ b y n : ℝ) * σ)
    by_cases h : |y (n + 1) - (rows σ b y n : ℝ) * σ| ≤ b / 4
    · have hk := rows_succ_of_le h
      have hne : ¬ (rows σ b y (n + 1) ≠ rows σ b y n) := fun h' => h' hk
      simp only [hne, ↓reduceIte]
      rw [hk]
      linarith
    · have hlt := not_le.mp h
      have hne := (change_iff (y := y) hσ hσb n).mpr hlt
      have hclose := change_close (y := y) hσ hσb n hne
      simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
      linarith

/-- At most `5 V / b` changes (in the multiplied form). -/
theorem changes_mul_le (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (hy0 : y 0 = 0) (n : ℕ) :
    b * changes σ b y n ≤ 5 * ∑ t ∈ Finset.range n, |y (t + 1) - y t| := by
  have hp := potential (y := y) hσ hσb hy0 n
  have hc := changes_nonneg (σ := σ) (b := b) (y := y) n
  have h1 : (b / 5) * changes σ b y n ≤ (b / 4 - σ / 2) * changes σ b y n :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h2 := abs_nonneg (y n - (rows σ b y n : ℝ) * σ)
  linarith

/-- One step of the row variation: a row change at step `t` moves the row by at most `3 b / 10 + |y
(t + 1) - y t|`
(in units of `σ`). -/
theorem row_step_le (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (hy0 : y 0 = 0) (t : ℕ) :
    |((rows σ b y (t + 1) : ℤ) : ℝ) - (rows σ b y t : ℤ)| * σ ≤
      (3 * b / 10) * (if rows σ b y (t + 1) ≠ rows σ b y t then (1 : ℝ) else 0) +
        |y (t + 1) - y t| := by
  have hd := abs_nonneg (y (t + 1) - y t)
  by_cases hne : rows σ b y (t + 1) ≠ rows σ b y t
  · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
    have h1 := change_close (y := y) hσ hσb t hne
    have h2 := tracking (y := y) hσ hσb hy0 t
    rw [← abs_of_pos hσ, ← abs_mul, abs_of_pos hσ]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have h3 := le_abs_self (y (t + 1) - y t)
    have h4 := neg_abs_le (y (t + 1) - y t)
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  · simp only [hne, ↓reduceIte]
    have : rows σ b y (t + 1) = rows σ b y t := not_not.mp hne
    rw [this]
    simp

/-- The full conclusion of `row_tracking`. -/
theorem exists_rows (σ b : ℝ) (hσ : 0 < σ) (hσb : 10 * σ ≤ b) (T : ℕ) (y : ℕ → ℝ) (hy0 : y 0 = 0) :
    ∃ k : ℕ → ℤ, k 0 = 0 ∧
      (∀ t ≤ T, |y t - (k t : ℝ) * σ| ≤ b / 4) ∧
      (∀ t < T, (k (t + 1) ≠ k t ↔ b / 4 < |y (t + 1) - (k t : ℝ) * σ|)) ∧
      (∀ t < T, k (t + 1) ≠ k t → |y (t + 1) - (k (t + 1) : ℝ) * σ| ≤ σ / 2) ∧
      ((((Finset.range T).filter (fun t => k (t + 1) ≠ k t)).card : ℕ) : ℝ) ≤
        5 / b * ∑ t ∈ Finset.range T, |y (t + 1) - y t| ∧
      (((∑ t ∈ Finset.range T, |k (t + 1) - k t| : ℤ)) : ℝ) ≤
        5 / (2 * σ) * ∑ t ∈ Finset.range T, |y (t + 1) - y t| := by
  have hb : 0 < b := by linarith
  have hcard : ((((Finset.range T).filter (fun t => rows σ b y (t + 1) ≠ rows σ b y t)).card : ℕ) :
  ℝ) =
      changes σ b y T := by
    unfold changes
    rw [Finset.natCast_card_filter]
  have hcm := changes_mul_le (y := y) hσ hσb hy0 T
  refine ⟨rows σ b y, rows_zero, fun t _ => tracking hσ hσb hy0 t, fun t _ => change_iff hσ hσb t,
    fun t _ => change_close hσ hσb t, ?_, ?_⟩
  · rw [hcard, div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith
  · have hsum : (((∑ t ∈ Finset.range T, |rows σ b y (t + 1) - rows σ b y t| : ℤ)) : ℝ) * σ ≤
        (3 * b / 10) * changes σ b y T + ∑ t ∈ Finset.range T, |y (t + 1) - y t| := by
      push_cast
      rw [Finset.sum_mul, changes, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => row_step_le hσ hσb hy0 t
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith

end AhlbergHoffman.Strict.Improvement.RowTrackingAux
