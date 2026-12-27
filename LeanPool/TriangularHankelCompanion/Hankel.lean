/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Grid

/-! # Hankel determinants of the generated moment sequence

Original finite-core companion designed, directed, and reviewed by
Joe Bolle, formalized with Kai (AI assistant), licensed Apache-2.0. Companion to the original
proposal by Fierthraix (LeanPool issue #1543; Fierthraix/triangular-
resistor-hankel, OpenAI Codex for Fierthraix): no code copied, the original
Hankel determinant theorem for triangular resistor grids is not reproved or
claimed, and Fierthraix is credited as original proposer.  Joe Bolle and Kai
author this companion only.

The determinants studied are those of the moment sequence the specified row-
by-row grid generates.  The mechanism is the moment recurrence proved in
`Grid`: a sequence obeying `m (n+2) = 2 * m (n+1) - q * m n` has `2 x 2`
Hankel determinant evolving by the exact factor `q` per added row, and
vanishing `3 x 3` Hankel determinant at every offset, because two boundary
channels span only a two-dimensional space of moment windows.  For the grid,
`q = 1 - r * s` and the initial determinant is computed from the initial
state, giving a closed form, a complete sign classification, and sharp decay
in the nonnegative normalized regime (`r, s ≥ 0`, with
`r * s < 1` where stated; this subcriticality is an assumption on the
dimensionless coupling, not a consequence of passivity).  General-recurrence lemmas are stated only as the
induction step for the generated sequence. -/

namespace LeanPool.TriangularHankelCompanion

public section

/-! ## Evolution under the moment recurrence -/

/-- Evolution step: if three consecutive moment windows obey the grid recurrence
with factor `q`, the `2 x 2` Hankel determinant multiplies by exactly `q`
when one row is added.  This is the determinant's equation of motion, not a
static identity. -/
theorem hankel2_evolution_step {m : Nat → Rat} {q : Rat}
    {n : Nat}
    (h1 : m (n + 2) = 2 * m (n + 1) - q * m n)
    (h2 : m (n + 3) = 2 * m (n + 2) - q * m (n + 1)) :
    hankel2 m (n + 1) = q * hankel2 m n := by
  rw [hankel2_apply, hankel2_apply]
  have e1 : n + 1 + 1 = n + 2 := by grind
  have e2 : n + 1 + 2 = n + 3 := by grind
  rw [e1, e2, h1, h2]
  grind

/-- Closed form from evolution: a recurrence sequence's determinant at offset
`n` is its initial determinant times `q ^ n`, by induction on the number of
added rows. -/
theorem hankel2_closed_form_of_recurrence {m : Nat → Rat}
    {q : Rat}
    (hrec : ∀ n : Nat,
      m (n + 2) = 2 * m (n + 1) - q * m n) :
    ∀ n : Nat, hankel2 m n = hankel2 m 0 * q ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := hankel2_closed_form_of_recurrence hrec n
      have hstep := hankel2_evolution_step (hrec n) (hrec (n + 1))
      have hpow : q ^ (n + 1) = q ^ n * q := by grind
      rw [hstep, ih, hpow]
      grind

/-- Vanishing step: three consecutive windows obeying the grid recurrence force
the `3 x 3` Hankel determinant to vanish, since the third row of the block
is a combination of the first two. -/
theorem hankel3_eq_zero_of_recurrence {m : Nat → Rat}
    {q : Rat} {n : Nat}
    (h1 : m (n + 2) = 2 * m (n + 1) - q * m n)
    (h2 : m (n + 3) = 2 * m (n + 2) - q * m (n + 1))
    (h3 : m (n + 4) = 2 * m (n + 3) - q * m (n + 2)) :
    hankel3 m n = 0 := by
  rw [hankel3_apply, h1, h2, h3]
  grind

/-! ## Initial determinants of the grid -/

/-- Initial `2 x 2` determinant from a general initial state `(a, b)`: `s * (r *
a * a - s * b * b)`.  The sign is decided by the competition between the
shunt-conductance channel `r * a * a` and the series-resistance
channel `s * b * b`. -/
theorem hankel2_momentsFrom_zero (r s a b : Rat) :
    hankel2 (momentsFrom r s a b) 0
      = s * (r * (a * a) - s * (b * b)) := by
  rw [hankel2_apply]
  have h0 : momentsFrom r s a b 0 = a := momentsFrom_zero r s a b
  have h1 : momentsFrom r s a b 1 = a + s * b := by
    have hs := momentsFrom_succ r s a b 0
    rw [momentsFrom_zero, currentFrom_zero] at hs
    grind
  have h2 : momentsFrom r s a b 2
      = a + 2 * (s * b) + (r * s) * a := by
    have hs := momentsFrom_succ r s a b 1
    have hc := currentFrom_succ r s a b 0
    rw [momentsFrom_zero, currentFrom_zero] at hc
    rw [h1] at hs
    grind
  rw [h0, h1, h2]
  grind

/-- Initial `2 x 2` determinant of the unit grid is exactly `r * s`, the product
of normalized shunt conductance and normalized series resistance;
the product is dimensionless. -/
theorem hankel2_moments_zero (r s : Rat) :
    hankel2 (moments r s) 0 = r * s := by
  have h := hankel2_momentsFrom_zero r s 1 0
  rw [show hankel2 (moments r s) 0
      = hankel2 (momentsFrom r s 1 0) 0 from rfl, h]
  grind

/-- Main result 2.  Evolution law for the grid's Hankel determinant: adding one
row multiplies the `2 x 2` determinant by exactly `1 - r * s`.  The
determinant is therefore a dynamical quantity with a proved per-row
multiplier, decaying, persisting, or alternating according to the regime of
`r * s`. -/
theorem hankel2_evolution (r s a b : Rat) (n : Nat) :
    hankel2 (momentsFrom r s a b) (n + 1)
      = (1 - r * s) * hankel2 (momentsFrom r s a b) n := by
  have h2 := moment_recurrence r s a b (n + 1)
  have e1 : n + 1 + 2 = n + 3 := by grind
  have e2 : n + 1 + 1 = n + 2 := by grind
  rw [e1, e2] at h2
  exact hankel2_evolution_step (moment_recurrence r s a b n) h2

/-- Evolution law for the unit grid. -/
theorem hankel2_moments_evolution (r s : Rat) (n : Nat) :
    hankel2 (moments r s) (n + 1)
      = (1 - r * s) * hankel2 (moments r s) n :=
  hankel2_evolution r s 1 0 n

/-- Main result 3.  Closed form of the grid's `2 x 2` Hankel determinant at
every row offset: `s * (r * a * a - s * b * b) * (1 - r * s) ^ n` from
initial state `(a, b)`, and in particular `(r * s) * (1 - r * s) ^ n` for
the unit grid, stated here in the general form with the unit case as the
second component.  Proved by induction on rows through the evolution law. -/
theorem hankel2_formula (r s a b : Rat) (n : Nat) :
    hankel2 (momentsFrom r s a b) n
        = s * (r * (a * a) - s * (b * b)) * (1 - r * s) ^ n
      ∧ hankel2 (moments r s) n
        = (r * s) * (1 - r * s) ^ n := by
  constructor
  · have h := hankel2_closed_form_of_recurrence
      (m := momentsFrom r s a b) (q := 1 - r * s)
      (fun k => moment_recurrence r s a b k) n
    rw [hankel2_momentsFrom_zero] at h
    grind
  · have h := hankel2_closed_form_of_recurrence
      (m := moments r s) (q := 1 - r * s)
      (fun k => moments_recurrence r s k) n
    rw [hankel2_moments_zero] at h
    exact h

/-- Unit-grid closed form, extracted for direct use. -/
theorem hankel2_moments_formula (r s : Rat) (n : Nat) :
    hankel2 (moments r s) n = (r * s) * (1 - r * s) ^ n :=
  (hankel2_formula r s 1 0 n).2

/-- Main result 4.  The `3 x 3` Hankel determinant of the generated moment
sequence vanishes at every offset and for every initial state: two boundary
channels cannot fill a three-dimensional Hankel block.  Zero is attained by
every grid in the model, and any measured nonzero `3 x 3` determinant
falsifies the two-channel model outright. -/
theorem hankel3_eq_zero (r s a b : Rat) (n : Nat) :
    hankel3 (momentsFrom r s a b) n = 0
      ∧ hankel3 (moments r s) n = 0 := by
  constructor
  · have h2 := moment_recurrence r s a b (n + 1)
    have h3 := moment_recurrence r s a b (n + 2)
    have e1 : n + 1 + 2 = n + 3 := by grind
    have e2 : n + 1 + 1 = n + 2 := by grind
    have e3 : n + 2 + 2 = n + 4 := by grind
    have e4 : n + 2 + 1 = n + 3 := by grind
    rw [e1, e2] at h2
    rw [e3, e4] at h3
    exact hankel3_eq_zero_of_recurrence
      (moment_recurrence r s a b n) h2 h3
  · have h2 := moments_recurrence r s (n + 1)
    have h3 := moments_recurrence r s (n + 2)
    have e1 : n + 1 + 2 = n + 3 := by grind
    have e2 : n + 1 + 1 = n + 2 := by grind
    have e3 : n + 2 + 2 = n + 4 := by grind
    have e4 : n + 2 + 1 = n + 3 := by grind
    rw [e1, e2] at h2
    rw [e3, e4] at h3
    exact hankel3_eq_zero_of_recurrence
      (moments_recurrence r s n) h2 h3

/-! ## Sign classification -/

/-- Main result 5.  Positivity in the nonnegative normalized regime: if `0 < r * s < 1` then
the unit grid's `2 x 2` Hankel determinant is strictly positive at every row
offset. The positive regime is attained and persists under adding rows; it
is not a boundary limit. -/
theorem hankel2_pos_of_physical {r s : Rat}
    (hpos : 0 < r * s) (hlt : r * s < 1) (n : Nat) :
    0 < hankel2 (moments r s) n := by
  rw [hankel2_moments_formula]
  exact Rat.mul_pos hpos (pow_pos (by grind) n)

/-- Nonnegativity in the closed nonnegative normalized regime `0 ≤ r * s ≤ 1`, including both
endpoints. -/
theorem hankel2_nonneg_of_physical {r s : Rat}
    (h0 : 0 ≤ r * s) (h1 : r * s ≤ 1) (n : Nat) :
    0 ≤ hankel2 (moments r s) n := by
  rw [hankel2_moments_formula]
  exact Rat.mul_nonneg h0 (pow_nonneg (by grind) n)

/-- Main result 6.  Complete vanishing classification: the unit grid's
determinant at offset `n` is zero exactly when `r = 0`, or `s = 0`, or the
grid sits at the critical product `r * s = 1` with at least one row of
evolution.  No other parameter choice attains zero. -/
theorem hankel2_eq_zero_iff (r s : Rat) (n : Nat) :
    hankel2 (moments r s) n = 0
      ↔ r = 0 ∨ s = 0 ∨ (r * s = 1 ∧ n ≠ 0) := by
  rw [hankel2_moments_formula]
  constructor
  · intro h
    rcases mul_eq_zero_iff.mp h with h1 | h2
    · rcases mul_eq_zero_iff.mp h1 with hr | hs
      · exact Or.inl hr
      · exact Or.inr (Or.inl hs)
    · have h3 := pow_eq_zero_iff.mp h2
      right
      right
      constructor <;> grind
  · intro h
    rcases h with rfl | rfl | ⟨hrs, hn⟩
    · grind
    · grind
    · have h1 : (1 - r * s : Rat) = 0 := by grind
      rw [h1]
      have h2 : (0 : Rat) ^ n = 0 :=
        pow_eq_zero_iff.mpr ⟨rfl, hn⟩
      rw [h2]
      grind

/-- At the critical product `r * s = 1` the initial determinant is exactly `1`
and every later determinant is exactly `0`: criticality is attained in one
row. -/
theorem hankel2_critical {r s : Rat} (h : r * s = 1)
    (n : Nat) :
    hankel2 (moments r s) 0 = 1
      ∧ hankel2 (moments r s) (n + 1) = 0 := by
  constructor
  · rw [hankel2_moments_zero]
    exact h
  · rw [hankel2_moments_formula, h]
    have h1 : ((1 : Rat) - 1) ^ (n + 1) = 0 := by
      have h2 : (1 : Rat) - 1 = 0 := by grind
      rw [h2]
      exact pow_eq_zero_iff.mpr ⟨rfl, by grind⟩
    rw [h1]
    grind

/-- With normalized shunt conductance zero the current ratio never starts: it is zero at every
row. -/
theorem current_eq_zero_of_r_eq_zero (s : Rat) :
    ∀ n : Nat, current 0 s n = 0
  | 0 => current_zero 0 s
  | n + 1 => by
      have ih := current_eq_zero_of_r_eq_zero s n
      have hs := current_succ_unit 0 s n
      grind

/-- With no coupling (`r = 0` or `s = 0`) the moment sequence is constant `1`
and every determinant vanishes: the degenerate grid is an attained endpoint
of the model. -/
theorem moments_const_of_no_coupling {r s : Rat}
    (h : r = 0 ∨ s = 0) (n : Nat) :
    moments r s n = 1 ∧ hankel2 (moments r s) n = 0 := by
  constructor
  · induction n with
    | zero => exact moments_zero r s
    | succ k ih =>
        have hstep := moments_succ_unit r s k
        rcases h with rfl | rfl
        · rw [hstep, ih, current_eq_zero_of_r_eq_zero s k]
          grind
        · rw [hstep, ih]
          grind
  · exact (hankel2_eq_zero_iff r s n).mpr
      (by rcases h with hr | hs
          · exact Or.inl hr
          · exact Or.inr (Or.inl hs))

/-- Negative regime: if `r * s < 0` (signed extension of the model, one channel
reversed) the determinant is strictly negative at every offset.  Together
with the physical and critical cases this exhausts the sign regimes of the
unit grid below the alternating range. -/
theorem hankel2_neg_of_negative_product {r s : Rat}
    (h : r * s < 0) (n : Nat) :
    hankel2 (moments r s) n < 0 := by
  rw [hankel2_moments_formula]
  have hpow : 0 < (1 - r * s) ^ n := pow_pos (by grind) n
  have hprod := Rat.mul_pos (show (0 : Rat) < -(r * s) by grind)
    hpow
  grind

/-- Alternating regime: if `r * s > 1` the determinant is strictly positive at
even offsets and strictly negative at odd offsets.  The sign flip per added
row is exact, with no exceptional offset. -/
theorem hankel2_alternating {r s : Rat} (h : 1 < r * s)
    (k : Nat) :
    0 < hankel2 (moments r s) (2 * k)
      ∧ hankel2 (moments r s) (2 * k + 1) < 0 := by
  constructor
  · rw [hankel2_moments_formula]
    have hbase : (1 - r * s : Rat) ≠ 0 := by grind
    exact Rat.mul_pos (by grind) (pow_two_mul_pos hbase k)
  · rw [hankel2_moments_formula]
    have hpow : (1 - r * s) ^ (2 * k + 1) < 0 :=
      pow_two_mul_add_one_sign (by grind) k
    have hprod := Rat.mul_pos (show (0 : Rat) < r * s by grind)
      (show (0 : Rat) < -((1 - r * s) ^ (2 * k + 1)) by grind)
    grind

/-! ## Decay, bounds, and comparison across rows -/

/-- In the closed nonnegative normalized regime the determinant is antitone in grid size: each
added row shrinks it (or keeps it), by the evolution factor in `[0, 1]`. -/
theorem hankel2_antitone_of_physical {r s : Rat}
    (h0 : 0 ≤ r * s) (h1 : r * s ≤ 1) (n : Nat) :
    hankel2 (moments r s) (n + 1)
      ≤ hankel2 (moments r s) n := by
  rw [hankel2_moments_evolution]
  have hnn := hankel2_nonneg_of_physical h0 h1 n
  have hle : (1 - r * s : Rat) ≤ 1 := by grind
  have h := Rat.mul_le_mul_of_nonneg_right hle hnn
  grind

/-- Two-sided bound in the closed nonnegative normalized regime: the determinant lies between
`0` and its initial value `r * s` at every offset. -/
theorem hankel2_le_initial_of_physical {r s : Rat}
    (h0 : 0 ≤ r * s) (h1 : r * s ≤ 1) (n : Nat) :
    0 ≤ hankel2 (moments r s) n
      ∧ hankel2 (moments r s) n ≤ r * s := by
  refine ⟨hankel2_nonneg_of_physical h0 h1 n, ?_⟩
  rw [hankel2_moments_formula]
  have hpow : (1 - r * s) ^ n ≤ 1 :=
    pow_le_one (by grind) (by grind) n
  have h := Rat.mul_le_mul_of_nonneg_left hpow h0
  grind

/-- Strict decay in the open nonnegative normalized regime: for `0 < r * s < 1` each added row
strictly shrinks the positive determinant. -/
theorem hankel2_strict_decay {r s : Rat}
    (hpos : 0 < r * s) (hlt : r * s < 1) (n : Nat) :
    hankel2 (moments r s) (n + 1)
      < hankel2 (moments r s) n := by
  rw [hankel2_moments_evolution]
  have hdet := hankel2_pos_of_physical hpos hlt n
  have hlt1 : (1 - r * s : Rat) < 1 := by grind
  have h := Rat.mul_lt_mul_of_pos_right hlt1 hdet
  grind

/-- Ratio form of the evolution law, cross-multiplied to stay inside `Rat`:
consecutive determinants satisfy `det (n+1) * 1 = (1 - r * s) * det n` with
the factor independent of the offset, so the decay rate identifies the
product `r * s` whenever the determinant is nonzero. -/
theorem hankel2_ratio_identifies_product {r s : Rat}
    {n : Nat} (hne : hankel2 (moments r s) n ≠ 0) :
    hankel2 (moments r s) (n + 1)
        = (1 - r * s) * hankel2 (moments r s) n
      ∧ ∀ c : Rat,
        hankel2 (moments r s) (n + 1)
            = c * hankel2 (moments r s) n
          → c = 1 - r * s := by
  refine ⟨hankel2_moments_evolution r s n, ?_⟩
  intro c hc
  have hev := hankel2_moments_evolution r s n
  rw [hc] at hev
  have hcomm : hankel2 (moments r s) n * c
      = hankel2 (moments r s) n * (1 - r * s) := by
    grind
  exact mul_cancel_left hne hcomm

/-- Determinant of a shifted window: the determinant at offset `n + k` is the
determinant at offset `n` times the evolution factor to the `k`, so windows
deep inside a large grid are determined by shallow ones. -/
theorem hankel2_shift_formula (r s : Rat) (n k : Nat) :
    hankel2 (moments r s) (n + k)
      = hankel2 (moments r s) n * (1 - r * s) ^ k := by
  rw [hankel2_moments_formula, hankel2_moments_formula]
  induction k with
  | zero => grind
  | succ k ih =>
      have hpow1 : (1 - r * s) ^ (n + (k + 1))
          = (1 - r * s) ^ (n + k) * (1 - r * s) := by
        have he : n + (k + 1) = (n + k) + 1 := by grind
        rw [he]
        grind
      have hpow2 : (1 - r * s) ^ (k + 1)
          = (1 - r * s) ^ k * (1 - r * s) := by grind
      rw [hpow1, hpow2]
      grind

/-- General-initial-state sign criterion: the initial determinant is positive
exactly when the displayed signed combination is positive, `s * (r * a * a - s * b * b) >
0`, and this sign then evolves by the same factor as the unit grid. -/
theorem hankel2From_sign_evolution (r s a b : Rat)
    (n : Nat) :
    hankel2 (momentsFrom r s a b) n
      = hankel2 (momentsFrom r s a b) 0 * (1 - r * s) ^ n := by
  rw [(hankel2_formula r s a b n).1, hankel2_momentsFrom_zero]

/-- A general initial state on the balance curve `r * a * a = s * b * b` attains
zero determinant at every offset, even with both channels active: zero is
not confined to the degenerate parameter axes. -/
theorem hankel2From_zero_of_balance {r s a b : Rat}
    (h : r * (a * a) = s * (b * b)) (n : Nat) :
    hankel2 (momentsFrom r s a b) n = 0 := by
  rw [(hankel2_formula r s a b n).1]
  grind

/-- Explicit balanced state attaining zero with nonzero parameters: `r = s = 1`,
`a = b = 1`. -/
theorem hankel2From_balance_example (n : Nat) :
    hankel2 (momentsFrom 1 1 1 1) n = 0 :=
  hankel2From_zero_of_balance (by grind) n

/-- Explicit current-ratio-dominated state attaining a negative initial determinant with
positive parameters: `r = s = 1`, `a = 0`, `b = 1` gives initial determinant
`-1`.  Negative determinants therefore occur inside the nonnegative normalized parameter
quadrant once the initial state is allowed to vary, a regime the unit grid
does not see. -/
theorem hankel2From_negative_example :
    hankel2 (momentsFrom 1 1 0 1) 0 = -1 := by
  rw [hankel2_momentsFrom_zero]
  grind

/-- Explicit voltage-ratio-dominated state attaining a positive initial determinant
larger than the unit grid's: `r = s = 1`, `a = 2`, `b = 0` gives `4`. -/
theorem hankel2From_positive_example :
    hankel2 (momentsFrom 1 1 2 0) 0 = 4 := by
  rw [hankel2_momentsFrom_zero]
  grind

end

end LeanPool.TriangularHankelCompanion
