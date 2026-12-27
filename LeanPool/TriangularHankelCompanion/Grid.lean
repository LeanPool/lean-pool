/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Basic

/-! # Two-state rational transfer

At each step the map sends `(x, y)` to `(x + s*y, r*x + y)`.
The names `gridState` and `current` refer to the iterated pair and its second
coordinate. The parameters `r` and `s` are rational coupling coefficients.
The first coordinate is the moment sequence. Both coordinates obey the
same second-order recurrence.

The integer counters in the final section sum successive row lengths
and successive odd integers independently of the transfer. -/

namespace LeanPool.TriangularHankelCompanion

public section

/-! ## The row transfer and the generated state -/

/-- One transfer row: first coupling `r`, second coupling `s`, acting on the
boundary state `(first coordinate, second coordinate)`. -/
@[expose] def rowStep (r s : Rat) (p : Rat × Rat) : Rat × Rat :=
  (p.1 + s * p.2, r * p.1 + p.2)

/-- Boundary state of the rational transfer after `n` rows, from a general initial
state `(a, b)`.  Rows are added inductively; this recursion is the specified
model. -/
@[expose] def gridStateFrom (r s a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b)
  | n + 1 => rowStep r s (gridStateFrom r s a b n)

/-- Boundary state from the unit initial state `(1, 0)`: unit first coordinate,
no initial second coordinate. -/
@[expose] def gridState (r s : Rat) (n : Nat) : Rat × Rat :=
  gridStateFrom r s 1 0 n

/-- Moment sequence of the transfer: first coordinate after `n` rows, from initial
state `(a, b)`. -/
@[expose] def momentsFrom (r s a b : Rat) (n : Nat) : Rat :=
  (gridStateFrom r s a b n).1

/-- Second coordinate after `n` rows, from `(a, b)`. -/
@[expose] def currentFrom (r s a b : Rat) (n : Nat) : Rat :=
  (gridStateFrom r s a b n).2

/-- Moment sequence of the transfer from `(1, 0)`.  This is the sequence whose
Hankel determinants the companion studies. -/
@[expose] def moments (r s : Rat) (n : Nat) : Rat :=
  momentsFrom r s 1 0 n

/-- Current sequence of the transfer from `(1, 0)`. -/
@[expose] def current (r s : Rat) (n : Nat) : Rat :=
  currentFrom r s 1 0 n

/-- Voltage step: taking a step adds `s` times the second coordinate to the first coordinate.
-/
theorem momentsFrom_succ (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 1)
      = momentsFrom r s a b n + s * currentFrom r s a b n := by
  grind [momentsFrom, currentFrom, gridStateFrom, rowStep]

/-- Current step: taking a step adds `r` times the first coordinate to the second coordinate.
-/
theorem currentFrom_succ (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 1)
      = r * momentsFrom r s a b n + currentFrom r s a b n := by
  grind [momentsFrom, currentFrom, gridStateFrom, rowStep]

/-- Initial moment is the initial first coordinate. -/
theorem momentsFrom_zero (r s a b : Rat) :
    momentsFrom r s a b 0 = a := by
  grind [momentsFrom, gridStateFrom]

/-- Initial second coordinate is the initial second coordinate. -/
theorem currentFrom_zero (r s a b : Rat) :
    currentFrom r s a b 0 = b := by
  grind [currentFrom, gridStateFrom]

/-- First moment of the transfer from `(1, 0)` is `1`: one row with no initial second
coordinate does not move the first coordinate. -/
theorem moments_one (r s : Rat) : moments r s 1 = 1 := by
  grind [moments, momentsFrom, gridStateFrom, rowStep]

/-- Zeroth moment of the transfer from `(1, 0)` is `1`. -/
theorem moments_zero (r s : Rat) : moments r s 0 = 1 := by
  grind [moments, momentsFrom, gridStateFrom]

/-- First second coordinate of the transfer from `(1, 0)` is the first coupling `r` itself. -/
theorem current_one (r s : Rat) : current r s 1 = r := by
  grind [current, currentFrom, gridStateFrom, rowStep]

/-- Zeroth second coordinate of the transfer from `(1, 0)` is `0`. -/
theorem current_zero (r s : Rat) : current r s 0 = 0 := by
  grind [current, currentFrom, gridStateFrom]

/-- Second moment: `1 + r * s`.  The product `r * s` is the only combination of
the two parameters the moment sequence ever sees, a first hint of non-
identifiability. -/
theorem moments_two (r s : Rat) :
    moments r s 2 = 1 + r * s := by
  grind [moments, momentsFrom, gridStateFrom, rowStep]

/-- Third moment: `1 + 3 * (r * s)`. -/
theorem moments_three (r s : Rat) :
    moments r s 3 = 1 + 3 * (r * s) := by
  grind [moments, momentsFrom, gridStateFrom, rowStep]

/-- Second second coordinate: `2 * r`. -/
theorem current_two (r s : Rat) : current r s 2 = 2 * r := by
  grind [current, currentFrom, gridStateFrom, rowStep]

/-- Third second coordinate: `3 * r + r * (r * s)`. Unlike the moments, the second coordinate
sees `r` separately from the product, which is what makes swapped parameter pairs different
parameter pairs with the same moments. -/
theorem current_three (r s : Rat) :
    current r s 3 = 3 * r + r * (r * s) := by
  grind [current, currentFrom, gridStateFrom, rowStep]

/-- Fourth moment: `1 + 6 * (r * s) + (r * s) * (r * s)`. The coefficients are
triangular numbers. -/
theorem moments_four (r s : Rat) :
    moments r s 4
      = 1 + 6 * (r * s) + (r * s) * (r * s) := by
  have hstep := momentsFrom_succ r s 1 0 3
  have h3 := moments_three r s
  have hc3 := current_three r s
  grind [moments, current]

/-- Fifth moment, with the next triangular coefficient. -/
theorem moments_five (r s : Rat) :
    moments r s 5
      = 1 + 10 * (r * s) + 5 * ((r * s) * (r * s)) := by
  have hstep := momentsFrom_succ r s 1 0 4
  have hcstep := currentFrom_succ r s 1 0 3
  have h4 := moments_four r s
  have h3 := moments_three r s
  have hc3 := current_three r s
  grind [moments, current]

/-! ## The moment recurrence -/

/-- Main result 1.  The generated moment sequence obeys the two-step recurrence
`m (n+2) = 2 * m (n+1) - (1 - r * s) * m n` at every row offset.  This is
the evolution law of the transfer: the whole Hankel theory below is read off
from it, and it is proved from the row transfer, not assumed. -/
theorem moment_recurrence (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 2)
      = 2 * momentsFrom r s a b (n + 1)
        - (1 - r * s) * momentsFrom r s a b n := by
  have h1 := momentsFrom_succ r s a b (n + 1)
  have h2 := currentFrom_succ r s a b n
  have h3 := momentsFrom_succ r s a b n
  grind

/-- The unit-transfer moment recurrence, the form used by the Hankel evolution law. -/
theorem moments_recurrence (r s : Rat) (n : Nat) :
    moments r s (n + 2)
      = 2 * moments r s (n + 1)
        - (1 - r * s) * moments r s n :=
  moment_recurrence r s 1 0 n

/-- The second coordinate sequence obeys the same two-step recurrence; both boundary
channels share the transfer's characteristic factor `1 - r * s`. -/
theorem current_recurrence (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 2)
      = 2 * currentFrom r s a b (n + 1)
        - (1 - r * s) * currentFrom r s a b n := by
  have h1 := currentFrom_succ r s a b (n + 1)
  have h2 := momentsFrom_succ r s a b n
  have h3 := currentFrom_succ r s a b n
  grind

/-- Increment of the moment sequence: each row adds `s` times the second coordinate. -/
theorem momentsFrom_increment (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 1) - momentsFrom r s a b n
      = s * currentFrom r s a b n := by
  have h := momentsFrom_succ r s a b n
  grind

/-- Increment of the second coordinate sequence: each row adds `r` times the first coordinate.
-/
theorem currentFrom_increment (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 1) - currentFrom r s a b n
      = r * momentsFrom r s a b n := by
  have h := currentFrom_succ r s a b n
  grind

/-- Second difference of the moments is `r * s` times the moment itself: the
sequence is convex exactly in the regime `r * s ≥ 0`, with curvature
proportional to its own height. -/
theorem momentsFrom_second_difference (r s a b : Rat)
    (n : Nat) :
    momentsFrom r s a b (n + 2)
        - 2 * momentsFrom r s a b (n + 1)
        + momentsFrom r s a b n
      = (r * s) * momentsFrom r s a b n := by
  have h := moment_recurrence r s a b n
  grind

/-- Unit-transfer first coordinate step, in `moments`/`current` form. -/
theorem moments_succ_unit (r s : Rat) (n : Nat) :
    moments r s (n + 1) = moments r s n + s * current r s n :=
  momentsFrom_succ r s 1 0 n

/-- Unit-transfer second coordinate step, in `moments`/`current` form. -/
theorem current_succ_unit (r s : Rat) (n : Nat) :
    current r s (n + 1) = r * moments r s n + current r s n :=
  currentFrom_succ r s 1 0 n

/-- Unit-transfer moment increment. -/
theorem moments_increment_unit (r s : Rat) (n : Nat) :
    moments r s (n + 1) - moments r s n = s * current r s n :=
  momentsFrom_increment r s 1 0 n

/-- Unit-transfer second difference. -/
theorem moments_second_difference_unit (r s : Rat) (n : Nat) :
    moments r s (n + 2) - 2 * moments r s (n + 1)
        + moments r s n
      = (r * s) * moments r s n :=
  momentsFrom_second_difference r s 1 0 n

/-- Shifting the state window by one row is the same transfer with the transferred
initial state; larger parameter pairs contain smaller parameter pairs' windows as general-
initial-state parameter pairs. -/
theorem gridStateFrom_shift_one (r s a b : Rat) :
    ∀ n : Nat, gridStateFrom r s a b (n + 1)
      = gridStateFrom r s (a + s * b) (r * a + b) n
  | 0 => by
      grind [gridStateFrom, rowStep]
  | n + 1 => by
      have ih := gridStateFrom_shift_one r s a b n
      show rowStep r s (gridStateFrom r s a b (n + 1))
          = rowStep r s
            (gridStateFrom r s (a + s * b) (r * a + b) n)
      rw [ih]

/-- Shifting the moment window by one row is the same transfer with the transferred
initial state. -/
theorem momentsFrom_shift_one (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 1)
      = momentsFrom r s (a + s * b) (r * a + b) n := by
  unfold momentsFrom
  rw [gridStateFrom_shift_one]

/-- Shifting the second coordinate window by one row, companion to
`momentsFrom_shift_one`. -/
theorem currentFrom_shift_one (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 1)
      = currentFrom r s (a + s * b) (r * a + b) n := by
  unfold currentFrom
  rw [gridStateFrom_shift_one]

/-! ## Positivity and monotonicity in the step index -/

/-- In the specified parameter range `r, s ≥ 0` with nonnegative initial state, every
boundary state stays nonnegative: no row can create a negative first coordinate or
second coordinate. -/
theorem stateFrom_nonneg {r s a b : Rat}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : Nat, 0 ≤ momentsFrom r s a b n
      ∧ 0 ≤ currentFrom r s a b n
  | 0 => ⟨ha, hb⟩
  | n + 1 => by
      have ih := stateFrom_nonneg hr hs ha hb n
      have h1 := momentsFrom_succ r s a b n
      have h2 := currentFrom_succ r s a b n
      have h3 : 0 ≤ s * currentFrom r s a b n :=
        Rat.mul_nonneg hs ih.2
      have h4 : 0 ≤ r * momentsFrom r s a b n :=
        Rat.mul_nonneg hr ih.1
      constructor <;> grind

/-- Unit-transfer moments are nonnegative in the specified parameter range. -/
theorem moments_nonneg {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (n : Nat) : 0 ≤ moments r s n :=
  (stateFrom_nonneg hr hs (by grind) (by grind) n).1

/-- Unit-transfer second coordinates are nonnegative in the specified parameter range. -/
theorem current_nonneg {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (n : Nat) : 0 ≤ current r s n :=
  (stateFrom_nonneg hr hs (by grind) (by grind) n).2

/-- Main result 9.  In the specified parameter range the moment sequence is monotone in
step index: taking a step never lowers the first coordinate, and the exact
increment is `s` times the second coordinate.  Attainment is included: the increment
at the first row is exactly zero, so flat growth is attained, not merely
approached. -/
theorem moments_monotone_in_size {r s : Rat}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (n : Nat) :
    moments r s n ≤ moments r s (n + 1)
      ∧ moments r s (n + 1) - moments r s n
        = s * current r s n
      ∧ moments r s 1 - moments r s 0 = 0 := by
  have hinc := moments_increment_unit r s n
  have hcur : 0 ≤ current r s n := current_nonneg hr hs n
  have hprod : 0 ≤ s * current r s n :=
    Rat.mul_nonneg hs hcur
  have hflat : moments r s 1 - moments r s 0 = 0 := by
    rw [moments_one, moments_zero]
    grind
  refine ⟨by grind, hinc, hflat⟩

/-- Moments of the transfer from `(1, 0)` are at least `1` in the specified parameter range, by
monotonicity from the initial row. -/
theorem moments_ge_one {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : ∀ n : Nat, 1 ≤ moments r s n
  | 0 => by rw [moments_zero]; grind
  | n + 1 => by
      have ih := moments_ge_one hr hs n
      have hmono := (moments_monotone_in_size hr hs n).1
      grind

/-- Second coordinates grow at least linearly in the specified parameter range: after `n` rows
the second coordinate is at least `n * r`, since each row adds `r` times a first coordinate of
at least one. The bound is attained at `n = 1`. -/
theorem current_ge_linear {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : ∀ n : Nat, (n : Rat) * r ≤ current r s n
  | 0 => by
      rw [current_zero]
      grind
  | n + 1 => by
      have ih := current_ge_linear hr hs n
      have hstep := current_succ_unit r s n
      have hm := moments_ge_one hr hs n
      have hprod : r * 1 ≤ r * moments r s n :=
        Rat.mul_le_mul_of_nonneg_left hm hr
      have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
        grind
      rw [hcast]
      grind

/-- Increments of the moment sequence are themselves monotone in the nonnegative quadrant: the
sequence is convex and its growth accelerates row by row. -/
theorem moments_increment_monotone {r s : Rat}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (n : Nat) :
    moments r s (n + 1) - moments r s n
      ≤ moments r s (n + 2) - moments r s (n + 1) := by
  have h := moments_second_difference_unit r s n
  have hm := moments_nonneg hr hs n
  have hrs : 0 ≤ r * s := Rat.mul_nonneg hr hs
  have hprod : 0 ≤ (r * s) * moments r s n :=
    Rat.mul_nonneg hrs hm
  grind

/-- Strict growth after the second row in the positive parameter range `r, s >
0`: from row two on, each step strictly raises the first coordinate. -/
theorem moments_strict_growth {r s : Rat} (hr : 0 < r)
    (hs : 0 < s) (n : Nat) :
    moments r s (n + 1) < moments r s (n + 2) := by
  have hinc := moments_increment_unit r s (n + 1)
  have hcur : (0 : Rat) < current r s (n + 1) := by
    have hge := current_ge_linear (r := r) (s := s)
      (Rat.le_of_lt hr) (Rat.le_of_lt hs) (n + 1)
    have hcast : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := by
      induction n with
      | zero => grind
      | succ k ih =>
          have hc : ((k + 1 + 1 : Nat) : Rat)
              = ((k + 1 : Nat) : Rat) + 1 := by grind
          rw [hc]
          grind
    have hprod : (1 : Rat) * r ≤ ((n + 1 : Nat) : Rat) * r :=
      Rat.mul_le_mul_of_nonneg_right hcast (by grind)
    grind
  have hprod : 0 < s * current r s (n + 1) :=
    Rat.mul_pos hs hcur
  grind

/-! ## Triangular and square sums -/

/-- Sum of row lengths through `n`, with increment `k + 1` at step `k + 1`. -/
@[expose] def nodes : Nat → Nat
  | 0 => 0
  | n + 1 => nodes n + (n + 1)

/-- Sum of the first `n` positive odd integers. -/
@[expose] def edges : Nat → Nat
  | 0 => 0
  | n + 1 => edges n + (2 * n + 1)

/-- Row-length sum at small sizes, by computation. -/
theorem nodes_small :
    nodes 0 = 0 ∧ nodes 1 = 1 ∧ nodes 2 = 3 ∧ nodes 3 = 6
      ∧ nodes 4 = 10 := by
  decide

/-- Odd-integer sum at small sizes, by computation. -/
theorem edges_small :
    edges 0 = 0 ∧ edges 1 = 1 ∧ edges 2 = 4 ∧ edges 3 = 9
      ∧ edges 4 = 16 := by
  decide

/-- Closed form for the row-length sum, in doubled form to stay inside `Nat`: `2 *
nodes n = n * (n + 1)`, the triangular numbers. -/
theorem nodes_closed_form : ∀ n : Nat,
    2 * nodes n = n * (n + 1)
  | 0 => by decide
  | n + 1 => by
      have ih := nodes_closed_form n
      unfold nodes
      grind

/-- Closed form for the odd-integer sum: `edges n = n * n`, a perfect square at every
step index. -/
theorem edges_closed_form : ∀ n : Nat, edges n = n * n
  | 0 => by decide
  | n + 1 => by
      have ih := edges_closed_form n
      unfold edges
      grind

/-- Main result 12.  Triangular and square sum formulas: doubled row-length sum
is `n * (n + 1)`, odd-integer sum is `n * n`, both counts strictly grow with each
step past the first, and the square sum dominates the triangular sum from two rows on. -/
theorem triangular_counts (n : Nat) :
    2 * nodes n = n * (n + 1)
      ∧ edges n = n * n
      ∧ nodes n < nodes (n + 1)
      ∧ edges n < edges (n + 1)
      ∧ (2 ≤ n → nodes n ≤ edges n) := by
  refine ⟨nodes_closed_form n, edges_closed_form n, ?_, ?_, ?_⟩
  · have h : nodes (n + 1) = nodes n + (n + 1) := by
      grind [nodes]
    omega
  · have h : edges (n + 1) = edges n + (2 * n + 1) := by
      grind [edges]
    omega
  · intro _hn
    have h1 := nodes_closed_form n
    have h2 := edges_closed_form n
    have h3 : n * (n + 1) = n * n + n := by grind
    have h4 : n ≤ n * n := by
      cases n with
      | zero => decide
      | succ k =>
          have h5 : (k + 1) * 1 ≤ (k + 1) * (k + 1) :=
            Nat.mul_le_mul_left (k + 1) (by grind)
          grind
    omega

/-- Row-length sum is monotone in step index. -/
theorem nodes_monotone {m n : Nat} (h : m ≤ n) :
    nodes m ≤ nodes n := by
  have h1 := nodes_closed_form m
  have h2 := nodes_closed_form n
  have h3 : m * (m + 1) ≤ n * (n + 1) := by
    apply Nat.mul_le_mul h
    grind
  grind

/-- Odd-integer sum is monotone in step index. -/
theorem edges_monotone {m n : Nat} (h : m ≤ n) :
    edges m ≤ edges n := by
  rw [edges_closed_form, edges_closed_form]
  exact Nat.mul_le_mul h h

/-- Each step adds exactly `n + 1`; the row increment is the row
length of the summation index. -/
theorem nodes_increment (n : Nat) :
    nodes (n + 1) = nodes n + (n + 1) := by
  grind [nodes]

/-- Each step adds exactly `2 * n + 1` to the odd-integer sum. -/
theorem edges_increment (n : Nat) :
    edges (n + 1) = edges n + (2 * n + 1) := by
  grind [edges]

/-- The row-length sum eventually dominates any fixed linear bound: triangular
growth is genuinely quadratic. -/
theorem nodes_quadratic_lower (n : Nat) :
    n * n ≤ 2 * nodes n := by
  have h := nodes_closed_form n
  grind

/-- The ratio of the two sums is bounded: `edges n ≤ 2 * nodes n` for every `n`. -/
theorem edges_le_two_nodes (n : Nat) :
    edges n ≤ 2 * nodes n := by
  have h1 := nodes_closed_form n
  have h2 := edges_closed_form n
  have h3 : n * (n + 1) = n * n + n := by grind
  omega

end

end LeanPool.TriangularHankelCompanion
