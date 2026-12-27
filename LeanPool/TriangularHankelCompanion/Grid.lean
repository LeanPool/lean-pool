/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Basic

/-! # The specified triangular grid, built row by row

Original finite-core companion by Joe Bolle with Kai (AI assistant),
directed by Joe Bolle, licensed Apache-2.0. Companion to the original
proposal by Fierthraix (LeanPool issue #1543; Fierthraix/triangular-
resistor-hankel, OpenAI Codex for Fierthraix): no code copied, the original
Hankel determinant theorem for triangular resistor grids is not reproved or
claimed, and Fierthraix is credited as original proposer.  Joe Bolle and Kai
author this companion only.

The specified model: a triangular grid with `n` rows is built inductively,
one row at a time.  The boundary state is a pair `(voltage, current)`.
Adding one row with series resistance `r` and shunt conductance `s` applies
the transfer `(x, y) |-> (x + s * y, r * x + y)`: the new row drops `s * y`
of voltage across its shunt path and draws `r * x` of extra current through
its series path. The moment sequence of the grid is the voltage coordinate
after `n` rows, starting from the unit boundary state `(1, 0)`; a general
initial state `(a, b)` is also allowed, since shifting the moment window of
a larger grid produces exactly such a state.  Node and edge counts of the
triangular array are defined by the same row induction.  Every statement
below is about this generated sequence and is proved by induction on the row
count. -/

namespace LeanPool.TriangularHankelCompanion

public section

/-! ## The row transfer and the generated state -/

/-- One grid row: series resistance `r`, shunt conductance `s`, acting on the
boundary state `(voltage, current)`. -/
@[expose] def rowStep (r s : Rat) (p : Rat × Rat) : Rat × Rat :=
  (p.1 + s * p.2, r * p.1 + p.2)

/-- Boundary state of the triangular grid after `n` rows, from a general initial
state `(a, b)`.  Rows are added inductively; this recursion is the specified
model. -/
@[expose] def gridStateFrom (r s a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b)
  | n + 1 => rowStep r s (gridStateFrom r s a b n)

/-- Boundary state from the unit initial state `(1, 0)`: unit boundary voltage,
no initial current. -/
@[expose] def gridState (r s : Rat) (n : Nat) : Rat × Rat :=
  gridStateFrom r s 1 0 n

/-- Moment sequence of the grid: voltage coordinate after `n` rows, from initial
state `(a, b)`. -/
@[expose] def momentsFrom (r s a b : Rat) (n : Nat) : Rat :=
  (gridStateFrom r s a b n).1

/-- Current coordinate after `n` rows, from `(a, b)`. -/
@[expose] def currentFrom (r s a b : Rat) (n : Nat) : Rat :=
  (gridStateFrom r s a b n).2

/-- Moment sequence of the unit-boundary grid.  This is the sequence whose
Hankel determinants the companion studies. -/
@[expose] def moments (r s : Rat) (n : Nat) : Rat :=
  momentsFrom r s 1 0 n

/-- Current sequence of the unit-boundary grid. -/
@[expose] def current (r s : Rat) (n : Nat) : Rat :=
  currentFrom r s 1 0 n

/-- Voltage step: adding a row adds `s` times the current to the voltage. -/
theorem momentsFrom_succ (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 1)
      = momentsFrom r s a b n + s * currentFrom r s a b n := by
  grind [momentsFrom, currentFrom, gridStateFrom, rowStep]

/-- Current step: adding a row adds `r` times the voltage to the current. -/
theorem currentFrom_succ (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 1)
      = r * momentsFrom r s a b n + currentFrom r s a b n := by
  grind [momentsFrom, currentFrom, gridStateFrom, rowStep]

/-- Initial moment is the initial voltage. -/
theorem momentsFrom_zero (r s a b : Rat) :
    momentsFrom r s a b 0 = a := by
  grind [momentsFrom, gridStateFrom]

/-- Initial current is the initial current coordinate. -/
theorem currentFrom_zero (r s a b : Rat) :
    currentFrom r s a b 0 = b := by
  grind [currentFrom, gridStateFrom]

/-- First moment of the unit grid is `1`: one row with no initial current does
not move the voltage. -/
theorem moments_one (r s : Rat) : moments r s 1 = 1 := by
  grind [moments, momentsFrom, gridStateFrom, rowStep]

/-- Zeroth moment of the unit grid is `1`. -/
theorem moments_zero (r s : Rat) : moments r s 0 = 1 := by
  grind [moments, momentsFrom, gridStateFrom]

/-- First current of the unit grid is the series resistance `r` itself. -/
theorem current_one (r s : Rat) : current r s 1 = r := by
  grind [current, currentFrom, gridStateFrom, rowStep]

/-- Zeroth current of the unit grid is `0`. -/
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

/-- Second current: `2 * r`. -/
theorem current_two (r s : Rat) : current r s 2 = 2 * r := by
  grind [current, currentFrom, gridStateFrom, rowStep]

/-- Third current: `3 * r + r * (r * s)`.  Unlike the moments, the current sees
`r` separately from the product, which is what makes swapped grids different
grids with the same moments. -/
theorem current_three (r s : Rat) :
    current r s 3 = 3 * r + r * (r * s) := by
  grind [current, currentFrom, gridStateFrom, rowStep]

/-- Fourth moment: `1 + 6 * (r * s) + (r * s) * (r * s)`. The coefficients are
triangular numbers, as befits a triangular array. -/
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
the evolution law of the grid: the whole Hankel theory below is read off
from it, and it is proved from the row transfer, not assumed. -/
theorem moment_recurrence (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 2)
      = 2 * momentsFrom r s a b (n + 1)
        - (1 - r * s) * momentsFrom r s a b n := by
  have h1 := momentsFrom_succ r s a b (n + 1)
  have h2 := currentFrom_succ r s a b n
  have h3 := momentsFrom_succ r s a b n
  grind

/-- The unit-grid moment recurrence, the form used by the Hankel evolution law. -/
theorem moments_recurrence (r s : Rat) (n : Nat) :
    moments r s (n + 2)
      = 2 * moments r s (n + 1)
        - (1 - r * s) * moments r s n :=
  moment_recurrence r s 1 0 n

/-- The current sequence obeys the same two-step recurrence; both boundary
channels share the grid's characteristic factor `1 - r * s`. -/
theorem current_recurrence (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 2)
      = 2 * currentFrom r s a b (n + 1)
        - (1 - r * s) * currentFrom r s a b n := by
  have h1 := currentFrom_succ r s a b (n + 1)
  have h2 := momentsFrom_succ r s a b n
  have h3 := currentFrom_succ r s a b n
  grind

/-- Increment of the moment sequence: each row adds `s` times the current. -/
theorem momentsFrom_increment (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 1) - momentsFrom r s a b n
      = s * currentFrom r s a b n := by
  have h := momentsFrom_succ r s a b n
  grind

/-- Increment of the current sequence: each row adds `r` times the voltage. -/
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

/-- Unit-grid voltage step, in `moments`/`current` form. -/
theorem moments_succ_unit (r s : Rat) (n : Nat) :
    moments r s (n + 1) = moments r s n + s * current r s n :=
  momentsFrom_succ r s 1 0 n

/-- Unit-grid current step, in `moments`/`current` form. -/
theorem current_succ_unit (r s : Rat) (n : Nat) :
    current r s (n + 1) = r * moments r s n + current r s n :=
  currentFrom_succ r s 1 0 n

/-- Unit-grid moment increment. -/
theorem moments_increment_unit (r s : Rat) (n : Nat) :
    moments r s (n + 1) - moments r s n = s * current r s n :=
  momentsFrom_increment r s 1 0 n

/-- Unit-grid second difference. -/
theorem moments_second_difference_unit (r s : Rat) (n : Nat) :
    moments r s (n + 2) - 2 * moments r s (n + 1)
        + moments r s n
      = (r * s) * moments r s n :=
  momentsFrom_second_difference r s 1 0 n

/-- Shifting the state window by one row is the same grid with the transferred
initial state; larger grids contain smaller grids' windows as general-
initial-state grids. -/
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

/-- Shifting the moment window by one row is the same grid with the transferred
initial state. -/
theorem momentsFrom_shift_one (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 1)
      = momentsFrom r s (a + s * b) (r * a + b) n := by
  unfold momentsFrom
  rw [gridStateFrom_shift_one]

/-- Shifting the current window by one row, companion to
`momentsFrom_shift_one`. -/
theorem currentFrom_shift_one (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 1)
      = currentFrom r s (a + s * b) (r * a + b) n := by
  unfold currentFrom
  rw [gridStateFrom_shift_one]

/-! ## Positivity and monotonicity in grid size -/

/-- In the physical regime `r, s ≥ 0` with nonnegative initial state, every
boundary state stays nonnegative: no row can create a negative voltage or
current. -/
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

/-- Unit-grid moments are nonnegative in the physical regime. -/
theorem moments_nonneg {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (n : Nat) : 0 ≤ moments r s n :=
  (stateFrom_nonneg hr hs (by grind) (by grind) n).1

/-- Unit-grid currents are nonnegative in the physical regime. -/
theorem current_nonneg {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (n : Nat) : 0 ≤ current r s n :=
  (stateFrom_nonneg hr hs (by grind) (by grind) n).2

/-- Main result 9.  In the physical regime the moment sequence is monotone in
grid size: adding a row never lowers the boundary voltage, and the exact
increment is `s` times the current.  Attainment is included: the increment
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

/-- Moments of the unit grid are at least `1` in the physical regime, by
monotonicity from the initial row. -/
theorem moments_ge_one {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : ∀ n : Nat, 1 ≤ moments r s n
  | 0 => by rw [moments_zero]; grind
  | n + 1 => by
      have ih := moments_ge_one hr hs n
      have hmono := (moments_monotone_in_size hr hs n).1
      grind

/-- Currents grow at least linearly in the physical regime: after `n` rows the
current is at least `n * r`, since each row adds `r` times a voltage of at
least one.  The bound is attained at `n = 1`. -/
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

/-- Increments of the moment sequence are themselves monotone in the physical
regime: the sequence is convex and its growth accelerates row by row. -/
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

/-- Strict growth after the second row in the strictly physical regime `r, s >
0`: from row two on, each added row strictly raises the voltage. -/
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

/-! ## Triangular node and edge counts -/

/-- Number of nodes in the triangular array with `n` rows: row `k + 1`
contributes `k + 1` new nodes. -/
@[expose] def nodes : Nat → Nat
  | 0 => 0
  | n + 1 => nodes n + (n + 1)

/-- Number of edges in the triangular array with `n` rows: row `k + 1`
contributes `2 * k + 1` new edges (horizontal and diagonal links of the new
row). -/
@[expose] def edges : Nat → Nat
  | 0 => 0
  | n + 1 => edges n + (2 * n + 1)

/-- Node count at small sizes, by computation. -/
theorem nodes_small :
    nodes 0 = 0 ∧ nodes 1 = 1 ∧ nodes 2 = 3 ∧ nodes 3 = 6
      ∧ nodes 4 = 10 := by
  decide

/-- Edge count at small sizes, by computation. -/
theorem edges_small :
    edges 0 = 0 ∧ edges 1 = 1 ∧ edges 2 = 4 ∧ edges 3 = 9
      ∧ edges 4 = 16 := by
  decide

/-- Closed form for the node count, in doubled form to stay inside `Nat`: `2 *
nodes n = n * (n + 1)`, the triangular numbers. -/
theorem nodes_closed_form : ∀ n : Nat,
    2 * nodes n = n * (n + 1)
  | 0 => by decide
  | n + 1 => by
      have ih := nodes_closed_form n
      unfold nodes
      grind

/-- Closed form for the edge count: `edges n = n * n`, a perfect square at every
grid size. -/
theorem edges_closed_form : ∀ n : Nat, edges n = n * n
  | 0 => by decide
  | n + 1 => by
      have ih := edges_closed_form n
      unfold edges
      grind

/-- Main result 12.  Triangular counts of the specified grid: doubled node count
is `n * (n + 1)`, edge count is `n * n`, both counts strictly grow with each
added row past the first, and edges dominate nodes from two rows on.  The
grid whose moments are studied is a genuine triangular array, not a path
graph in disguise. -/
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

/-- Node count is monotone in grid size. -/
theorem nodes_monotone {m n : Nat} (h : m ≤ n) :
    nodes m ≤ nodes n := by
  have h1 := nodes_closed_form m
  have h2 := nodes_closed_form n
  have h3 : m * (m + 1) ≤ n * (n + 1) := by
    apply Nat.mul_le_mul h
    grind
  grind

/-- Edge count is monotone in grid size. -/
theorem edges_monotone {m n : Nat} (h : m ≤ n) :
    edges m ≤ edges n := by
  rw [edges_closed_form, edges_closed_form]
  exact Nat.mul_le_mul h h

/-- Each added row adds exactly `n + 1` nodes; the row increment is the row
length of the triangular array. -/
theorem nodes_increment (n : Nat) :
    nodes (n + 1) = nodes n + (n + 1) := by
  grind [nodes]

/-- Each added row adds exactly `2 * n + 1` edges. -/
theorem edges_increment (n : Nat) :
    edges (n + 1) = edges n + (2 * n + 1) := by
  grind [edges]

/-- The node count eventually dominates any fixed linear bound: triangular
growth is genuinely quadratic. -/
theorem nodes_quadratic_lower (n : Nat) :
    n * n ≤ 2 * nodes n := by
  have h := nodes_closed_form n
  grind

/-- The edge-to-node ratio is bounded: `edges n ≤ 2 * nodes n` for `n ≥ 1`, so
the array stays sparse while it grows. -/
theorem edges_le_two_nodes (n : Nat) :
    edges n ≤ 2 * nodes n := by
  have h1 := nodes_closed_form n
  have h2 := edges_closed_form n
  have h3 : n * (n + 1) = n * n + n := by grind
  omega

end

end LeanPool.TriangularHankelCompanion
