/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-! # Dimensionless synchronous transfer

The transfer sends `(x, y)` to `(x + s*y, r*x + y)` with normalized
couplings `r = G*R₀` and `s = R/R₀` for a reference resistance `R₀`.
The synchronous transfer differs from the two sequential compositions
when the relevant cross term is nonzero. Each elementary step preserves
the state determinant while the synchronous transfer scales it by
`1 - r*s`. This module treats the synchronous recurrence over the
rationals. The two arithmetic counters sum successive row lengths and
successive odd numbers independently of the transfer. -/

namespace LeanPool.TriangularHankelCompanion

open scoped Matrix

public section

/-! ## The row transfer and the generated state -/

private def transferMatrix (r s : Rat) : Matrix (Fin 2) (Fin 2) Rat :=
  !![1, s; r, 1]

private theorem transferMatrix_trace (r s : Rat) : (transferMatrix r s).trace = 2 := by
  norm_num [transferMatrix, Matrix.trace_fin_two_of]

private theorem transferMatrix_det (r s : Rat) : (transferMatrix r s).det = 1 - r * s := by
  simp [transferMatrix, Matrix.det_fin_two_of, mul_comm]

private def stateCoordinates (p : Rat × Rat) : Fin 2 → Rat := ![p.1, p.2]

/-- One synchronous row update.  Here `r` is the dimensionless normalized
shunt conductance `G * R0` and `s` is the dimensionless normalized series
resistance `R / R0`; the state coordinates are dimensionless voltage and
current ratios.  Both increments use the same old state. -/
@[expose] def rowStep (r s : Rat) (p : Rat × Rat) : Rat × Rat :=
  (p.1 + s * p.2, r * p.1 + p.2)

private theorem transferMatrix_mulVec (r s : Rat) (p : Rat × Rat) :
    transferMatrix r s *ᵥ stateCoordinates p = stateCoordinates (rowStep r s p) := by
  ext i
  fin_cases i <;>
    simp [transferMatrix, stateCoordinates, rowStep, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, add_comm]

private theorem rowStep_recurrence (r s : Rat) (p : Rat × Rat) (i : Fin 2) :
    stateCoordinates (rowStep r s (rowStep r s p)) i =
      2 * stateCoordinates (rowStep r s p) i - (1 - r * s) * stateCoordinates p i := by
  have equation := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two (transferMatrix r s)
  rw [pow_two, transferMatrix_trace, transferMatrix_det] at equation
  simpa only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    transferMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
    congrArg (fun matrix : Matrix (Fin 2) (Fin 2) Rat => (matrix *ᵥ stateCoordinates p) i) equation

/-- State after `n` synchronous transfer steps from the initial coordinates `(a, b)`. -/
@[expose] def gridStateFrom (r s a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b)
  | n + 1 => rowStep r s (gridStateFrom r s a b n)

/-- Boundary state from the unit initial state `(1, 0)`: unit dimensionless voltage ratio,
no initial current ratio. -/
@[expose] def gridState (r s : Rat) (n : Nat) : Rat × Rat :=
  gridStateFrom r s 1 0 n

/-- Moment sequence of the grid: dimensionless voltage-ratio coordinate after `n` rows, from initial
state `(a, b)`. -/
@[expose] def momentsFrom (r s a b : Rat) (n : Nat) : Rat :=
  (gridStateFrom r s a b n).1

/-- Dimensionless current-ratio coordinate after `n` rows, from `(a, b)`. -/
@[expose] def currentFrom (r s a b : Rat) (n : Nat) : Rat :=
  (gridStateFrom r s a b n).2

/-- Moment sequence of the unit-boundary grid.  This is the sequence whose
Hankel determinants the companion studies. -/
@[expose] def moments (r s : Rat) (n : Nat) : Rat :=
  momentsFrom r s 1 0 n

/-- Current sequence of the unit-boundary grid. -/
@[expose] def current (r s : Rat) (n : Nat) : Rat :=
  currentFrom r s 1 0 n

/-! ## Circuit-transfer interpretation and dimensionless normalization

The two exact one-element steps below fix the orientation and units:
a series resistance changes the voltage ratio by `s` times the current
ratio, and a shunt conductance changes the current ratio by `r` times
the voltage ratio.  The companion's `rowStep` applies those two
increments synchronously from one old state.  Composing the exact steps
sequentially is a different update, proved explicitly below. -/

/-- Exact normalized series step: voltage ratio increases by the normalized
series resistance `s` times the current ratio; current ratio is unchanged. -/
@[expose] def seriesStep (s : Rat) (p : Rat × Rat) : Rat × Rat :=
  (p.1 + s * p.2, p.2)

/-- Exact normalized shunt step: current ratio increases by the normalized
shunt conductance `r` times the voltage ratio; voltage ratio is unchanged.
The sign is the orientation convention of this companion. -/
@[expose] def shuntStep (r : Rat) (p : Rat × Rat) : Rat × Rat :=
  (p.1, r * p.1 + p.2)

/-- Determinant of two dimensionless boundary states.  For exact sequential
series/shunt steps this is preserved; for the synchronous companion update
it is multiplied by `1 - r * s`. -/
@[expose] def stateDet (p q : Rat × Rat) : Rat :=
  p.1 * q.2 - p.2 * q.1

/-- The companion update is synchronous: the series increment `s * p.2` and
the shunt increment `r * p.1` are both computed from the same old state
`p`, with no cross term. -/
theorem rowStep_synchronous (r s : Rat) (p : Rat × Rat) :
    rowStep r s p = (p.1 + s * p.2, r * p.1 + p.2) := by
  grind [rowStep]

/-- Exact series-then-shunt composition.  Unlike `rowStep`, the shunt sees
the already-updated voltage, producing the extra diagonal term
`r * s * p.2` in the current coordinate. -/
theorem shuntStep_seriesStep (r s : Rat) (p : Rat × Rat) :
    shuntStep r (seriesStep s p)
      = (p.1 + s * p.2, r * p.1 + p.2 + r * s * p.2) := by
  grind [seriesStep, shuntStep]

/-- Exact shunt-then-series composition.  Unlike `rowStep`, the series
element sees the already-updated current, producing the extra diagonal
term `s * r * p.1` in the voltage coordinate. -/
theorem seriesStep_shuntStep (r s : Rat) (p : Rat × Rat) :
    seriesStep s (shuntStep r p)
      = (p.1 + s * p.2 + s * r * p.1, r * p.1 + p.2) := by
  grind [seriesStep, shuntStep]

/-- If the series-then-shunt cross term is nonzero, the synchronous
companion update is not that exact sequential circuit composition. -/
theorem rowStep_ne_shuntStep_seriesStep {r s : Rat}
    {p : Rat × Rat} (h : r * s * p.2 ≠ 0) :
    rowStep r s p ≠ shuntStep r (seriesStep s p) := by
  rw [rowStep_synchronous, shuntStep_seriesStep]
  intro heq
  have h2 := congrArg Prod.snd heq
  grind

/-- If the shunt-then-series cross term is nonzero, the synchronous
companion update is not that exact sequential circuit composition. -/
theorem rowStep_ne_seriesStep_shuntStep {r s : Rat}
    {p : Rat × Rat} (h : s * r * p.1 ≠ 0) :
    rowStep r s p ≠ seriesStep s (shuntStep r p) := by
  rw [rowStep_synchronous, seriesStep_shuntStep]
  intro heq
  have h1 := congrArg Prod.fst heq
  grind

/-- An exact normalized series step preserves the state determinant. -/
theorem stateDet_seriesStep (s : Rat) (p q : Rat × Rat) :
    stateDet (seriesStep s p) (seriesStep s q) = stateDet p q := by
  grind [stateDet, seriesStep]

/-- An exact normalized shunt step preserves the state determinant. -/
theorem stateDet_shuntStep (r : Rat) (p q : Rat × Rat) :
    stateDet (shuntStep r p) (shuntStep r q) = stateDet p q := by
  grind [stateDet, shuntStep]

private def stateColumns (p q : Rat × Rat) : Matrix (Fin 2) (Fin 2) Rat :=
  !![p.1, q.1; p.2, q.2]

private theorem stateColumns_det (p q : Rat × Rat) : (stateColumns p q).det = stateDet p q := by
  simp [stateColumns, stateDet, Matrix.det_fin_two_of, mul_comm]

/-- The synchronous companion update multiplies the state determinant by
the dimensionless factor `1 - r * s`.  Thus, when `r * s ≠ 0`, it is not
a determinant-preserving exact sequential series/shunt transfer; this is
the algebraic source of the Hankel determinant evolution law. -/
theorem stateDet_rowStep (r s : Rat) (p q : Rat × Rat) :
    stateDet (rowStep r s p) (rowStep r s q)
      = (1 - r * s) * stateDet p q := by
  have columns :
      transferMatrix r s * stateColumns p q = stateColumns (rowStep r s p) (rowStep r s q) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transferMatrix, stateColumns, rowStep, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  rw [← stateColumns_det, ← columns, Matrix.det_mul, transferMatrix_det, stateColumns_det]

/-- Normalized shunt conductance `r = G * R0`: siemens times ohms, hence
dimensionless.  In Lean both factors are rational numbers; the unit
statement is the interpretation recorded here and in the module doc. -/
@[expose] def normalizedShuntConductance (G R0 : Rat) : Rat :=
  G * R0

/-- Normalized series resistance `s = R / R0`: ohms divided by ohms, hence
dimensionless. -/
@[expose] def normalizedSeriesResistance (R R0 : Rat) : Rat :=
  R / R0

/-- The normalized coupling product is the physical product `G * R`
(siemens times ohms), hence dimensionless, for any nonzero reference
resistance `R0`.  The reference scale cancels. -/
theorem normalized_product (G R R0 : Rat) (hR0 : R0 ≠ 0) :
    normalizedShuntConductance G R0
        * normalizedSeriesResistance R R0
      = G * R := by
  grind [normalizedShuntConductance, normalizedSeriesResistance]

/-- Dimensionless scaling, stated without division.  If `V = V0 * x` and
`I = I0 * y` are the physical voltage and current, `V0 = R0 * I0` ties the
scales to the reference resistance, `s * R0 = R` says `s` is the series
resistance measured in units of `R0`, and `r = G * R0` says `r` is the
shunt conductance measured in units of `1 / R0`, then rescaling the
synchronous companion update gives exactly the synchronous physical
increments `V + R * I` and `I + G * V`.  No sequential Kirchhoff
composition is asserted. -/
theorem normalized_rowStep_scaling {V I V0 I0 R0 R G r s x y : Rat}
    (hV : V = V0 * x) (hI : I = I0 * y) (hV0 : V0 = R0 * I0)
    (hs : s * R0 = R) (hr : r = G * R0) :
    V0 * (rowStep r s (x, y)).1 = V + R * I
      ∧ I0 * (rowStep r s (x, y)).2 = I + G * V := by
  grind [rowStep]

/-- Voltage-ratio step: adding a row adds normalized series resistance `s`
times the current ratio to the voltage ratio. -/
theorem momentsFrom_succ (r s a b : Rat) (n : Nat) :
    momentsFrom r s a b (n + 1)
      = momentsFrom r s a b n + s * currentFrom r s a b n := by
  grind [momentsFrom, currentFrom, gridStateFrom, rowStep]

/-- Current-ratio step: adding a row adds normalized shunt conductance `r`
times the voltage ratio to the current ratio. -/
theorem currentFrom_succ (r s a b : Rat) (n : Nat) :
    currentFrom r s a b (n + 1)
      = r * momentsFrom r s a b n + currentFrom r s a b n := by
  grind [momentsFrom, currentFrom, gridStateFrom, rowStep]

/-- Initial moment is the initial dimensionless voltage ratio. -/
theorem momentsFrom_zero (r s a b : Rat) :
    momentsFrom r s a b 0 = a := by
  grind [momentsFrom, gridStateFrom]

/-- Initial current is the initial dimensionless current ratio. -/
theorem currentFrom_zero (r s a b : Rat) :
    currentFrom r s a b 0 = b := by
  grind [currentFrom, gridStateFrom]

/-- First moment of the unit grid is `1`: one row with no initial current ratio does
not move the voltage ratio. -/
theorem moments_one (r s : Rat) : moments r s 1 = 1 := by
  grind [moments, momentsFrom, gridStateFrom, rowStep]

/-- Zeroth moment of the unit grid is `1`. -/
theorem moments_zero (r s : Rat) : moments r s 0 = 1 := by
  grind [moments, momentsFrom, gridStateFrom]

/-- First current ratio of the unit grid is the normalized shunt
conductance `r` itself. -/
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
  exact rowStep_recurrence r s (gridStateFrom r s a b n) 0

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
  exact rowStep_recurrence r s (gridStateFrom r s a b n) 1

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

/-- At every offset, the second difference is `r * s` times the moment at that offset. -/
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
      change rowStep r s (gridStateFrom r s a b (n + 1))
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

/-- In the nonnegative normalized regime `r, s ≥ 0` with nonnegative initial state, every
boundary state stays nonnegative: no row can create a negative voltage ratio or
current ratio. -/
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

/-- Unit-grid moments are nonnegative in the nonnegative normalized regime. -/
theorem moments_nonneg {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (n : Nat) : 0 ≤ moments r s n :=
  (stateFrom_nonneg hr hs (by grind) (by grind) n).1

/-- Unit-grid currents are nonnegative in the nonnegative normalized regime. -/
theorem current_nonneg {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (n : Nat) : 0 ≤ current r s n :=
  (stateFrom_nonneg hr hs (by grind) (by grind) n).2

/-- Main result 9.  In the nonnegative normalized regime the moment sequence is monotone in
grid size: adding a row never lowers the boundary voltage ratio, and the exact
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

/-- Moments of the unit grid are at least `1` in the nonnegative normalized regime, by
monotonicity from the initial row. -/
theorem moments_ge_one {r s : Rat} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : ∀ n : Nat, 1 ≤ moments r s n
  | 0 => by rw [moments_zero]
  | n + 1 => by
      have ih := moments_ge_one hr hs n
      have hmono := (moments_monotone_in_size hr hs n).1
      grind

/-- Currents grow at least linearly in the nonnegative normalized regime: after `n` rows the
current is at least `n * r`, since each row adds `r` times a voltage ratio of at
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

/-- Strict growth after the second row in the strictly nonnegative normalized regime `r, s >
0`: from row two on, each added row strictly raises the voltage ratio. -/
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
