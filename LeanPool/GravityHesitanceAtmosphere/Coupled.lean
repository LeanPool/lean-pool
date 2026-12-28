/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GravityHesitanceAtmosphere.Evolution
public import LeanPool.GravityHesitanceAtmosphere.Regimes

/-!
# Gravity-dependent escape during column evolution

The column loses the current gravity fraction times the baseline escape fraction
at each step. The gravity fraction follows the original relaxation equation.
Transient gravity therefore changes the column trajectory even at fixed width,
escape baseline, source, and initial column.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

/-- Advance gravity and column simultaneously using present gravity for escape. -/
@[expose] def coupledStep (H sigma escape source : Rat) (state : Rat × Rat) : Rat × Rat :=
  (stepY H sigma state.1, (1 - escape * state.1) * state.2 + source)

/-- Iterate the gravity-dependent column update. -/
@[expose] def coupledEvolve (H sigma escape source : Rat) (initial : Rat × Rat) :
    Nat → Rat × Rat
  | 0 => initial
  | n + 1 => coupledStep H sigma escape source (coupledEvolve H sigma escape source initial n)

/-- The gravity coordinate is the original relaxation trajectory. -/
theorem coupled_gravity_eq (H sigma escape source : Rat) (initial : Rat × Rat) (n : Nat) :
    (coupledEvolve H sigma escape source initial n).1 = evolveY H sigma initial.1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coupledEvolve, evolveY_succ]
    change stepY H sigma (coupledEvolve H sigma escape source initial n).1 =
      stepY H sigma (evolveY H sigma initial.1 n)
    rw [ih]

/-- Starting gravity at equilibrium recovers the original constant-retention column evolution. -/
theorem coupled_equilibrium_gravity_specialization {H sigma escape source c : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    coupledEvolve H sigma escape source (yStar H sigma, c) n =
      (yStar H sigma, evolveC H sigma escape source c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coupledEvolve, ih, evolveC_succ]
    unfold coupledStep stepC retention escapeFrac
    rw [stepY_fixed hH hs]

private theorem currentRetention_nonneg {escape y : Rat} (he : 0 ≤ escape) (he1 : escape ≤ 1)
    (hy : y ≤ 1) : 0 ≤ 1 - escape * y := by
  have bound := Rat.mul_le_mul_of_nonneg_left hy he
  grind

/-- The coupled model keeps the gravity fraction in the unit interval and the
column nonnegative at every step. -/
theorem coupled_evolve_preserves_nonnegative {H sigma escape source y c : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 ≤ escape) (he1 : escape ≤ 1) (hsrc : 0 ≤ source)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : 0 ≤ c) (n : Nat) :
    let current := coupledEvolve H sigma escape source (y, c) n
    0 ≤ current.1 ∧ current.1 ≤ 1 ∧ 0 ≤ current.2 := by
  have delta_nonnegative := delta_nonneg hH hs
  have delta_below := delta_lt_one hH hs
  have target_positive := yStar_pos hH hs
  have target_below := yStar_le_one hH hs
  induction n with
  | zero => exact ⟨hy, hy1, hc⟩
  | succ n ih =>
    let current := coupledEvolve H sigma escape source (y, c) n
    have step : stepY H sigma current.1 =
        delta H sigma * current.1 + (1 - delta H sigma) * yStar H sigma := by
      have exact_error := stepY_error (y := current.1) hH hs
      grind
    change 0 ≤ stepY H sigma current.1 ∧ stepY H sigma current.1 ≤ 1 ∧
      0 ≤ (1 - escape * current.1) * current.2 + source
    have own := Rat.mul_nonneg delta_nonnegative ih.1
    have target := Rat.mul_nonneg (by grind : 0 ≤ 1 - delta H sigma)
      (Rat.le_of_lt target_positive)
    have own_bound := Rat.mul_le_mul_of_nonneg_left ih.2.1 delta_nonnegative
    have target_bound := Rat.mul_le_mul_of_nonneg_left target_below
      (by grind : 0 ≤ 1 - delta H sigma)
    have retain := Rat.mul_nonneg (currentRetention_nonneg he he1 ih.2.1) ih.2.2
    rw [step]
    grind

private theorem coupled_column_pos {H sigma escape source y c : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 ≤ escape) (he1 : escape < 1) (hsrc : 0 ≤ source)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : 0 < c) (n : Nat) :
    0 < (coupledEvolve H sigma escape source (y, c) n).2 := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    let state := coupledEvolve H sigma escape source (y, c) n
    have physical := coupled_evolve_preserves_nonnegative hH hs he (Rat.le_of_lt he1)
      hsrc hy hy1 (Rat.le_of_lt hc) n
    have factor_le := Rat.mul_le_mul_of_nonneg_left physical.2.1 he
    have retained := Rat.mul_pos (show 0 < 1 - escape * state.1 by grind) ih
    change 0 < (1 - escape * state.1) * state.2 + source
    grind

/-- At fixed parameters and equal positive initial columns, lower initial gravity
retains strictly more column after every positive number of steps.
The strict comparison uses the actual transient gravity in the escape update. -/
theorem coupled_column_strict_order {H sigma escape source lower higher c : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < escape) (he1 : escape < 1) (hsrc : 0 ≤ source)
    (hy : 0 ≤ lower) (hy1 : higher ≤ 1) (ordered : lower < higher) (hc : 0 < c) (n : Nat) :
    (coupledEvolve H sigma escape source (higher, c) (n + 1)).2 <
      (coupledEvolve H sigma escape source (lower, c) (n + 1)).2 := by
  have hs0 := Rat.le_of_lt hs
  have he0 := Rat.le_of_lt he
  have he_upper := Rat.le_of_lt he1
  have delta_pos := (delta_pos_iff hH hs0).2 hs
  have lower_bounds := coupled_evolve_preserves_nonnegative hH hs0 he0 he_upper hsrc
    hy (by grind : lower ≤ 1) (Rat.le_of_lt hc)
  have higher_positive := coupled_column_pos hH hs0 he0 he1 hsrc
    (by grind : 0 ≤ higher) hy1 hc
  have strict_step (m : Nat)
      (columns : (coupledEvolve H sigma escape source (higher, c) m).2 ≤
        (coupledEvolve H sigma escape source (lower, c) m).2) :
      (coupledEvolve H sigma escape source (higher, c) (m + 1)).2 <
        (coupledEvolve H sigma escape source (lower, c) (m + 1)).2 := by
    let a := coupledEvolve H sigma escape source (lower, c) m
    let b := coupledEvolve H sigma escape source (higher, c) m
    have difference := evolveY_sub (y1 := higher) (y2 := lower) hH hs0 m
    have power := Rat.mul_pos (powR_pos delta_pos m) (show 0 < higher - lower by grind)
    have gravity : 0 < b.1 - a.1 := by
      dsimp [a, b]
      rw [coupled_gravity_eq, coupled_gravity_eq, difference]
      exact power
    have gap : 0 ≤ a.2 - b.2 := by
      change b.2 ≤ a.2 at columns
      grind
    have retain : 0 ≤ 1 - escape * a.1 := currentRetention_nonneg he0 he_upper (lower_bounds m).2.1
    have own := Rat.mul_nonneg retain gap
    have transfer := Rat.mul_pos (Rat.mul_pos he gravity) (higher_positive m)
    change (1 - escape * b.1) * b.2 + source < (1 - escape * a.1) * a.2 + source
    grind
  induction n with
  | zero => exact strict_step 0 Rat.le_refl
  | succ n ih => exact strict_step (n + 1) (Rat.le_of_lt ih)

/-- Recover outside mass from successive transient reported masses at known width. -/
@[expose] def outsideMassFromReadings (H sigma first second : Rat) : Rat :=
  (second - delta H sigma * first) / ((1 - delta H sigma) * yStar H sigma)

private theorem outsideMass_recovered {H sigma : Rat} (hH : 0 < H) (hs : 0 ≤ sigma)
    (M y : Rat) : outsideMassFromReadings H sigma (y * M) (stepY H sigma y * M) = M := by
  have gravity := stepY_error (y := y) hH hs
  have decay := delta_lt_one hH hs
  have target := yStar_pos hH hs
  have denominator : (1 - delta H sigma) * yStar H sigma ≠ 0 := by
    have positive := Rat.mul_pos (show 0 < 1 - delta H sigma by grind) target
    grind
  unfold outsideMassFromReadings
  grind

/-- Recover baseline escape from two column changes at distinct escape exposures. -/
@[expose] def escapeFromColumns (y0 c0 y1 c1 c2 : Rat) : Rat :=
  ((c1 - c0) - (c2 - c1)) / (y1 * c1 - y0 * c0)

/-- Recover the source from the first column change and the inferred baseline escape. -/
@[expose] def sourceFromColumns (escape y0 c0 c1 : Rat) : Rat :=
  c1 - c0 + escape * (y0 * c0)

private theorem coupled_column_inverse {H sigma escape source y0 c0 : Rat}
    (separated : (coupledStep H sigma escape source (y0, c0)).1 *
      (coupledStep H sigma escape source (y0, c0)).2 ≠ y0 * c0) :
    let first := coupledStep H sigma escape source (y0, c0)
    let second := coupledStep H sigma escape source first
    escapeFromColumns y0 c0 first.1 first.2 second.2 = escape ∧
      sourceFromColumns escape y0 c0 first.2 = source := by
  let first := coupledStep H sigma escape source (y0, c0)
  let second := coupledStep H sigma escape source first
  have change0 : first.2 - c0 = source - escape * (y0 * c0) := by
    dsimp [first, coupledStep]
    grind
  have change1 : second.2 - first.2 = source - escape * (first.1 * first.2) := by
    change (1 - escape * first.1) * first.2 + source - first.2 =
      source - escape * (first.1 * first.2)
    grind
  have denominator : first.1 * first.2 - y0 * c0 ≠ 0 := by
    change first.1 * first.2 ≠ y0 * c0 at separated
    grind
  change escapeFromColumns y0 c0 first.1 first.2 second.2 = escape ∧
    sourceFromColumns escape y0 c0 first.2 = source
  unfold escapeFromColumns sourceFromColumns
  rw [change0, change1]
  grind

/-- The first column reading fixes the required source adjustment for any alternate
escape fraction. With that adjustment the second column reading distinguishes
the two escape fractions exactly when the gravity–column products differ. -/
theorem coupled_equal_exposure_ambiguity (H sigma escape source y0 c0 alternate : Rat) :
    let first := coupledStep H sigma escape source (y0, c0)
    let second := coupledStep H sigma escape source first
    let adjusted := source + (alternate - escape) * (y0 * c0)
    coupledStep H sigma alternate adjusted (y0, c0) = first ∧
      (coupledStep H sigma alternate adjusted first = second ↔
        alternate = escape ∨ first.1 * first.2 = y0 * c0) := by
  let first := coupledStep H sigma escape source (y0, c0)
  let second := coupledStep H sigma escape source first
  let adjusted := source + (alternate - escape) * (y0 * c0)
  change coupledStep H sigma alternate adjusted (y0, c0) = first ∧
    (coupledStep H sigma alternate adjusted first = second ↔
      alternate = escape ∨ first.1 * first.2 = y0 * c0)
  constructor
  · refine Prod.ext (by rfl) ?_
    dsimp [first, adjusted, coupledStep]
    grind
  · have same_column :
        (coupledStep H sigma alternate adjusted first).2 = second.2 ↔
          (alternate - escape) * (first.1 * first.2 - y0 * c0) = 0 := by
      change (1 - alternate * first.1) * first.2 +
        (source + (alternate - escape) * (y0 * c0)) =
          (1 - escape * first.1) * first.2 + source ↔ _
      grind
    constructor
    · intro equal
      have product := same_column.mp (congrArg Prod.snd equal)
      rcases Rat.mul_eq_zero.mp product with zero | zero
      · left
        grind
      · right
        grind
    · intro ambiguity
      refine Prod.ext (by rfl) ?_
      apply same_column.mpr
      rcases ambiguity with equal | equal
      · grind
      · grind

/-- A calibrated light bounce and successive transient mass and column readings
jointly recover the width, outside mass, baseline escape, and source. The two
exposures `y₀ C₀` and `y₁ C₁` must differ to separate escape from source. -/
theorem coupled_joint_inverse {H sigma z1 z2 k M escape source y0 c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h1 : 0 < z1) (h2 : 0 < z2)
    (hne : z1 ≠ z2) (hk : 0 < k) (hM : 0 < M)
    (separated : (coupledStep H sigma escape source (y0, c0)).1 *
      (coupledStep H sigma escape source (y0, c0)).2 ≠ y0 * c0) :
    let first := coupledStep H sigma escape source (y0, c0)
    let second := coupledStep H sigma escape source first
    let width := (LeanPool.BounceInterface.reflect z1 z2 / lightBounce z1 z2 k sigma - 1) / k
    let mass := outsideMassFromReadings H width (y0 * M) (first.1 * M)
    let initialGravity := y0 * M / mass
    let nextGravity := first.1 * M / mass
    let baseline := escapeFromColumns initialGravity c0 nextGravity first.2 second.2
    width = sigma ∧ mass = M ∧ baseline = escape ∧
      sourceFromColumns baseline initialGravity c0 first.2 = source := by
  let first := coupledStep H sigma escape source (y0, c0)
  let second := coupledStep H sigma escape source first
  have width_eq := (sigma_of_lightBounce h1 h2 hne hk hs).symm
  have mass_eq : outsideMassFromReadings H sigma (y0 * M) (first.1 * M) = M :=
    outsideMass_recovered hH hs M y0
  have mass_nonzero : M ≠ 0 := by grind
  have y_eq : y0 * M / M = y0 := by grind
  have next_eq : first.1 * M / M = first.1 := by grind
  obtain ⟨escape_eq, source_eq⟩ := coupled_column_inverse separated
  dsimp only
  rw [width_eq, mass_eq, y_eq, next_eq]
  exact ⟨rfl, rfl, escape_eq, by rw [escape_eq]; exact source_eq⟩

end

end LeanPool.GravityHesitanceAtmosphere
