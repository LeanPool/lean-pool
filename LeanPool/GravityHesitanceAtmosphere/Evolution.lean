/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravityHesitanceAtmosphere.Basic

/-! # Specified evolution: gravity relaxation and
atmosphere column

Candidate model only. Claims only what Lean proves.
No added numbers: the steps below are built only from
the declared scale height `H`, hesitance width
`sigma`, baseline escape fraction `e0`, and source
`s`, through the fractions that already fell out in
`Basic`.

Two specified dynamics. The effective gravity
fraction `y` relaxes across the hesitance width:
each step replaces it by the width-weighted average
of its previous value and the target fraction
`yStar = H / (H + sigma)`, with weights `sigma` and
`H`. The atmosphere column `c` evolves by retention
plus source: each step keeps the retention fraction
and adds the declared source. Both are iterated
exactly; attainment statements are about these
iterates, not about formulas read off a target.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

/-- One gravity-relaxation step across the hesitance
width: width-weighted average of the current
effective gravity fraction and the target fraction. -/
@[expose] def stepY (H sigma y : Rat) : Rat :=
  (sigma * y + H * yStar H sigma) / (H + sigma)

/-- Iterated gravity relaxation. -/
@[expose] def evolveY (H sigma y0 : Rat) : Nat → Rat
  | 0 => y0
  | t + 1 => stepY H sigma (evolveY H sigma y0 t)

/-- One atmosphere-column step: retention plus
declared source. -/
@[expose] def stepC (H sigma e0 s c : Rat) : Rat :=
  retention H sigma e0 * c + s

/-- Iterated atmosphere column under constant
declared source. -/
@[expose] def evolveC (H sigma e0 s c0 : Rat) :
    Nat → Rat
  | 0 => c0
  | t + 1 => stepC H sigma e0 s (evolveC H sigma e0 s c0 t)

/-- Density in layer `n` of the hesitance profile:
each layer of width `sigma` drops the density by the
effective gravity fraction, from declared surface
density `rho0`. -/
@[expose] def layerDensity (H sigma rho0 : Rat)
    (n : Nat) : Rat :=
  rho0 * powR (yStar H sigma) n

theorem evolveY_zero (H sigma y0 : Rat) :
    evolveY H sigma y0 0 = y0 := rfl

theorem evolveY_succ (H sigma y0 : Rat) (t : Nat) :
    evolveY H sigma y0 (t + 1)
      = stepY H sigma (evolveY H sigma y0 t) := rfl

theorem evolveC_zero (H sigma e0 s c0 : Rat) :
    evolveC H sigma e0 s c0 0 = c0 := rfl

theorem evolveC_succ (H sigma e0 s c0 : Rat) (t : Nat) :
    evolveC H sigma e0 s c0 (t + 1)
      = stepC H sigma e0 s (evolveC H sigma e0 s c0 t) :=
  rfl

theorem stepY_fixed {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    stepY H sigma (yStar H sigma) = yStar H sigma := by
  unfold stepY
  have h : H + sigma ≠ 0 := by grind
  grind

theorem stepY_error {H sigma y : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    stepY H sigma y - yStar H sigma
      = delta H sigma * (y - yStar H sigma) := by
  unfold stepY delta yStar
  have h : H + sigma ≠ 0 := by grind
  grind

theorem stepY_sub {H sigma y1 y2 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    stepY H sigma y1 - stepY H sigma y2
      = delta H sigma * (y1 - y2) := by
  unfold stepY delta
  have h : H + sigma ≠ 0 := by grind
  grind

private theorem affine_trajectory {trajectory : Nat → Rat} {initial target factor : Rat}
    (zero : trajectory 0 = initial)
    (step : ∀ n, trajectory (n + 1) - target = factor * (trajectory n - target))
    (n : Nat) : trajectory n = target + powR factor n * (initial - target) := by
  induction n with
  | zero => rw [zero, powR_zero]; grind
  | succ n ih =>
    have current := step n
    rw [ih] at current
    rw [powR_succ]
    grind

theorem evolveY_closed {H sigma y0 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (t : Nat) :
    evolveY H sigma y0 t
      = yStar H sigma
        + powR (delta H sigma) t * (y0 - yStar H sigma) := by
  exact affine_trajectory rfl (fun _ => stepY_error hH hs) t

theorem evolveY_error {H sigma y0 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (t : Nat) :
    evolveY H sigma y0 t - yStar H sigma
      = powR (delta H sigma) t * (y0 - yStar H sigma) := by
  rw [evolveY_closed hH hs t]
  grind

theorem evolveY_sub {H sigma y1 y2 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (t : Nat) :
    evolveY H sigma y1 t - evolveY H sigma y2 t
      = powR (delta H sigma) t * (y1 - y2) := by
  rw [evolveY_closed hH hs t, evolveY_closed hH hs t]
  grind

theorem evolveY_abs_error {H sigma y0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (t : Nat) :
    absR (evolveY H sigma y0 t - yStar H sigma)
      = powR (delta H sigma) t
        * absR (y0 - yStar H sigma) := by
  rw [evolveY_error hH hs t, absR_mul,
    absR_of_nonneg (powR_nonneg (delta_nonneg hH hs) t)]

theorem stepC_fixed {H sigma e0 s : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e0) :
    stepC H sigma e0 s (columnStar H sigma e0 s)
      = columnStar H sigma e0 s := by
  unfold stepC retention columnStar
  have h : escapeFrac H sigma e0 ≠ 0 := by
    have := escapeFrac_pos hH hs he
    grind
  grind

theorem stepC_error {H sigma e0 s c : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e0) :
    stepC H sigma e0 s c - columnStar H sigma e0 s
      = retention H sigma e0
        * (c - columnStar H sigma e0 s) := by
  unfold stepC retention columnStar
  have h : escapeFrac H sigma e0 ≠ 0 := by
    have := escapeFrac_pos hH hs he
    grind
  grind

theorem stepC_sub (H sigma e0 s c1 c2 : Rat) :
    stepC H sigma e0 s c1 - stepC H sigma e0 s c2
      = retention H sigma e0 * (c1 - c2) := by
  unfold stepC
  grind

theorem evolveC_closed {H sigma e0 s c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e0)
    (t : Nat) :
    evolveC H sigma e0 s c0 t
      = columnStar H sigma e0 s
        + powR (retention H sigma e0) t
          * (c0 - columnStar H sigma e0 s) := by
  exact affine_trajectory rfl (fun _ => stepC_error hH hs he) t

theorem evolveC_error {H sigma e0 s c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e0)
    (t : Nat) :
    evolveC H sigma e0 s c0 t - columnStar H sigma e0 s
      = powR (retention H sigma e0) t
        * (c0 - columnStar H sigma e0 s) := by
  rw [evolveC_closed hH hs he t]
  grind

theorem evolveC_sub {H sigma e0 s c1 c2 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e0)
    (t : Nat) :
    evolveC H sigma e0 s c1 t - evolveC H sigma e0 s c2 t
      = powR (retention H sigma e0) t * (c1 - c2) := by
  rw [evolveC_closed hH hs he t, evolveC_closed hH hs he t]
  grind

theorem evolveC_abs_error {H sigma e0 s c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0)
    (he1 : e0 ≤ 1) (t : Nat) :
    absR (evolveC H sigma e0 s c0 t
        - columnStar H sigma e0 s)
      = powR (retention H sigma e0) t
        * absR (c0 - columnStar H sigma e0 s) := by
  rw [evolveC_error hH hs he0 t, absR_mul,
    absR_of_nonneg (powR_nonneg
      (retention_nonneg hH hs he0 he1) t)]

theorem evolveC_nonneg {H sigma e0 s c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0)
    (he1 : e0 ≤ 1) (hsrc : 0 ≤ s) (hc0 : 0 ≤ c0)
    (t : Nat) : 0 ≤ evolveC H sigma e0 s c0 t := by
  induction t with
  | zero => exact hc0
  | succ k ih =>
    rw [evolveC_succ]
    unfold stepC
    have hr := retention_nonneg hH hs he0 he1
    have h := Rat.mul_nonneg hr ih
    grind

theorem evolveC_escape_account {H sigma e0 s c0 : Rat}
    (t : Nat) :
    evolveC H sigma e0 s c0 t
      + sumR (fun k => escapeFrac H sigma e0
          * evolveC H sigma e0 s c0 k) t
      = c0 + t * s := by
  induction t with
  | zero => rw [evolveC_zero, sumR_zero]; grind
  | succ k ih =>
    rw [sumR_succ, evolveC_succ]
    unfold stepC retention
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [hcast]
    grind

theorem layerDensity_nonneg {H sigma rho0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hr : 0 ≤ rho0)
    (n : Nat) : 0 ≤ layerDensity H sigma rho0 n := by
  unfold layerDensity
  exact Rat.mul_nonneg hr
    (powR_nonneg (by grind [yStar_pos hH hs]) n)

theorem layer_column_sum {H sigma rho0 : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (n : Nat) :
    sumR (layerDensity H sigma rho0) n
      = rho0 * (effHeight H sigma / sigma)
        * (1 - powR (yStar H sigma) n) := by
  have hy : yStar H sigma ≠ 1 := by
    have h := (yStar_lt_one_iff hH (by grind)).mpr hs
    grind
  have hsum : sumR (layerDensity H sigma rho0) n
      = rho0 * sumR (fun k => powR (yStar H sigma) k) n := by
    simp only [sumR, layerDensity, Finset.mul_sum]
  rw [hsum, geometric_sum hy n]
  unfold effHeight yStar
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : sigma ≠ 0 := by grind
  have h3 : (1 : Rat) - H / (H + sigma) ≠ 0 := by
    have hlt := (yStar_lt_one_iff hH (by grind)).mpr hs
    unfold yStar at hlt
    grind
  grind

/-! ## Mains: the specified evolutions -/

/-- Main declaration: gravity relaxation is linear
contraction to the hesitance target. The target is a
fixed point, the error after `t` steps is exactly the
hesitance fraction to the `t` times the initial
error, and two starts contract by the same factor. -/
theorem gravity_relaxation_evolution
    {H sigma y0 y1 y2 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (t : Nat) :
    stepY H sigma (yStar H sigma) = yStar H sigma
      ∧ evolveY H sigma y0 t
        = yStar H sigma + powR (delta H sigma) t
          * (y0 - yStar H sigma)
      ∧ evolveY H sigma y1 t - evolveY H sigma y2 t
        = powR (delta H sigma) t * (y1 - y2)
      ∧ absR (evolveY H sigma y0 t - yStar H sigma)
        = powR (delta H sigma) t
          * absR (y0 - yStar H sigma)
      ∧ absR (evolveY H sigma y0 t - yStar H sigma)
        ≤ absR (y0 - yStar H sigma) := by
  refine ⟨stepY_fixed hH hs, evolveY_closed hH hs t,
    evolveY_sub hH hs t, evolveY_abs_error hH hs t, ?_⟩
  rw [evolveY_abs_error hH hs t]
  have hpow := powR_le_one (delta_nonneg hH hs)
    (by grind [delta_lt_one hH hs]) t
  have habs := absR_nonneg (y0 - yStar H sigma)
  have h := Rat.mul_le_mul_of_nonneg_right hpow habs
  grind

/-- Main declaration: the atmosphere column evolves
by retention plus source to an equilibrium that
hesitance raises. The equilibrium is the no-hesitance
column `s / e0` scaled by `1 + sigma / H`, the error
after `t` steps is exactly the retention power times
the initial error, the column stays nonnegative, and
column plus total escaped equals initial column plus
total source, exactly. -/
theorem atmosphere_column_evolution
    {H sigma e0 s c0 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he0 : 0 < e0) (he1 : e0 ≤ 1)
    (hsrc : 0 ≤ s) (hc0 : 0 ≤ c0) (t : Nat) :
    stepC H sigma e0 s (columnStar H sigma e0 s)
        = columnStar H sigma e0 s
      ∧ columnStar H sigma e0 s
        = s / e0 * (1 + sigma / H)
      ∧ evolveC H sigma e0 s c0 t
        = columnStar H sigma e0 s
          + powR (retention H sigma e0) t
            * (c0 - columnStar H sigma e0 s)
      ∧ 0 ≤ evolveC H sigma e0 s c0 t
      ∧ evolveC H sigma e0 s c0 t
          + sumR (fun k => escapeFrac H sigma e0
              * evolveC H sigma e0 s c0 k) t
        = c0 + t * s := by
  exact ⟨stepC_fixed hH hs he0,
    columnStar_eq hH hs he0,
    evolveC_closed hH hs he0 t,
    evolveC_nonneg hH hs he0 he1 hsrc hc0 t,
    evolveC_escape_account t⟩

end

end LeanPool.GravityHesitanceAtmosphere
