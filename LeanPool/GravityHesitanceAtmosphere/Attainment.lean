/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravityHesitanceAtmosphere.Evolution

/-! # Attainment and obstruction inside the dynamics

Candidate model only. Claims only what Lean proves.
No added numbers: thresholds below are the declared
tolerance and the fractions that fell out in `Basic`.

The gravity target is approached at a geometric rate. At positive
width the target cannot be reached in a finite step count from a
different initial value. At zero width it is reached after one step.
The constant-retention column approaches equilibrium when its
retention fraction lies strictly between zero and one. A driven
source can force a declared rational column in one step.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

private theorem affine_target_iff {current initial target factor : Rat} {n : Nat}
    (factor_positive : 0 < factor)
    (error : current - target = powR factor n * (initial - target)) :
    current = target ↔ initial = target := by
  have power_positive := powR_pos factor_positive n
  constructor
  · intro reached
    have product : powR factor n * (initial - target) = 0 := by grind
    rcases Rat.mul_eq_zero.mp product with zero | zero
    · grind
    · grind
  · intro started
    grind

private theorem scaled_power_small {factor magnitude eps : Rat}
    (factor_nonnegative : 0 ≤ factor) (factor_below : factor < 1)
    (magnitude_nonnegative : 0 ≤ magnitude) (tolerance : 0 < eps) :
    ∃ n : Nat, powR factor n * magnitude < eps := by
  by_cases zero : magnitude = 0
  · exact ⟨0, by grind⟩
  have positive : 0 < magnitude := by grind
  obtain ⟨n, bound⟩ := powR_tendsto_zero factor_nonnegative factor_below
    (div_pos_of_pos_of_pos tolerance positive)
  refine ⟨n, ?_⟩
  have scaled := (Rat.mul_lt_mul_right positive).mpr bound
  grind

theorem evolveY_eq_target_iff {H sigma y0 : Rat}
    (hH : 0 < H) (hs : 0 < sigma) {t : Nat} :
    evolveY H sigma y0 t = yStar H sigma ↔ y0 = yStar H sigma :=
  affine_target_iff ((delta_pos_iff hH hs.le).mpr hs) (evolveY_error hH hs.le t)

theorem evolveY_zero_width {H y0 : Rat} (hH : 0 < H)
    {t : Nat} (ht : 0 < t) :
    evolveY H 0 y0 t = yStar H 0 := by
  rw [evolveY_closed hH (by grind) t, delta_zero]
  have hp : powR (0 : Rat) t = 0 :=
    (powR_eq_zero_iff ht).mpr rfl
  rw [hp]; grind

theorem evolveY_rate {H sigma y0 eps : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (heps : 0 < eps) :
    ∃ t : Nat,
      absR (evolveY H sigma y0 t - yStar H sigma) < eps := by
  obtain ⟨n, bound⟩ := scaled_power_small (delta_nonneg hH hs) (delta_lt_one hH hs)
    (absR_nonneg (y0 - yStar H sigma)) heps
  exact ⟨n, by rwa [evolveY_abs_error hH hs n]⟩

theorem evolveY_driven {H sigma y target : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    ∃ drive : Rat,
      (sigma * y + H * drive) / (H + sigma) = target := by
  refine ⟨(target * (H + sigma) - sigma * y) / H, ?_⟩
  have h1 : H ≠ 0 := by grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem evolveC_eq_star_iff {H sigma e0 s c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0) (hr : 0 < retention H sigma e0) {t : Nat} :
    evolveC H sigma e0 s c0 t = columnStar H sigma e0 s ↔ c0 = columnStar H sigma e0 s :=
  affine_target_iff hr (evolveC_error hH hs he0 t)

theorem evolveC_rate {H sigma e0 s c0 eps : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0)
    (he1 : e0 ≤ 1) (heps : 0 < eps) :
    ∃ t : Nat,
      absR (evolveC H sigma e0 s c0 t
        - columnStar H sigma e0 s) < eps := by
  obtain ⟨n, bound⟩ := scaled_power_small (retention_nonneg hH hs he0 he1)
    (retention_lt_one hH hs he0) (absR_nonneg (c0 - columnStar H sigma e0 s)) heps
  exact ⟨n, by rwa [evolveC_abs_error hH hs he0 he1 n]⟩

theorem evolveC_driven {H sigma e0 c target : Rat} :
    ∃ s : Rat, stepC H sigma e0 s c = target := by
  refine ⟨target - retention H sigma e0 * c, ?_⟩
  unfold stepC
  grind

theorem evolveC_driven_unique {H sigma e0 c target s : Rat}
    (h : stepC H sigma e0 s c = target) :
    s = target - retention H sigma e0 * c := by
  unfold stepC at h
  grind

theorem retention_strict_mono {H s1 s2 e0 : Rat}
    (hH : 0 < H) (h1 : 0 ≤ s1) (h12 : s1 < s2)
    (he : 0 < e0) :
    retention H s1 e0 < retention H s2 e0 := by
  unfold retention escapeFrac
  have hy := yStar_strict_anti hH h1 h12
  have h := (Rat.mul_lt_mul_left he).mpr hy
  grind

theorem escapeFrac_strict_anti {H s1 s2 e0 : Rat}
    (hH : 0 < H) (h1 : 0 ≤ s1) (h12 : s1 < s2)
    (he : 0 < e0) :
    escapeFrac H s2 e0 < escapeFrac H s1 e0 := by
  unfold escapeFrac
  have hy := yStar_strict_anti hH h1 h12
  exact (Rat.mul_lt_mul_left he).mpr hy

theorem columnStar_strict_mono {H s1 s2 e0 s : Rat}
    (hH : 0 < H) (h1 : 0 ≤ s1) (h12 : s1 < s2)
    (he : 0 < e0) (hsrc : 0 < s) :
    columnStar H s1 e0 s < columnStar H s2 e0 s := by
  rw [columnStar_eq hH h1 he,
    columnStar_eq hH (by grind) he]
  have hdiv : s1 / H < s2 / H := by
    rw [Rat.div_lt_iff hH]
    have h := (Rat.mul_lt_mul_right hH).mpr h12
    grind
  have hpos : (0 : Rat) < s / e0 :=
    div_pos_of_pos_of_pos hsrc he
  have h := (Rat.mul_lt_mul_left hpos).mpr
    (show (1 : Rat) + s1 / H < 1 + s2 / H by grind)
  grind

theorem evolveC_no_source {H sigma e0 c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e0)
    (t : Nat) :
    evolveC H sigma e0 0 c0 t
      = powR (retention H sigma e0) t * c0 := by
  rw [evolveC_closed hH hs he t]
  unfold columnStar
  grind

theorem evolveC_no_source_mono {H s1 s2 e0 c0 : Rat}
    (hH : 0 < H) (h1 : 0 ≤ s1) (h12 : s1 < s2)
    (he0 : 0 < e0) (he1 : e0 ≤ 1) (hc0 : 0 < c0)
    {t : Nat} (ht : 0 < t) :
    evolveC H s1 e0 0 c0 t < evolveC H s2 e0 0 c0 t := by
  rw [evolveC_no_source hH h1 he0 t,
    evolveC_no_source hH (by grind) he0 t]
  have power : powR (retention H s1 e0) t < powR (retention H s2 e0) t :=
    pow_lt_pow_left₀ (retention_strict_mono hH h1 h12 he0)
      (retention_nonneg hH h1 he0 he1) (Nat.ne_of_gt ht)
  exact (Rat.mul_lt_mul_right hc0).mpr power

theorem layer_column_bound {H sigma rho0 : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (hr : 0 ≤ rho0)
    (n : Nat) :
    sumR (layerDensity H sigma rho0) n
      ≤ rho0 * (effHeight H sigma / sigma) := by
  rw [layer_column_sum hH hs n]
  have hpow : (0 : Rat) ≤ powR (yStar H sigma) n :=
    powR_nonneg (by have := yStar_pos hH (by grind : (0:Rat) ≤ sigma); grind) n
  have hcoef : (0 : Rat)
      ≤ rho0 * (effHeight H sigma / sigma) := by
    apply Rat.mul_nonneg hr
    apply div_nonneg_of_nonneg_of_pos _ hs
    unfold effHeight; grind
  have h := Rat.mul_le_mul_of_nonneg_left
    (show (1 : Rat) - powR (yStar H sigma) n ≤ 1 by grind)
    hcoef
  grind

/-! ## Mains: attainment -/

/-- Main declaration: gravity attainment and its
obstruction. At positive width the target fraction
is reached in finite steps only from the target
itself, yet every declared tolerance is met after
finitely many steps; at zero width the target is
reached in one step from anywhere; and a driven
input attaining any declared target in one step
exists explicitly. The finite-step refusal at
positive width is the hesitance signature. -/
theorem gravity_attainment_and_obstruction
    {H sigma y0 eps : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (heps : 0 < eps) {t : Nat}
    (ht : 0 < t) :
    (evolveY H sigma y0 t = yStar H sigma
        ↔ y0 = yStar H sigma)
      ∧ (∃ n : Nat,
          absR (evolveY H sigma y0 n - yStar H sigma)
            < eps)
      ∧ evolveY H 0 y0 t = yStar H 0
      ∧ (∀ target : Rat, ∃ drive : Rat,
          (sigma * y0 + H * drive) / (H + sigma)
            = target) := by
  exact ⟨evolveY_eq_target_iff hH hs,
    evolveY_rate hH (by grind) heps,
    evolveY_zero_width hH ht,
    fun target => evolveY_driven hH (by grind)⟩

/-- With retention strictly between zero and one, every positive tolerance is met,
and finite arrival requires starting at equilibrium. Any rational target column
is attained in one driven step by a unique rational source. -/
theorem atmosphere_attainment
    {H sigma e0 s c0 eps : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he0 : 0 < e0) (he1 : e0 ≤ 1)
    (hr : 0 < retention H sigma e0) (heps : 0 < eps)
    {t : Nat} :
    (evolveC H sigma e0 s c0 t
        = columnStar H sigma e0 s
      ↔ c0 = columnStar H sigma e0 s)
      ∧ (∃ n : Nat,
          absR (evolveC H sigma e0 s c0 n
            - columnStar H sigma e0 s) < eps)
      ∧ (∀ target : Rat, ∃ src : Rat,
          stepC H sigma e0 src c0 = target
            ∧ ∀ src' : Rat,
              stepC H sigma e0 src' c0 = target
                → src' = src) := by
  refine ⟨evolveC_eq_star_iff hH hs he0 hr,
    evolveC_rate hH hs he0 he1 heps, ?_⟩
  intro target
  obtain ⟨src, hsrc⟩ := evolveC_driven
    (H := H) (sigma := sigma) (e0 := e0) (c := c0)
    (target := target)
  refine ⟨src, hsrc, ?_⟩
  intro src' h'
  have e1 := evolveC_driven_unique h'
  have e2 := evolveC_driven_unique hsrc
  grind

/-- At positive baseline per-step escape fraction in the physical range, larger
nonnegative width lowers per-step escape and raises retention. It strictly
increases the equilibrium column at positive source and the retained column
after positive time at zero source and positive initial column. -/
theorem retention_comparison
    {H s1 s2 e0 s c0 : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h12 : s1 < s2) (he0 : 0 < e0)
    (he1 : e0 ≤ 1) (hsrc : 0 < s) (hc0 : 0 < c0)
    {t : Nat} (ht : 0 < t) :
    escapeFrac H s2 e0 < escapeFrac H s1 e0
      ∧ retention H s1 e0 < retention H s2 e0
      ∧ columnStar H s1 e0 s < columnStar H s2 e0 s
      ∧ evolveC H s1 e0 0 c0 t
        < evolveC H s2 e0 0 c0 t := by
  exact ⟨escapeFrac_strict_anti hH h1 h12 he0,
    retention_strict_mono hH h1 h12 he0,
    columnStar_strict_mono hH h1 h12 he0 hsrc,
    evolveC_no_source_mono hH h1 h12 he0 he1 hc0 ht⟩

/-- The finite unweighted sum of the layer densities equals surface density
times effective height over width times one minus the profile ratio power.
It is bounded by surface density times effective height over width. -/
theorem layer_profile_column
    {H sigma rho0 : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (hr : 0 ≤ rho0) (n : Nat) :
    sumR (layerDensity H sigma rho0) n
        = rho0 * (effHeight H sigma / sigma)
          * (1 - powR (yStar H sigma) n)
      ∧ sumR (layerDensity H sigma rho0) n
        ≤ rho0 * (effHeight H sigma / sigma)
      ∧ (∀ k : Nat, 0 ≤ layerDensity H sigma rho0 k) := by
  exact ⟨layer_column_sum hH hs n,
    layer_column_bound hH hs hr n,
    fun k => layerDensity_nonneg hH (by grind) hr k⟩

end

end LeanPool.GravityHesitanceAtmosphere
