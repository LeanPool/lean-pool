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

What the specified evolution attains, and what it
refuses to attain. At positive width the gravity
target and the column equilibrium are approached at
an exact geometric rate and are not reached in finite
steps from off-target starts; that non-attainment is
itself the hesitance signature, because at zero width
the target is reached in one step. A driven source
can force the column to any declared target in one
step, and the required source is explicit. Wider
hesitance retains strictly more atmosphere at every
positive step count.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

theorem evolveY_eq_target_iff {H sigma y0 : Rat}
    (hH : 0 < H) (hs : 0 < sigma) {t : Nat}
    (_ht : 0 < t) :
    evolveY H sigma y0 t = yStar H sigma
      ↔ y0 = yStar H sigma := by
  have heq := evolveY_error (sigma := sigma) hH (by grind) t
    (y0 := y0)
  constructor
  · intro h
    have h0 : powR (delta H sigma) t
        * (y0 - yStar H sigma) = 0 := by
      rw [← heq]; grind
    cases Rat.mul_eq_zero.mp h0 with
    | inl h1 =>
      have hd : 0 < delta H sigma :=
        (delta_pos_iff hH (by grind)).mpr hs
      have hp := powR_pos hd t
      grind
    | inr h1 => grind
  · intro h
    rw [h] at heq
    grind

theorem evolveY_zero_width {H y0 : Rat} (hH : 0 < H)
    {t : Nat} (ht : 0 < t) :
    evolveY H 0 y0 t = yStar H 0 := by
  rw [evolveY_closed hH (by grind) t, delta_zero hH]
  have hp : powR (0 : Rat) t = 0 :=
    (powR_eq_zero_iff ht).mpr rfl
  rw [hp]; grind

theorem evolveY_rate {H sigma y0 eps : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (heps : 0 < eps) :
    ∃ t : Nat,
      absR (evolveY H sigma y0 t - yStar H sigma) < eps := by
  by_cases hy : y0 = yStar H sigma
  · exact ⟨0, by rw [evolveY_zero, hy]; grind [absR]⟩
  · have habs : 0 < absR (y0 - yStar H sigma) := by
      have h1 := absR_nonneg (y0 - yStar H sigma)
      have h2 : absR (y0 - yStar H sigma) ≠ 0 := by
        intro hc
        have := absR_eq_zero.mp hc
        grind
      grind
    obtain ⟨t, ht⟩ := powR_tendsto_zero
      (delta_nonneg hH hs) (delta_lt_one hH hs)
      (show (0 : Rat)
        < eps / absR (y0 - yStar H sigma) from
        div_pos_of_pos_of_pos heps habs)
    refine ⟨t, ?_⟩
    rw [evolveY_abs_error hH hs t]
    have h := (Rat.mul_lt_mul_right habs).mpr ht
    have e : eps / absR (y0 - yStar H sigma)
        * absR (y0 - yStar H sigma) = eps := by grind
    grind

theorem evolveY_driven {H sigma y target : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    ∃ drive : Rat,
      (sigma * y + H * drive) / (H + sigma) = target := by
  refine ⟨(target * (H + sigma) - sigma * y) / H, ?_⟩
  have h1 : H ≠ 0 := by grind
  have h2 : H + sigma ≠ 0 := by grind
  grind

theorem evolveC_eq_star_iff {H sigma e0 s c0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0)
    (_he1 : e0 ≤ 1) (hr : 0 < retention H sigma e0)
    {t : Nat} (_ht : 0 < t) :
    evolveC H sigma e0 s c0 t = columnStar H sigma e0 s
      ↔ c0 = columnStar H sigma e0 s := by
  have heq := evolveC_error hH hs he0 t
    (s := s) (c0 := c0)
  constructor
  · intro h
    have h0 : powR (retention H sigma e0) t
        * (c0 - columnStar H sigma e0 s) = 0 := by
      rw [← heq]; grind
    cases Rat.mul_eq_zero.mp h0 with
    | inl h1 =>
      have hp := powR_pos hr t
      grind
    | inr h1 => grind
  · intro h
    rw [h] at heq
    grind

theorem evolveC_rate {H sigma e0 s c0 eps : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0)
    (he1 : e0 ≤ 1) (heps : 0 < eps) :
    ∃ t : Nat,
      absR (evolveC H sigma e0 s c0 t
        - columnStar H sigma e0 s) < eps := by
  by_cases hc : c0 = columnStar H sigma e0 s
  · exact ⟨0, by rw [evolveC_zero, hc]; grind [absR]⟩
  · have habs : 0
        < absR (c0 - columnStar H sigma e0 s) := by
      have h1 := absR_nonneg
        (c0 - columnStar H sigma e0 s)
      have h2 : absR (c0 - columnStar H sigma e0 s)
          ≠ 0 := by
        intro hc
        have := absR_eq_zero.mp hc
        grind
      grind
    obtain ⟨t, ht⟩ := powR_tendsto_zero
      (retention_nonneg hH hs he0 he1)
      (retention_lt_one hH hs he0)
      (show (0 : Rat)
        < eps / absR (c0 - columnStar H sigma e0 s) from
        div_pos_of_pos_of_pos heps habs)
    refine ⟨t, ?_⟩
    rw [evolveC_abs_error hH hs he0 he1 t]
    have h := (Rat.mul_lt_mul_right habs).mpr ht
    have e : eps / absR (c0 - columnStar H sigma e0 s)
        * absR (c0 - columnStar H sigma e0 s) = eps := by
      grind
    grind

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
  have hr2 : 0 < retention H s2 e0 := by
    unfold retention escapeFrac
    have hy : yStar H s2 < 1 :=
      (yStar_lt_one_iff hH (by grind)).mpr (by grind)
    have hy0 : 0 < yStar H s2 := yStar_pos hH (by grind)
    have hlt : e0 * yStar H s2 < 1 := by
      have h := Rat.mul_le_mul_of_nonneg_right he1
        (by grind : (0 : Rat) ≤ yStar H s2)
      grind
    grind
  by_cases hr1 : retention H s1 e0 = 0
  · rw [hr1]
    have hp : powR (0 : Rat) t = 0 :=
      (powR_eq_zero_iff ht).mpr rfl
    rw [hp]
    have hpos := Rat.mul_pos (powR_pos hr2 t) hc0
    grind
  · have hr1pos : 0 < retention H s1 e0 := by
      have hnn := retention_nonneg hH h1 he0 he1
      grind
    have hr := retention_strict_mono hH h1 h12 he0
    have hpow := powR_strict_mono hr1pos hr ht
    exact (Rat.mul_lt_mul_right hc0).mpr hpow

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
  exact ⟨evolveY_eq_target_iff hH hs ht,
    evolveY_rate hH (by grind) heps,
    evolveY_zero_width hH ht,
    fun target => evolveY_driven hH (by grind)⟩

/-- Main declaration: atmosphere attainment. The
equilibrium column is approached within every
declared tolerance, reached in finite steps only
from equilibrium itself when retention is positive,
and any declared target column is attained in one
driven step by a unique explicit source. -/
theorem atmosphere_attainment
    {H sigma e0 s c0 eps : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he0 : 0 < e0) (he1 : e0 ≤ 1)
    (hr : 0 < retention H sigma e0) (heps : 0 < eps)
    {t : Nat} (ht : 0 < t) :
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
  refine ⟨evolveC_eq_star_iff hH hs he0 he1 hr ht,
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

/-- Main declaration: wider hesitance holds more
atmosphere. Escape fraction strictly falls, retention
strictly rises, equilibrium column strictly rises,
and with no source the retained column after any
positive number of steps is strictly larger at the
wider width. Hesitance can give atmosphere, in
exactly this comparison sense. -/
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

/-- Main declaration: the layer profile column is
exact. Summing the hesitance profile over `n` layers
gives surface density times effective height over
width times one minus the profile ratio power, and
never exceeds surface density times effective height
over width. -/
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
