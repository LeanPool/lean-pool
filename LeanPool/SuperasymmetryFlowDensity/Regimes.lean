/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SuperasymmetryFlowDensity.Evolution

/-! # Gain regimes, positivity, swap and scaling

Critical gain balances in one step. Above it the
imbalance flips sign; at twice critical its magnitude
is preserved; above that it grows strictly. Inside
the unit gain interval nonnegative initial densities stay nonnegative
for positive flow rates.
Swapping sectors negates every asymmetry and
commutes with evolution; common scaling preserves
balance, one-sided flow scaling breaks it. No added
numbers.
-/

namespace LeanPool.SuperasymmetryFlowDensity

public section

theorem step_imbalance_sign_preserved
    {g x y u v : Rat} (huv : u + v ≠ 0)
    (_hg0 : 0 < g) (hg1 : g < 1)
    (hi : imbalance x y u v ≠ 0) :
    0 < imbalance (step g u v (x, y)).1
          (step g u v (x, y)).2 u v
        * imbalance x y u v := by
  rw [step_imbalance huv (x, y)]
  have h1 : 0 < (1 - g)
      * (imbalance x y u v * imbalance x y u v) :=
    Rat.mul_pos (by grind) (sq_pos hi)
  grind

theorem step_imbalance_abs_shrinks
    {g x y u v : Rat} (huv : u + v ≠ 0)
    (hg0 : 0 < g) (hg1 : g < 1)
    (hi : imbalance x y u v ≠ 0) :
    absR (imbalance (step g u v (x, y)).1
        (step g u v (x, y)).2 u v)
      < absR (imbalance x y u v) := by
  rw [step_imbalance huv (x, y), absR_mul]
  have h1 : absR (1 - g) = 1 - g :=
    absR_of_nonneg (by grind)
  rw [h1]
  have h2 : 0 < absR (imbalance x y u v) :=
    absR_pos hi
  have h3 := (Rat.mul_lt_mul_right h2).mpr
    (show 1 - g < 1 by grind)
  grind

theorem step_fst_convex {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).1
      = (1 - g) * x + g * eqX x y u v := by
  have h := step_fst_sub_eqX (g := g) (x := x)
    (y := y) (u := u) (v := v) huv
  grind

theorem step_snd_convex {g x y u v : Rat}
    (huv : u + v ≠ 0) :
    (step g u v (x, y)).2
      = (1 - g) * y + g * eqY x y u v := by
  have h := step_snd_sub_eqY (g := g) (x := x)
    (y := y) (u := u) (v := v) huv
  grind

theorem step_nonneg {g x y u v : Rat}
    (hu : 0 < u) (hv : 0 < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 ≤ (step g u v (x, y)).1
      ∧ 0 ≤ (step g u v (x, y)).2 := by
  have huv : u + v ≠ 0 := by grind
  rw [step_fst_convex huv, step_snd_convex huv]
  have heqx : 0 ≤ eqX x y u v := by
    unfold eqX
    exact div_nonneg_of_nonneg_of_pos
      (Rat.mul_nonneg (by grind) (by grind))
      (by grind)
  have heqy : 0 ≤ eqY x y u v := by
    unfold eqY
    exact div_nonneg_of_nonneg_of_pos
      (Rat.mul_nonneg (by grind) (by grind))
      (by grind)
  constructor
  · have h1 := Rat.mul_nonneg
      (show (0 : Rat) ≤ 1 - g by grind) hx
    have h2 := Rat.mul_nonneg hg0 heqx
    grind
  · have h1 := Rat.mul_nonneg
      (show (0 : Rat) ≤ 1 - g by grind) hy
    have h2 := Rat.mul_nonneg hg0 heqy
    grind

theorem evolve_nonneg {g x y u v : Rat}
    (hu : 0 < u) (hv : 0 < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n : Nat) :
    0 ≤ (evolve g u v (x, y) n).1
      ∧ 0 ≤ (evolve g u v (x, y) n).2 := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ k ih =>
    rw [evolve_succ]
    have hpair :
        step g u v (evolve g u v (x, y) k)
          = step g u v
            ((evolve g u v (x, y) k).1,
              (evolve g u v (x, y) k).2) := by
      grind
    rw [hpair]
    exact step_nonneg hu hv ih.1 ih.2 hg0 hg1

theorem step_deviation_abs_le {g x y u v : Rat}
    (huv : u + v ≠ 0)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    absR ((step g u v (x, y)).1 - eqX x y u v)
      ≤ absR (x - eqX x y u v) := by
  rw [step_fst_sub_eqX huv, absR_mul]
  have h1 : absR (1 - g) = 1 - g :=
    absR_of_nonneg (by grind)
  rw [h1]
  have h2 := absR_nonneg (x - eqX x y u v)
  have h3 := Rat.mul_le_mul_of_nonneg_right
    (show 1 - g ≤ 1 by grind) h2
  grind

theorem step_swap (g x y u v : Rat) :
    step g v u (y, x)
      = ((step g u v (x, y)).2,
          (step g u v (x, y)).1) := by
  unfold step imbalance
  by_cases h : u + v = 0
  · have h2 : v + u = 0 := by grind
    rw [h, h2]
    grind
  · have h2 : v + u ≠ 0 := by grind
    grind

theorem evolve_swap (g x y u v : Rat) (n : Nat) :
    evolve g v u (y, x) n
      = ((evolve g u v (x, y) n).2,
          (evolve g u v (x, y) n).1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, evolve_succ, ih]
    have hpair :
        step g u v (evolve g u v (x, y) k)
          = step g u v
            ((evolve g u v (x, y) k).1,
              (evolve g u v (x, y) k).2) := by
      grind
    rw [hpair]
    exact step_swap g _ _ u v

theorem imbalance_density_scale
    (lam x y u v : Rat) :
    imbalance (lam * x) (lam * y) u v
      = lam * imbalance x y u v := by
  unfold imbalance
  grind

theorem imbalance_flow_scale
    (mu x y u v : Rat) :
    imbalance x y (mu * u) (mu * v)
      = mu * imbalance x y u v := by
  unfold imbalance
  grind

theorem densAsym_density_scale {lam x y : Rat}
    (hlam : lam ≠ 0) (hxy : x + y ≠ 0) :
    densAsym (lam * x) (lam * y)
      = densAsym x y := by
  unfold densAsym
  grind

theorem flowAsym_flow_scale {mu u v : Rat}
    (hmu : mu ≠ 0) (huv : u + v ≠ 0) :
    flowAsym (mu * u) (mu * v)
      = flowAsym u v := by
  unfold flowAsym
  grind

theorem eqX_density_scale {lam x y u v : Rat}
    (_huv : u + v ≠ 0) :
    eqX (lam * x) (lam * y) u v
      = lam * eqX x y u v := by
  unfold eqX
  grind

theorem one_sided_flow_scale_breaks
    {mu x y u v : Rat} (hx : 0 < x) (hu : 0 < u)
    (hbal : imbalance x y u v = 0)
    (hmu : mu ≠ 1) :
    imbalance x y (mu * u) v ≠ 0 := by
  unfold imbalance at hbal ⊢
  intro h
  have h1 : (mu - 1) * (x * u) = 0 := by grind
  have h2 : x * u ≠ 0 := by
    have := Rat.mul_pos hx hu
    grind
  grind

/-! ## Main declarations: regimes -/

/-- Critical and unstable regimes: frozen at zero
gain; sign preserved and magnitude shrunk below
critical; one-step balance at critical gain; sign
flip above it; magnitude preserved at twice
critical; strict growth above that. -/
theorem critical_and_unstable_regimes
    {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (hi : imbalance x y u v ≠ 0) :
    (g = 0 → step g u v (x, y) = (x, y))
      ∧ (0 < g → g < 1
          → 0 < imbalance (step g u v (x, y)).1
                (step g u v (x, y)).2 u v
              * imbalance x y u v
            ∧ absR (imbalance
                (step g u v (x, y)).1
                (step g u v (x, y)).2 u v)
              < absR (imbalance x y u v))
      ∧ (g = 1
          → imbalance (step g u v (x, y)).1
              (step g u v (x, y)).2 u v = 0
            ∧ (step g u v (x, y)).1 = eqX x y u v
            ∧ (step g u v (x, y)).2 = eqY x y u v)
      ∧ (1 < g
          → imbalance (step g u v (x, y)).1
                (step g u v (x, y)).2 u v
              * imbalance x y u v < 0)
      ∧ (g = 2
          → absR (imbalance (step g u v (x, y)).1
              (step g u v (x, y)).2 u v)
            = absR (imbalance x y u v))
      ∧ (2 < g
          → absR (imbalance x y u v)
            < absR (imbalance
                (step g u v (x, y)).1
                (step g u v (x, y)).2 u v)) := by
  have huv : u + v ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hg
    unfold step
    rw [hg]
    grind
  · intro hg0 hg1
    exact ⟨step_imbalance_sign_preserved
        huv hg0 hg1 hi,
      step_imbalance_abs_shrinks huv hg0 hg1 hi⟩
  · intro hg
    rw [hg]
    refine ⟨?_, ?_, ?_⟩
    · rw [step_imbalance huv (x, y)]
      grind
    · have h := step_fst_sub_eqX (g := 1)
        (x := x) (y := y) (u := u) (v := v) huv
      grind
    · have h := step_snd_sub_eqY (g := 1)
        (x := x) (y := y) (u := u) (v := v) huv
      grind
  · intro hg
    rw [step_imbalance huv (x, y)]
    have h1 : (1 - g)
        * (imbalance x y u v
            * imbalance x y u v) < 0 := by
      have hpos := sq_pos hi
      have h2 := (Rat.mul_lt_mul_right hpos).mpr
        (show 1 - g < 0 by grind)
      grind
    grind
  · intro hg
    rw [hg, step_imbalance huv (x, y), absR_mul]
    have h1 : absR (1 - 2) = 1 := by
      unfold absR
      grind
    rw [h1]
    grind
  · intro hg
    rw [step_imbalance huv (x, y), absR_mul]
    have h1 : absR (1 - g) = g - 1 := by
      unfold absR
      split <;> grind
    rw [h1]
    have h2 : 0 < absR (imbalance x y u v) :=
      absR_pos hi
    have h3 := (Rat.mul_lt_mul_right h2).mpr
      (show 1 < g - 1 by grind)
    grind

/-- Positivity and bounds: inside the unit gain
interval the step is a convex combination toward
equilibrium, densities stay nonnegative at every
time, deviation never grows, and neither sector
exceeds the conserved total. -/
theorem positivity_and_bounds
    {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n : Nat) :
    (step g u v (x, y)).1
        = (1 - g) * x + g * eqX x y u v
      ∧ (step g u v (x, y)).2
          = (1 - g) * y + g * eqY x y u v
      ∧ 0 ≤ (evolve g u v (x, y) n).1
      ∧ 0 ≤ (evolve g u v (x, y) n).2
      ∧ absR ((step g u v (x, y)).1
            - eqX x y u v)
          ≤ absR (x - eqX x y u v)
      ∧ (evolve g u v (x, y) n).1 ≤ x + y
      ∧ (evolve g u v (x, y) n).2 ≤ x + y := by
  have huv : u + v ≠ 0 := by grind
  have hnn := evolve_nonneg hu hv hx hy hg0 hg1 n
  have htot := evolve_total g u v (x, y) n
  exact ⟨step_fst_convex huv, step_snd_convex huv,
    hnn.1, hnn.2,
    step_deviation_abs_le huv hg0 hg1,
    by grind, by grind⟩

/-- Swap and scaling symmetry: swapping sectors
negates imbalance and both asymmetries and commutes
with step and evolution. Common density scaling and
common flow scaling scale imbalance and preserve
balance and asymmetries; one-sided flow scaling
breaks balance. -/
theorem swap_and_scaling_symmetry
    {g x y u v lam mu : Rat}
    (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (n : Nat) :
    imbalance y x v u = -imbalance x y u v
      ∧ densAsym y x = -densAsym x y
      ∧ flowAsym v u = -flowAsym u v
      ∧ step g v u (y, x)
          = ((step g u v (x, y)).2,
              (step g u v (x, y)).1)
      ∧ evolve g v u (y, x) n
          = ((evolve g u v (x, y) n).2,
              (evolve g u v (x, y) n).1)
      ∧ imbalance (lam * x) (lam * y) u v
          = lam * imbalance x y u v
      ∧ imbalance x y (mu * u) (mu * v)
          = mu * imbalance x y u v
      ∧ (imbalance (lam * x) (lam * y) u v = 0
          ↔ imbalance x y u v = 0)
      ∧ (imbalance x y (mu * u) (mu * v) = 0
          ↔ imbalance x y u v = 0)
      ∧ densAsym (lam * x) (lam * y)
          = densAsym x y
      ∧ flowAsym (mu * u) (mu * v)
          = flowAsym u v
      ∧ eqX (lam * x) (lam * y) u v
          = lam * eqX x y u v
      ∧ (imbalance x y u v = 0 → mu ≠ 1
          → imbalance x y (mu * u) v ≠ 0) := by
  have hxy : x + y ≠ 0 := by grind
  have huv : u + v ≠ 0 := by grind
  refine ⟨imbalance_swap x y u v,
    densAsym_swap x y, flowAsym_swap u v,
    step_swap g x y u v, evolve_swap g x y u v n,
    imbalance_density_scale lam x y u v,
    imbalance_flow_scale mu x y u v, ?_, ?_,
    densAsym_density_scale hlam hxy,
    flowAsym_flow_scale hmu huv,
    eqX_density_scale huv, ?_⟩
  · rw [imbalance_density_scale]
    constructor
    · intro h
      by_cases hi : imbalance x y u v = 0
      · exact hi
      · exfalso
        grind
    · intro h
      rw [h]
      grind
  · rw [imbalance_flow_scale]
    constructor
    · intro h
      by_cases hi : imbalance x y u v = 0
      · exact hi
      · exfalso
        grind
    · intro h
      rw [h]
      grind
  · intro hbal hmu1
    exact one_sided_flow_scale_breaks
      hx hu hbal hmu1
