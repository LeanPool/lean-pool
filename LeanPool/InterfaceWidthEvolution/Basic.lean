/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.BoundaryScatter
public import LeanPool.BounceInterface.Interface
public import LeanPool.CoupledWaveReflection.Interface
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs

/-! # The scalar interface filter

The model takes a nonnegative rational input `q = k * w`. Its one internal
amplitude steps from `x` to `(q * x + a) / (1 + q)` under incident amplitude
`a`. The sharp coefficients multiply this updated amplitude, using the
matching from CoupledWaveReflection and flux laws from BounceInterface. The retention factor is
`q / (1 + q)`. The project establishes the filter's causal responses and
its exact energy balance with storage and dissipation.

The sharp coefficients apply at every width. The static attenuation factor
comes from BounceInterface. The zero-state spike attains that factor on
its peak, `1 / (1 + q)` and its train energy by `1 / (1 + 2 * q)`.
The initialized alternating orbit has the latter amplitude factor. A
constant stream at its equilibrium retains the full sharp output. Whether
a physical graded interface realizes this discrete filter remains open.
-/

namespace LeanPool.InterfaceWidthEvolution

public section

open scoped BigOperators

/-! ## Rational helpers

Core `Rat` plus `grind` handles linear and field arithmetic
once nonzero denominators are supplied; sign facts about
products, squares, and absolute values are supplied
explicitly, once, here.
-/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nonneg a
  have h2 : a * a ≠ 0 := by
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h3 => exact h h3
    | inr h3 => exact h h3
  grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem div_lt_one_of_lt_of_pos
    {a b : Rat} (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [Rat.div_lt_iff hb]
  grind

theorem div_lt_div_iff_cross {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  constructor
  · intro h
    have h2 := (Rat.mul_lt_mul_left hd).mpr h
    have hd' : d ≠ 0 := by grind
    have e : d * (c / d * b) = c * b := by grind
    rw [e] at h2
    grind
  · intro h
    apply (Rat.mul_lt_mul_left hd).mp
    have hd' : d ≠ 0 := by grind
    have e : d * (c / d * b) = c * b := by grind
    rw [e]
    grind

theorem div_le_div_of_cross_le {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  by_cases hc : a / b ≤ c / d
  · exact hc
  · exfalso
    have h1 : c / d < a / b := by grind
    have h2 := (div_lt_div_iff_cross hd hb).mp h1
    grind

theorem div_lt_div_of_cross_lt {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : a / b < c / d :=
  (div_lt_div_iff_cross hb hd).mpr h

/-! ## Standard absolute values, powers and finite sums -/

/-- The ordinary rational power used for retention over a discrete time interval. -/
abbrev powR (r : Rat) (n : Nat) : Rat := r ^ n

theorem powR_zero (r : Rat) : powR r 0 = 1 := pow_zero r

theorem powR_succ (r : Rat) (n : Nat) :
    powR r (n + 1) = r * powR r n :=
  pow_succ' r n

theorem powR_le_one {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (n : Nat) : powR r n ≤ 1 :=
  pow_le_one₀ (n := n) hr0 hr1

theorem powR_lt_one {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {n : Nat} (hn : 0 < n) : powR r n < 1 :=
  pow_lt_one₀ hr0 hr1 (Nat.ne_of_gt hn)

theorem powR_sq (r : Rat) (n : Nat) :
    powR r n * powR r n = powR (r * r) n :=
  (mul_pow r r n).symm

/-- Finite sum of a stream over the first `n` steps. -/
abbrev sumR (f : Nat → Rat) (n : Nat) : Rat := ∑ t ∈ Finset.range n, f t

theorem sumR_zero (f : Nat → Rat) : sumR f 0 = 0 :=
  Finset.sum_range_zero f

theorem sumR_succ (f : Nat → Rat) (n : Nat) :
    sumR f (n + 1) = sumR f n + f n :=
  Finset.sum_range_succ f n

theorem sumR_nonneg {f : Nat → Rat}
    (hf : ∀ t, 0 ≤ f t) (n : Nat) : 0 ≤ sumR f n :=
  Finset.sum_nonneg fun t _ => hf t

theorem sumR_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumR (fun t => c * f t) n = c * sumR f n :=
  (Finset.mul_sum _ _ _).symm

theorem sumR_ext {f g : Nat → Rat}
    (h : ∀ t, f t = g t) (n : Nat) :
    sumR f n = sumR g n :=
  Finset.sum_congr rfl fun t _ => h t

/-- Geometric sum written with the positive denominator for a retention factor below one. -/
theorem sumR_powR {r : Rat} (hr : r ≠ 1) (n : Nat) :
    sumR (fun t => powR r t) n
      = (1 - powR r n) / (1 - r) := by
  have denominator : 1 - r ≠ 0 := by grind
  exact (eq_div_iff denominator).2 (geom_sum_mul_neg r n)

/-! ## Sharp matching from the pooled interface laws

The two-sided outgoing amplitudes combine the existing left- and
right-incidence coefficients by linearity.
-/

/-- Sharp reflection coefficient from the left, from BounceInterface. -/
@[expose] def reflCoeff (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.reflect zL zR

/-- Sharp transmission coefficient from the left, from BounceInterface. -/
@[expose] def transCoeff (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.transmit zL zR

/-- Outgoing amplitude into the left medium under incidence from both sides. -/
@[expose] def matchL (zL zR a d : Rat) : Rat :=
  LeanPool.CoupledWaveReflection.outL zL zR a d

/-- Outgoing amplitude into the right medium under incidence from both sides. -/
@[expose] def matchR (zL zR a d : Rat) : Rat :=
  LeanPool.CoupledWaveReflection.outR zL zR a d

/-- The filter uses the landed one-sided reflection coefficient. -/
theorem reflCoeff_eq_bounce_reflect (zL zR : Rat) :
    reflCoeff zL zR = LeanPool.BounceInterface.reflect zL zR := rfl

theorem match_pressure {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    a + matchL zL zR a d = matchR zL zR a d + d :=
  LeanPool.CoupledWaveReflection.out_pressure_match (by grind) a d

theorem match_velocity {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    (a - matchL zL zR a d) / zL
      = (matchR zL zR a d - d) / zR :=
  LeanPool.CoupledWaveReflection.out_velocity_match hL hR a d

theorem match_unique {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d b c : Rat)
    (hp : a + b = c + d)
    (hv : (a - b) / zL = (c - d) / zR) :
    b = matchL zL zR a d ∧ c = matchR zL zR a d :=
  LeanPool.CoupledWaveReflection.out_unique hL hR hp hv

theorem matchL_one_sided {zL zR : Rat} (a : Rat) :
    matchL zL zR a 0 = reflCoeff zL zR * a :=
  LeanPool.CoupledWaveReflection.outL_one_sided a

theorem matchR_one_sided {zL zR : Rat} (a : Rat) :
    matchR zL zR a 0 = transCoeff zL zR * a :=
  LeanPool.CoupledWaveReflection.outR_one_sided a

theorem trans_eq_one_add_refl {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR = 1 + reflCoeff zL zR := by
  exact LeanPool.BounceInterface.transmit_eq_one_add_reflect zL zR (by grind)

theorem refl_abs_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    abs (reflCoeff zL zR) < 1 := by
  exact abs_lt.mpr (LeanPool.BounceInterface.reflect_mem zL zR hL hR)

theorem refl_sq_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR * reflCoeff zL zR < 1 := by
  have h1 := refl_abs_lt_one hL hR
  have h2 := abs_nonneg (reflCoeff zL zR)
  have h3 : abs (reflCoeff zL zR)
      * abs (reflCoeff zL zR) < 1 * 1 := by
    have h4 : 0 < (1 - abs (reflCoeff zL zR))
        * (1 + abs (reflCoeff zL zR)) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  rw [abs_mul_abs_self] at h3
  grind

theorem trans_pos {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < transCoeff zL zR := by
  exact LeanPool.BounceInterface.transmit_pos zL zR hL hR

theorem trans_lt_two {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR < 2 := by
  exact LeanPool.BounceInterface.transmit_lt_two zL zR hL hR

theorem refl_pos_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < reflCoeff zL zR ↔ zL < zR := by
  exact LeanPool.BounceInterface.reflect_pos_iff zL zR hL hR

theorem refl_neg_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR < 0 ↔ zR < zL := by
  exact LeanPool.BounceInterface.reflect_neg_iff zL zR hL hR

theorem refl_eq_zero_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR = 0 ↔ zL = zR := by
  exact LeanPool.BounceInterface.reflect_eq_zero_iff zL zR hL hR

theorem trans_eq_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR = 1 ↔ zL = zR := by
  rw [trans_eq_one_add_refl hL hR]
  constructor
  · intro h
    have h1 : reflCoeff zL zR = 0 := by grind
    exact (refl_eq_zero_iff hL hR).mp h1
  · intro h
    have h1 : reflCoeff zL zR = 0 :=
      (refl_eq_zero_iff hL hR).mpr h
    grind

/-- Sharp outgoing flux identity: reflected plus transmitted
flux equals incident flux at a sharp interface.
-/
theorem sharp_flux_identity {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    (reflCoeff zL zR * a) * (reflCoeff zL zR * a) / zL
      + (transCoeff zL zR * a)
          * (transCoeff zL zR * a) / zR
      = a * a / zL := by
  have h := LeanPool.BounceInterface.energy_conservation_of_sum_ne_zero zL zR (by grind)
  unfold LeanPool.BounceInterface.reflectedEnergy LeanPool.BounceInterface.transmittedEnergy at h
  simp only [reflCoeff, transCoeff]
  have hLeft : zL ≠ 0 := by grind
  have hRight : zR ≠ 0 := by grind
  grind

theorem sharp_coeff_flux_identity {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflCoeff zL zR * reflCoeff zL zR / zL
      + transCoeff zL zR * transCoeff zL zR / zR
      = 1 / zL := by
  have h := sharp_flux_identity hL hR 1
  grind

/-- Reflected fraction of incident flux at a sharp
interface.
-/
@[expose] def reflFrac (zL zR : Rat) : Rat :=
  reflCoeff zL zR * reflCoeff zL zR

/-- Transmitted fraction of incident flux. -/
@[expose] def transFrac (zL zR : Rat) : Rat :=
  zL * (transCoeff zL zR * transCoeff zL zR) / zR

theorem frac_partition {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflFrac zL zR + transFrac zL zR = 1 := by
  have h := LeanPool.BounceInterface.energy_conservation_of_sum_ne_zero zL zR (by grind)
  unfold LeanPool.BounceInterface.reflectedEnergy LeanPool.BounceInterface.transmittedEnergy at h
  simp only [reflFrac, transFrac, reflCoeff, transCoeff]
  grind

theorem reflFrac_nonneg (zL zR : Rat) :
    0 ≤ reflFrac zL zR := sq_nonneg _

theorem reflFrac_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    reflFrac zL zR < 1 := refl_sq_lt_one hL hR

theorem transFrac_pos {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < transFrac zL zR := by
  simp only [transFrac]
  apply div_pos_of_pos_of_pos _ hR
  exact Rat.mul_pos hL
    (sq_pos_of_ne (by
      have h := trans_pos hL hR
      grind))

theorem transFrac_le_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transFrac zL zR ≤ 1 := by
  have h1 := frac_partition hL hR
  have h2 := reflFrac_nonneg zL zR
  grind

/-! ## Width parameter, retention, attenuation factors

Declared parameters are the impedances `zL`, `zR`, the
wavenumber `k`, and the width `w`, all nonnegative with
impedances positive. Only the product `q = k * w` enters
the dynamics.
-/

/-- Dimensionless interface width `q = k * w`. -/
@[expose] def widthParam (k w : Rat) : Rat := k * w

/-- Retention factor of the layer state per step. -/
@[expose] def retention (q : Rat) : Rat := q / (1 + q)

/-- Peak attenuation factor `1 / (1 + q)`. -/
@[expose] def atten (q : Rat) : Rat := LeanPool.BounceInterface.atten q

/-- Train-energy and alternating-stream attenuation
factor `1 / (1 + 2 * q)`.
-/
@[expose] def energyAtten (q : Rat) : Rat :=
  LeanPool.BounceInterface.atten (2 * q)

/-- The peak attenuation factor agrees with the static filter in BounceInterface. -/
theorem atten_eq_bounce_atten (q : Rat) :
    atten q = LeanPool.BounceInterface.atten q := rfl

/-- The train-energy factor is the same BounceInterface
filter at load `2 * q`. -/
theorem energyAtten_eq_bounce_atten (q : Rat) :
    energyAtten q
      = LeanPool.BounceInterface.atten (2 * q) := rfl

/-- The attained peak coefficient equals BounceInterface's
static effective bounce `rEff` at ratio `zR / zL` and load
`q`. This coefficient is attained in the first step of the spike train. -/
theorem reflCoeff_mul_atten_eq_bounce_rEff
    {zL zR q : Rat} (hL : 0 < zL) :
    reflCoeff zL zR * atten q
      = LeanPool.BounceInterface.rEff (zR / zL) q := by
  rw [reflCoeff_eq_bounce_reflect, LeanPool.BounceInterface.reflect_eq_bounce,
    LeanPool.BounceInterface.bounce_eq_rFromZRatio zR zL (by grind)]
  rfl

theorem widthParam_nonneg {k w : Rat}
    (hk : 0 ≤ k) (hw : 0 ≤ w) :
    0 ≤ widthParam k w :=
  Rat.mul_nonneg hk hw

theorem widthParam_pos {k w : Rat}
    (hk : 0 < k) (hw : 0 < w) :
    0 < widthParam k w :=
  Rat.mul_pos hk hw

theorem widthParam_eq_zero {k w : Rat} :
    widthParam k w = 0 ↔ k = 0 ∨ w = 0 :=
  Rat.mul_eq_zero

theorem one_add_q_pos {q : Rat} (hq : 0 ≤ q) :
    0 < 1 + q := by grind

theorem one_add_q_ne {q : Rat} (hq : 0 ≤ q) :
    (1 + q) ≠ 0 := by grind

theorem retention_nonneg {q : Rat} (hq : 0 ≤ q) :
    0 ≤ retention q :=
  div_nonneg_of_nonneg_of_pos hq (one_add_q_pos hq)

theorem retention_lt_one {q : Rat} (hq : 0 ≤ q) :
    retention q < 1 := by
  simp only [retention]
  exact div_lt_one_of_lt_of_pos (one_add_q_pos hq)
    (by grind)

theorem retention_pos {q : Rat} (hq : 0 < q) :
    0 < retention q :=
  div_pos_of_pos_of_pos hq (one_add_q_pos (by grind))

theorem retention_eq_zero {q : Rat} (hq : 0 ≤ q) :
    retention q = 0 ↔ q = 0 := by
  simp only [retention]
  constructor
  · intro h
    by_cases hne : q = 0
    · exact hne
    · exfalso
      have h2 := congrArg (· * (1 + q)) h
      simp at h2
      have h3 : (1 + q) ≠ 0 := one_add_q_ne hq
      grind
  · intro h
    rw [h]
    grind

theorem atten_pos {q : Rat} (hq : 0 ≤ q) :
    0 < atten q :=
  LeanPool.BounceInterface.atten_pos hq

theorem atten_le_one {q : Rat} (hq : 0 ≤ q) :
    atten q ≤ 1 :=
  LeanPool.BounceInterface.atten_le_one hq

theorem atten_lt_one {q : Rat} (hq : 0 < q) :
    atten q < 1 :=
  LeanPool.BounceInterface.atten_lt_one hq

theorem atten_eq_one {q : Rat} (hq : 0 ≤ q) :
    atten q = 1 ↔ q = 0 := by
  constructor
  · intro h
    by_cases hne : q = 0
    · exact hne
    · exfalso
      have h1 : atten q < 1 :=
        atten_lt_one (by grind)
      grind
  · intro h
    simp only [atten, LeanPool.BounceInterface.atten]
    rw [h]
    grind

theorem energyAtten_pos {q : Rat} (hq : 0 ≤ q) :
    0 < energyAtten q :=
  atten_pos (show 0 ≤ 2 * q from by grind)

theorem energyAtten_le_one {q : Rat} (hq : 0 ≤ q) :
    energyAtten q ≤ 1 :=
  atten_le_one (show 0 ≤ 2 * q from by grind)

theorem energyAtten_lt_one {q : Rat} (hq : 0 < q) :
    energyAtten q < 1 :=
  atten_lt_one (show 0 < 2 * q from by grind)

theorem energyAtten_le_atten {q : Rat} (hq : 0 ≤ q) :
    energyAtten q ≤ atten q := by
  simp only [energyAtten, atten, LeanPool.BounceInterface.atten]
  apply div_le_div_of_cross_le (by grind) (one_add_q_pos hq)
  grind

theorem retention_add_atten {q : Rat} (hq : 0 ≤ q) :
    retention q + atten q = 1 := by
  simp only [retention, atten, LeanPool.BounceInterface.atten]
  have h : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem one_sub_retention {q : Rat} (hq : 0 ≤ q) :
    1 - retention q = atten q := by
  have h := retention_add_atten hq
  grind

theorem retention_eq_one_sub_atten {q : Rat}
    (hq : 0 ≤ q) :
    retention q = 1 - atten q := by
  have h := retention_add_atten hq
  grind

/-- The train-energy identity behind the energy
attenuation factor: `(1 + q)^2 * (1 - retention^2)`
equals `1 + 2 * q`.
-/
theorem train_energy_denominator {q : Rat}
    (hq : 0 ≤ q) :
    (1 + q) * (1 + q)
        * (1 - retention q * retention q)
      = 1 + 2 * q := by
  simp only [retention]
  have h : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem atten_sq_div_one_sub_retention_sq {q : Rat}
    (hq : 0 ≤ q) :
    atten q * atten q
        / (1 - retention q * retention q)
      = energyAtten q := by
  simp only [atten, retention, energyAtten, LeanPool.BounceInterface.atten]
  have h1 : (1 + q) ≠ 0 := one_add_q_ne hq
  have h2 : (1 + 2 * q) ≠ 0 := by grind
  grind

theorem atten_anti_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 ≤ q2) :
    atten q2 ≤ atten q1 := by
  rw [atten_eq_bounce_atten, atten_eq_bounce_atten]
  by_cases hlt : q1 < q2
  · have := LeanPool.BounceInterface.atten_anti h1 hlt
    grind
  · have heq : q1 = q2 := by grind
    rw [heq]

theorem atten_strict_anti_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 < q2) :
    atten q2 < atten q1 :=
  LeanPool.BounceInterface.atten_anti h1 h

theorem energyAtten_anti_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 ≤ q2) :
    energyAtten q2 ≤ energyAtten q1 :=
  atten_anti_mono (show 0 ≤ 2 * q1 from by grind) (show 2 * q1 ≤ 2 * q2 from by grind)

theorem retention_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 ≤ q2) :
    retention q1 ≤ retention q2 := by
  have ha := atten_anti_mono h1 h
  have e1 := retention_add_atten h1
  have e2 := retention_add_atten (by grind : 0 ≤ q2)
  grind

theorem retention_strict_mono {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h : q1 < q2) :
    retention q1 < retention q2 := by
  have ha := atten_strict_anti_mono h1 h
  have e1 := retention_add_atten h1
  have e2 := retention_add_atten (by grind : 0 ≤ q2)
  grind

/-- Recovery of `q` from the retention factor. -/
theorem q_of_retention {q : Rat} (hq : 0 ≤ q) :
    retention q / (1 - retention q) = q := by
  simp only [retention]
  have h1 : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

/-- Recovery of `q` from the attenuation factor. -/
theorem q_of_atten {q : Rat} (hq : 0 ≤ q) :
    1 / atten q - 1 = q := by
  simp only [atten, LeanPool.BounceInterface.atten]
  have h1 : (1 + q) ≠ 0 := one_add_q_ne hq
  grind

theorem atten_injective {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (h : atten q1 = atten q2) : q1 = q2 := by
  have e1 := q_of_atten h1
  have e2 := q_of_atten h2
  rw [h] at e1
  grind

theorem retention_injective {q1 q2 : Rat}
    (h1 : 0 ≤ q1) (h2 : 0 ≤ q2)
    (h : retention q1 = retention q2) : q1 = q2 := by
  have e1 := q_of_retention h1
  have e2 := q_of_retention h2
  rw [h] at e1
  grind

end

end LeanPool.InterfaceWidthEvolution
