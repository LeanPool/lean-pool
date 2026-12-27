/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import LeanPool.BounceInterface.BoundaryScatter
public import LeanPool.BounceInterface.Interface

/-! # Gravitational hesitance, atmosphere, and light bounce

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
relations and the specified dynamics. The only numerals
are the structural ones already inside those known
relations (the escape relation carries its own factor).

Joe's candidate, stated plainly: gravity hesitates at
the planet boundary across a width `sigma`. Inside
that width the effective gravity fraction relaxes to
`H / (H + sigma)`, where `H` is the declared scale
height, so the atmosphere sees an effective scale
height `H + sigma` and is held more strongly. The same
hesitance shows as a difference between the mass the
surface gravity reports and the mass an outside orbit
reports. Light bouncing off the same boundary is
attenuated across the same width, which gives an
independent channel that can identify `sigma`.

Known relations used as declared inputs, in units
where the thermal constant is absorbed into `T`:
scale height `H = T / (m * g)`, surface gravity
`g = G * M / (R * R)`, Jeans parameter
`lambda = G * M * m / (T * R)`, escape speed squared
`2 * G * M / R`, thermal speed squared `T / m`.
These relations give `lambda = R / H`. At fixed inputs, the baseline scale
height, Jeans parameter, and squared escape speed are independent of width.
With known positive scale height, the equilibrium gravity fraction can
recover the width, as can the mass difference and a calibrated light bounce
under their respective hypotheses.

The sharp light-bounce coefficient and the width
attenuation filter are BounceInterface's
`reflect`/`atten`/`rEff`, imported and reused, not
re-derived. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 Lean source. Exact `Rat` throughout; no
square root or floating point.
-/

namespace LeanPool.GravityHesitanceAtmosphere

public section

/-! ## Rational helpers -/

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

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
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

theorem div_le_one_of_le_of_pos
    {a b : Rat} (hb : 0 < b) (h : a ≤ b) : a / b ≤ 1 := by
  by_cases hc : a = b
  · rw [hc]; grind
  · have := div_lt_one_of_lt_of_pos hb
      (show a < b by grind)
    grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n :=
  _root_.exists_nat_gt x

/-! ## Absolute value, powers, sums -/

/-- Absolute value on rationals. -/
abbrev absR (a : Rat) : Rat := |a|

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) : absR a = a := abs_of_nonneg h

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) : absR a = -a := abs_of_nonpos h

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := abs_nonneg a

theorem le_absR (a : Rat) : a ≤ absR a := le_abs_self a

theorem neg_le_absR (a : Rat) : -a ≤ absR a := neg_le_abs a

theorem absR_sq (a : Rat) : absR a * absR a = a * a := abs_mul_abs_self a

theorem absR_mul (a b : Rat) : absR (a * b) = absR a * absR b := abs_mul a b

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := abs_eq_zero

/-- Natural power of a rational. -/
abbrev powR (a : Rat) (n : Nat) : Rat := a ^ n

theorem powR_zero (a : Rat) : powR a 0 = 1 := pow_zero a

theorem powR_succ (a : Rat) (n : Nat) : powR a (n + 1) = a * powR a n := pow_succ' a n

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) : 0 ≤ powR a n := pow_nonneg ha n

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) : 0 < powR a n := pow_pos ha n

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := pow_le_one₀ ha0 ha1

theorem powR_lt_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {n : Nat} (hn : 0 < n) : powR a n < 1 := pow_lt_one₀ ha0 ha1 (Nat.ne_of_gt hn)

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) : powR a n = 0 ↔ a = 0 :=
  pow_eq_zero_iff (Nat.ne_of_gt hn)

theorem powR_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b)
    (n : Nat) : powR a n ≤ powR b n := pow_le_pow_left₀ ha hab n

theorem powR_strict_mono {a b : Rat} (ha : 0 < a) (hab : a < b)
    {n : Nat} (hn : 0 < n) : powR a n < powR b n :=
  pow_lt_pow_left₀ hab ha.le (Nat.ne_of_gt hn)

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n := one_add_mul_le_pow (by grind) n

theorem powR_inv {r : Rat} (_hr0 : 0 < r) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := one_div_pow r n

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by grind
  rw [hbase] at hb
  have hpow : powR (1 / r) n = 1 / powR r n :=
    powR_inv hr0 n
  rw [hpow] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have hnn := nat_cast_nonneg n
    have h := Rat.mul_nonneg hnn hx
    grind
  have hp := powR_pos hr0 n
  have hle : (1 + n * ((1 - r) / r)) * powR r n ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hb
      (by grind : (0 : Rat) ≤ powR r n)
    have e1 : 1 / powR r n * powR r n = 1 := by grind
    grind
  by_cases hc : powR r n
      ≤ 1 / (1 + n * ((1 - r) / r))
  · exact hc
  · exfalso
    have hlt : 1 / (1 + n * ((1 - r) / r)) < powR r n := by
      grind
    rw [Rat.div_lt_iff hden] at hlt
    grind

theorem powR_tendsto_zero {r : Rat} (_hr0 : 0 ≤ r)
    (hr1 : r < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, powR r n < eps := exists_pow_lt_of_lt_one heps hr1

/-- Unweighted sum of a sequence over the initial segment of length `n`. -/
abbrev sumR (f : Nat → Rat) (n : Nat) : Rat := ∑ i ∈ Finset.range n, f i

theorem sumR_zero (f : Nat → Rat) : sumR f 0 = 0 := by simp [sumR]

theorem sumR_succ (f : Nat → Rat) (n : Nat) :
    sumR f (n + 1) = sumR f n + f n := Finset.sum_range_succ f n

theorem geometric_sum {a : Rat} (ha : a ≠ 1) (n : Nat) :
    sumR (fun k => powR a k) n = (1 - powR a n) / (1 - a) := by
  unfold sumR powR
  rw [geom_sum_eq ha]
  have denominator : (1 : Rat) - a ≠ 0 := by grind
  grind

theorem sumR_nonneg {f : Nat → Rat} (hf : ∀ k, 0 ≤ f k) (n : Nat) :
    0 ≤ sumR f n := Finset.sum_nonneg fun k _ => hf k

/-! ## Declared known relations

Inputs only. No values are assigned anywhere in this
project; these are the known relations Joe's rule
allows, and everything else falls out of them. -/

/-- Scale height from declared thermal input `T`
(thermal constant absorbed), particle mass `m`, and
surface gravity `g`: `H = T / (m * g)`. -/
@[expose] def scaleHeight (T m g : Rat) : Rat := T / (m * g)

/-- Surface gravity from declared `G`, planet mass
`M`, and radius `R`. -/
@[expose] def surfaceGravity (G M R : Rat) : Rat :=
  G * M / (R * R)

/-- Jeans parameter from declared inputs. -/
@[expose] def jeansParam (G M m T R : Rat) : Rat :=
  G * M * m / (T * R)

/-- Escape speed squared from declared inputs. The
factor is the one already inside the known relation. -/
@[expose] def escapeSq (G M R : Rat) : Rat :=
  2 * G * M / R

/-- Thermal speed squared from declared inputs. -/
@[expose] def thermalSq (T m : Rat) : Rat := T / m

/-! ## The hesitance quantities

`H` is the declared scale height and `sigma` the
declared hesitance width. Nothing else is added. -/

/-- Hesitance fraction: the share of the boundary
layer that gravity hesitates across. -/
@[expose] def delta (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Effective gravity fraction inside the hesitance
width, relative to the outside value. -/
@[expose] def yStar (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Effective scale height the atmosphere sees. -/
@[expose] def effHeight (H sigma : Rat) : Rat := H + sigma

/-- Mass reported by surface gravity inside the
hesitance width, from declared outside mass `M`. -/
@[expose] def massIn (H sigma M : Rat) : Rat :=
  yStar H sigma * M

/-- Difference between outside mass and the mass
surface gravity reports. -/
@[expose] def massDiff (H sigma M : Rat) : Rat :=
  M - massIn H sigma M

/-- Escape fraction per step: declared baseline escape
fraction `e0` reduced by the effective gravity
fraction. Hesitance holds the atmosphere. -/
@[expose] def escapeFrac (H sigma e0 : Rat) : Rat :=
  e0 * yStar H sigma

/-- Retention fraction per step. -/
@[expose] def retention (H sigma e0 : Rat) : Rat :=
  1 - escapeFrac H sigma e0

/-- Equilibrium atmosphere column under constant
declared source `s` per step. -/
@[expose] def columnStar (H sigma e0 s : Rat) : Rat :=
  s / escapeFrac H sigma e0

/-- Light bounce amplitude off the hesitance boundary:
BounceInterface sharp reflection at declared
impedances `z1`, `z2`, attenuated across the same
width `sigma` at declared wavenumber `k`. -/
@[expose] def lightBounce (z1 z2 k sigma : Rat) : Rat :=
  LeanPool.BounceInterface.reflect z1 z2
    * LeanPool.BounceInterface.atten (k * sigma)

/-! ## Basic facts about the hesitance quantities -/

theorem delta_nonneg {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 ≤ delta H sigma := by
  unfold delta
  exact div_nonneg_of_nonneg_of_pos hs (by grind)

theorem delta_lt_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : delta H sigma < 1 := by
  unfold delta
  exact div_lt_one_of_lt_of_pos (by grind) (by grind)

theorem delta_pos_iff {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < delta H sigma ↔ 0 < sigma := by
  unfold delta
  constructor
  · intro h
    by_cases hs0 : sigma = 0
    · rw [hs0] at h; grind
    · grind
  · intro h
    exact div_pos_of_pos_of_pos h (by grind)

theorem delta_zero {H : Rat} :
    delta H 0 = 0 := by
  unfold delta; grind

theorem yStar_pos {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : 0 < yStar H sigma := by
  unfold yStar
  exact div_pos_of_pos_of_pos hH (by grind)

theorem yStar_le_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) : yStar H sigma ≤ 1 := by
  unfold yStar
  exact div_le_one_of_le_of_pos (by grind) (by grind)

theorem yStar_lt_one_iff {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    yStar H sigma < 1 ↔ 0 < sigma := by
  unfold yStar
  constructor
  · intro h
    by_cases hs0 : sigma = 0
    · rw [hs0] at h; grind
    · grind
  · intro h
    exact div_lt_one_of_lt_of_pos (by grind) (by grind)

theorem yStar_add_delta {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    yStar H sigma + delta H sigma = 1 := by
  unfold yStar delta
  have h : H + sigma ≠ 0 := by grind
  grind

theorem delta_eq_one_sub_yStar {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    delta H sigma = 1 - yStar H sigma := by
  have h := yStar_add_delta hH hs
  grind

theorem effHeight_eq {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    effHeight H sigma = H / yStar H sigma := by
  unfold effHeight yStar
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : H ≠ 0 := by grind
  grind

theorem effHeight_gt {H sigma : Rat} (hs : 0 < sigma) :
    H < effHeight H sigma := by
  unfold effHeight; grind

theorem sigma_eq_of_delta {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    sigma = H * delta H sigma / (1 - delta H sigma) := by
  unfold delta
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : (1 : Rat) - sigma / (H + sigma) ≠ 0 := by
    have hlt := delta_lt_one hH hs
    unfold delta at hlt
    grind
  grind

theorem sigma_eq_of_yStar {H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    sigma = H * (1 - yStar H sigma) / yStar H sigma := by
  unfold yStar
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : H / (H + sigma) ≠ 0 := by
    have := yStar_pos hH hs
    unfold yStar at this
    grind
  grind

theorem delta_injective {H s1 s2 : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h : delta H s1 = delta H s2) : s1 = s2 := by
  have e1 := sigma_eq_of_delta hH h1
  have e2 := sigma_eq_of_delta hH h2
  rw [h] at e1
  grind

theorem delta_strict_mono {H s1 s2 : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h12 : s1 < s2) :
    delta H s1 < delta H s2 := by
  unfold delta
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < H + s1)]
  have h2 : (0 : Rat) < H + s2 := by grind
  have h3 : s1 * (H + s2) < s2 * (H + s1) := by
    have h := (Rat.mul_lt_mul_left hH).mpr h12
    grind
  have h4 : s2 / (H + s2) * (H + s1)
      = s2 * (H + s1) / (H + s2) := by grind
  rw [h4, Rat.lt_div_iff h2]
  grind

theorem yStar_strict_anti {H s1 s2 : Rat} (hH : 0 < H)
    (h1 : 0 ≤ s1) (h12 : s1 < s2) :
    yStar H s2 < yStar H s1 := by
  have hd := delta_strict_mono hH h1 h12
  have e1 := delta_eq_one_sub_yStar hH h1
  have e2 := delta_eq_one_sub_yStar (sigma := s2) hH (by grind)
  grind

theorem massDiff_eq {H sigma M : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    massDiff H sigma M = delta H sigma * M := by
  unfold massDiff massIn
  have h := yStar_add_delta hH hs
  grind

theorem massIn_pos {H sigma M : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hM : 0 < M) :
    0 < massIn H sigma M := by
  unfold massIn
  exact Rat.mul_pos (yStar_pos hH hs) hM

theorem massIn_lt_iff {H sigma M : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hM : 0 < M) :
    massIn H sigma M < M ↔ 0 < sigma := by
  unfold massIn
  constructor
  · intro h
    by_cases hs0 : sigma = 0
    · rw [hs0] at h
      have hy : yStar H 0 = 1 := by
        unfold yStar; grind
      rw [hy] at h; grind
    · grind
  · intro h
    have hy := (yStar_lt_one_iff hH hs).mpr h
    have h2 := (Rat.mul_lt_mul_right hM).mpr hy
    grind

theorem massDiff_div_massIn {H sigma M : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hM : 0 < M) :
    massDiff H sigma M / massIn H sigma M = sigma / H := by
  rw [massDiff_eq hH hs]
  unfold delta massIn yStar
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : H ≠ 0 := by grind
  have h3 : M ≠ 0 := by grind
  grind

theorem escapeFrac_pos {H sigma e0 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e0) :
    0 < escapeFrac H sigma e0 := by
  unfold escapeFrac
  exact Rat.mul_pos he (yStar_pos hH hs)

theorem escapeFrac_le {H sigma e0 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e0) :
    escapeFrac H sigma e0 ≤ e0 := by
  unfold escapeFrac
  have hy := yStar_le_one hH hs
  have h := Rat.mul_le_mul_of_nonneg_left hy
    (by grind : (0 : Rat) ≤ e0)
  grind

theorem escapeFrac_lt_iff {H sigma e0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e0) :
    escapeFrac H sigma e0 < e0 ↔ 0 < sigma := by
  unfold escapeFrac
  constructor
  · intro h
    by_cases hs0 : sigma = 0
    · rw [hs0] at h
      have hy : yStar H 0 = 1 := by
        unfold yStar; grind
      rw [hy] at h; grind
    · grind
  · intro h
    have hy := (yStar_lt_one_iff hH hs).mpr h
    have h2 := (Rat.mul_lt_mul_left he).mpr hy
    grind

theorem retention_lt_one {H sigma e0 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e0) :
    retention H sigma e0 < 1 := by
  unfold retention
  have := escapeFrac_pos hH hs he
  grind

theorem retention_nonneg {H sigma e0 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he0 : 0 < e0) (he1 : e0 ≤ 1) :
    0 ≤ retention H sigma e0 := by
  unfold retention
  have h := escapeFrac_le hH hs he0
  grind

theorem columnStar_eq {H sigma e0 s : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e0) :
    columnStar H sigma e0 s
      = s / e0 * (1 + sigma / H) := by
  unfold columnStar escapeFrac yStar
  have h1 : H + sigma ≠ 0 := by grind
  have h2 : H ≠ 0 := by grind
  have h3 : e0 ≠ 0 := by grind
  grind

theorem columnStar_zero_width {H e0 s : Rat}
    (hH : 0 < H) (he : 0 < e0) :
    columnStar H 0 e0 s = s / e0 := by
  rw [columnStar_eq hH (by grind) he]
  grind

/-! ## Main: known relations fall out -/

/-- Main declaration: from the declared known
relations alone, the Jeans parameter is radius over
scale height, escape squared is twice surface gravity
times radius, and the Jeans parameter is escape
squared over twice thermal squared. No `sigma`
appears: these relations do not determine it. -/
theorem scale_height_jeans_escape_relations
    {G M m T R : Rat} (hG : 0 < G) (hM : 0 < M)
    (hm : 0 < m) (hT : 0 < T) (hR : 0 < R) :
    jeansParam G M m T R
        = R / scaleHeight T m (surfaceGravity G M R)
      ∧ escapeSq G M R
        = 2 * surfaceGravity G M R * R
      ∧ jeansParam G M m T R
        = escapeSq G M R / (2 * thermalSq T m)
      ∧ 0 < scaleHeight T m (surfaceGravity G M R) := by
  unfold jeansParam scaleHeight surfaceGravity escapeSq
    thermalSq
  have h1 : G ≠ 0 := by grind
  have h2 : M ≠ 0 := by grind
  have h3 : m ≠ 0 := by grind
  have h4 : T ≠ 0 := by grind
  have h5 : R ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, ?_⟩
  apply div_pos_of_pos_of_pos hT
  apply Rat.mul_pos hm
  apply div_pos_of_pos_of_pos (Rat.mul_pos hG hM)
  exact Rat.mul_pos hR hR

/-- Main declaration: hesitance is exactly a mass
difference. The mass surface gravity reports is the
outside mass scaled by the effective gravity fraction;
the difference is the hesitance fraction of the
outside mass; difference over reported mass is
`sigma / H`; and `sigma` is recovered from the
hesitance fraction. Positive width iff reported mass
is strictly below outside mass. -/
theorem hesitance_mass_difference
    {H sigma M : Rat} (hH : 0 < H) (hs : 0 ≤ sigma)
    (hM : 0 < M) :
    massIn H sigma M = yStar H sigma * M
      ∧ massDiff H sigma M = delta H sigma * M
      ∧ massDiff H sigma M / massIn H sigma M
        = sigma / H
      ∧ sigma = H * delta H sigma
          / (1 - delta H sigma)
      ∧ (massIn H sigma M < M ↔ 0 < sigma)
      ∧ effHeight H sigma = H / yStar H sigma := by
  exact ⟨rfl, massDiff_eq hH hs,
    massDiff_div_massIn hH hs hM,
    sigma_eq_of_delta hH hs,
    massIn_lt_iff hH hs hM, effHeight_eq hH hs⟩

end

end LeanPool.GravityHesitanceAtmosphere
