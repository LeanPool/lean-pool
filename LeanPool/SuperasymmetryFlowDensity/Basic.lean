/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Superasymmetry: symmetry relative to density and flow

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
flux relation and the specified dynamics. No values
are assigned and no data is invented.

Joe's concept, stated plainly: superasymmetry is
symmetry relative to density and flow rate, and the
"super" encompasses both. Two sectors carry densities
`x` and `y` and flow rates `u` and `v`. The known
relation is flux, density times flow rate. The
symmetric state is equal flux, `x * u = y * v`. It is
not equal density: when the flow rates differ, the
balanced densities differ, in exact inverse ratio to
the flow rates, and the apparent density asymmetry
`(x - y) / (x + y)` is exactly the negative of the
flow asymmetry `(u - v) / (u + v)`. Density symmetry
alone is the wrong test, and that is the point of
the package. Distinct from the channel-consensus
packages: here the two sectors are not estimates of
one quantity, they are the two sides of one flux
balance, total density is conserved exactly, and the
equilibrium is forced by the flow rates.

The candidate dynamics is a declared-gain transfer:
each step moves density from the high-flux sector to
the low-flux sector in proportion to the flux
imbalance, conserving the total exactly and
multiplying the imbalance by exactly `1 - g`. Exact
closed forms, asymmetry evolution, dissipation,
attainment, finite-arrival characterization, driven
attainment, critical and unstable regimes,
positivity, swap and scaling symmetry, readout
obstruction, and exact falsification kill criteria
follow.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source.
-/

namespace LeanPool.SuperasymmetryFlowDensity

public section

/-! ## Rational helpers

Plain Lean, no Mathlib import, so the package
compiles with a plain toolchain. Absolute value and
power are defined by recursion and the few facts
needed are proved here.
-/

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem nat_cast_nonneg (n : Nat) :
    (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [h]; grind

theorem exists_nat_gt (x : Rat) :
    ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat))
            ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int))
          = Rat.ceil x := Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h4 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h4, h3]
    grind

/-- Absolute value on rationals. -/
@[expose] def absR (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

theorem absR_of_nonneg {x : Rat} (h : 0 ≤ x) :
    absR x = x := by
  unfold absR
  split <;> grind

theorem absR_of_nonpos {x : Rat} (h : x ≤ 0) :
    absR x = -x := by
  unfold absR
  split <;> grind

theorem absR_nonneg (x : Rat) : 0 ≤ absR x := by
  unfold absR
  split <;> grind

theorem absR_pos {x : Rat} (h : x ≠ 0) :
    0 < absR x := by
  unfold absR
  split <;> grind

theorem absR_eq_zero {x : Rat} :
    absR x = 0 ↔ x = 0 := by
  unfold absR
  split <;> grind

theorem absR_neg (x : Rat) : absR (-x) = absR x := by
  by_cases h : 0 ≤ x
  · rw [absR_of_nonpos (by grind), absR_of_nonneg h]
    grind
  · rw [absR_of_nonneg (by grind),
      absR_of_nonpos (by grind)]

theorem absR_mul (x y : Rat) :
    absR (x * y) = absR x * absR y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have ex : absR x = x := absR_of_nonneg hx
    have ey : absR y = y := absR_of_nonneg hy
    have exy : absR (x * y) = x * y :=
      absR_of_nonneg (Rat.mul_nonneg hx hy)
    rw [exy, ex, ey]
  · have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg hx
        (show (0 : Rat) ≤ -y by grind)
      grind
    have ex : absR x = x := absR_of_nonneg hx
    have ey : absR y = -y := absR_of_nonpos (by grind)
    have exy : absR (x * y) = -(x * y) :=
      absR_of_nonpos hxy
    rw [exy, ex, ey]
    grind
  · have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg
        (show (0 : Rat) ≤ -x by grind) hy
      grind
    have ex : absR x = -x := absR_of_nonpos (by grind)
    have ey : absR y = y := absR_of_nonneg hy
    have exy : absR (x * y) = -(x * y) :=
      absR_of_nonpos hxy
    rw [exy, ex, ey]
    grind
  · have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg
        (show (0 : Rat) ≤ -x by grind)
        (show (0 : Rat) ≤ -y by grind)
      grind
    have ex : absR x = -x := absR_of_nonpos (by grind)
    have ey : absR y = -y := absR_of_nonpos (by grind)
    have exy : absR (x * y) = x * y :=
      absR_of_nonneg hxy
    rw [exy, ex, ey]
    grind

theorem absR_le_of_sq_le {x y : Rat}
    (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    absR x ≤ y := by
  by_cases hc : absR x ≤ y
  · exact hc
  · exfalso
    have h1 : y < absR x := by grind
    have habs : 0 < absR x := by
      have := absR_nonneg x
      grind
    have h2a : y * absR x < absR x * absR x :=
      (Rat.mul_lt_mul_right habs).mpr h1
    have h2b : y * y ≤ y * absR x :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hy
    have h2 : y * y < absR x * absR x := by grind
    have h3 : absR x * absR x = x * x := by
      rw [← absR_mul]
      by_cases hx : 0 ≤ x
      · rw [absR_of_nonneg (Rat.mul_nonneg hx hx)]
      · rw [absR_of_nonneg (by
          have := Rat.mul_nonneg
            (show (0 : Rat) ≤ -x by grind)
            (show (0 : Rat) ≤ -x by grind)
          grind)]
    grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg
      (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

theorem sq_pos {x : Rat} (h : x ≠ 0) :
    0 < x * x := by
  have h1 := sq_nonneg x
  have h2 : x * x ≠ 0 := by
    intro hc
    rcases Rat.mul_eq_zero.mp hc with h3 | h3
    · exact h h3
    · exact h h3
  grind

/-- Power by recursion on the exponent. -/
@[expose] def powR (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => powR r n * r

theorem powR_zero (r : Rat) : powR r 0 = 1 := rfl

theorem powR_succ (r : Rat) (n : Nat) :
    powR r (n + 1) = powR r n * r := rfl

theorem powR_one (r : Rat) : powR r 1 = r := by
  grind [powR]

theorem powR_nonneg {r : Rat} (hr : 0 ≤ r)
    (n : Nat) : 0 ≤ powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    exact Rat.mul_nonneg ih hr

theorem powR_pos {r : Rat} (hr : 0 < r)
    (n : Nat) : 0 < powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    exact Rat.mul_pos ih hr

theorem powR_ne_zero {r : Rat} (hr : r ≠ 0)
    (n : Nat) : powR r n ≠ 0 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    intro hc
    rcases Rat.mul_eq_zero.mp hc with h1 | h1
    · exact ih h1
    · exact hr h1

theorem powR_eq_zero {r : Rat} {n : Nat}
    (hn : n ≠ 0) : powR r n = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact hr
    · exact absurd h (powR_ne_zero hr n)
  · intro h
    cases n with
    | zero => exact absurd rfl hn
    | succ k => rw [powR_succ, h]; grind

theorem absR_powR (r : Rat) (n : Nat) :
    absR (powR r n) = powR (absR r) n := by
  induction n with
  | zero => grind [powR, absR]
  | succ k ih =>
    rw [powR_succ, powR_succ, absR_mul, ih]

theorem powR_inv {r : Rat} (hr : r ≠ 0) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ, ih]
    have h1 : powR r k ≠ 0 := by
      by_cases hk : k = 0
      · rw [hk]; grind [powR]
      · intro hc
        exact hr ((powR_eq_zero hk).mp hc)
    grind

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have hcast : ((k + 1 : Nat) : Rat)
        = (k : Rat) + 1 := by grind
    rw [hcast]
    have hnn : (0 : Rat) ≤ k := by
      exact nat_cast_nonneg k
    have h1 : (1 + (k : Rat) * x) * (1 + x)
        ≤ powR (1 + x) k * (1 + x) :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    have h2 : (0 : Rat) ≤ (k : Rat) * x * x := by
      have := Rat.mul_nonneg hnn hx
      exact Rat.mul_nonneg this hx
    grind

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by
    grind
  rw [hbase] at hb
  have hpow : powR (1 / r) n = 1 / powR r n :=
    powR_inv (by grind) n
  rw [hpow] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    have h := Rat.mul_nonneg hnn hx
    grind
  have hle : (1 + n * ((1 - r) / r)) * powR r n ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hb
      (powR_nonneg (show (0 : Rat) ≤ r by grind) n)
    have hp : powR r n ≠ 0 := by
      have := powR_pos hr0 n
      grind
    have e1 : 1 / powR r n * powR r n = 1 := by grind
    rw [e1] at h
    exact h
  by_cases hc : powR r n
      ≤ 1 / (1 + n * ((1 - r) / r))
  · exact hc
  · exfalso
    have hlt : 1 / (1 + n * ((1 - r) / r))
        < powR r n := by grind
    rw [Rat.div_lt_iff hden] at hlt
    grind

theorem powR_tendsto_zero {r : Rat} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, powR r n < eps := by
  by_cases hr : r = 0
  · exact ⟨1, by rw [hr]; grind [powR]⟩
  · have hrpos : 0 < r := by grind
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((1 / eps) / ((1 - r) / r))
    refine ⟨n, ?_⟩
    have hb := powR_decay_bound hrpos hr1 n
    have hx : (0 : Rat) < (1 - r) / r :=
      div_pos_of_pos_of_pos (by grind) hrpos
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    have hgt : 1 / eps < n * ((1 - r) / r) := by
      rw [Rat.div_lt_iff hx] at hn
      have h := (Rat.mul_lt_mul_right hx).mpr hn
      grind
    have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
      have h := Rat.mul_nonneg hnn (by grind :
        (0 : Rat) ≤ (1 - r) / r)
      grind
    have hlt : 1 / (1 + n * ((1 - r) / r)) < eps := by
      rw [Rat.div_lt_iff hden]
      have h1 : (1 : Rat) / eps
          < 1 + n * ((1 - r) / r) := by grind
      have h2 := (Rat.mul_lt_mul_left heps).mpr h1
      have e : eps * (1 / eps) = 1 := by grind
      grind
    grind

/-! ## Flux, imbalance, equilibrium, asymmetry

Declared inputs only. Densities `x` and `y`, flow
rates `u` and `v`, gain `g`. Flux is the known
relation: density times flow rate.
-/

/-- Flux imbalance between the two sectors: flux of
the first minus flux of the second. Zero is
superasymmetric balance. -/
@[expose] def imbalance (x y u v : Rat) : Rat :=
  x * u - y * v

/-- Balanced first density at the same total density
and the declared flow rates. -/
@[expose] def eqX (x y u v : Rat) : Rat :=
  (x + y) * v / (u + v)

/-- Balanced second density at the same total
density and the declared flow rates. -/
@[expose] def eqY (x y u v : Rat) : Rat :=
  (x + y) * u / (u + v)

/-- Apparent density asymmetry. -/
@[expose] def densAsym (x y : Rat) : Rat :=
  (x - y) / (x + y)

/-- Flow asymmetry. -/
@[expose] def flowAsym (u v : Rat) : Rat :=
  (u - v) / (u + v)

/-- Weighted imbalance energy: squared imbalance
over total flow rate. -/
@[expose] def energy (x y u v : Rat) : Rat :=
  imbalance x y u v * imbalance x y u v / (u + v)

theorem imbalance_eq_zero_iff {x y u v : Rat} :
    imbalance x y u v = 0 ↔ x * u = y * v := by
  unfold imbalance
  grind

theorem imbalance_swap (x y u v : Rat) :
    imbalance y x v u = -imbalance x y u v := by
  unfold imbalance
  grind

theorem imbalance_self (x u : Rat) :
    imbalance x x u u = 0 := by
  unfold imbalance
  grind

theorem imbalance_add (x y u v : Rat) :
    imbalance x y u v + y * v = x * u := by
  unfold imbalance
  grind

theorem densAsym_swap (x y : Rat) :
    densAsym y x = -densAsym x y := by
  unfold densAsym
  by_cases h : x + y = 0
  · have h2 : y + x = 0 := by grind
    rw [h, h2]
    grind
  · have h2 : y + x ≠ 0 := by grind
    grind

theorem flowAsym_swap (u v : Rat) :
    flowAsym v u = -flowAsym u v := by
  unfold flowAsym
  by_cases h : u + v = 0
  · have h2 : v + u = 0 := by grind
    rw [h, h2]
    grind
  · have h2 : v + u ≠ 0 := by grind
    grind

theorem densAsym_self {x : Rat} (_hx : x ≠ 0) :
    densAsym x x = 0 := by
  unfold densAsym
  grind

theorem flowAsym_self {u : Rat} (_hu : u ≠ 0) :
    flowAsym u u = 0 := by
  unfold flowAsym
  grind

/-- The headline identity: density asymmetry plus
flow asymmetry is exactly twice the imbalance over
total density times total flow rate. Balance is
exactly cancellation of the two asymmetries. -/
theorem asym_sum_eq {x y u v : Rat}
    (hxy : x + y ≠ 0) (huv : u + v ≠ 0) :
    densAsym x y + flowAsym u v
      = 2 * imbalance x y u v
        / ((x + y) * (u + v)) := by
  unfold densAsym flowAsym imbalance
  grind

theorem balance_iff_asym_cancel {x y u v : Rat}
    (hxy : x + y ≠ 0) (huv : u + v ≠ 0) :
    imbalance x y u v = 0
      ↔ densAsym x y + flowAsym u v = 0 := by
  rw [asym_sum_eq hxy huv]
  constructor
  · intro h
    rw [h]
    grind
  · intro h
    by_cases hi : imbalance x y u v = 0
    · exact hi
    · exfalso
      have hnum : 2 * imbalance x y u v ≠ 0 := by
        grind
      have hden : (x + y) * (u + v) ≠ 0 := by
        grind
      grind

theorem densAsym_eq_neg_flowAsym_of_balance
    {x y u v : Rat} (hxy : x + y ≠ 0)
    (huv : u + v ≠ 0)
    (h : imbalance x y u v = 0) :
    densAsym x y = -flowAsym u v := by
  have := (balance_iff_asym_cancel hxy huv).mp h
  grind

/-- Equal densities are balanced exactly when the
flow rates are equal. Density symmetry is the wrong
test when flow differs. -/
theorem equal_density_balance_iff {x u v : Rat}
    (hx : x ≠ 0) :
    imbalance x x u v = 0 ↔ u = v := by
  unfold imbalance
  constructor
  · intro h
    by_cases huv : u = v
    · exact huv
    · exfalso
      have : x * (u - v) = 0 := by grind
      grind
  · intro h
    rw [h]
    grind

theorem balance_density_eq_iff_flow_eq
    {x y u v : Rat} (_hx : 0 < x) (hy : 0 < y)
    (_hu : 0 < u) (hv : 0 < v)
    (h : imbalance x y u v = 0) :
    x = y ↔ u = v := by
  unfold imbalance at h
  constructor
  · intro hxy
    rw [hxy] at h
    have : y * (u - v) = 0 := by grind
    by_cases huv : u = v
    · exact huv
    · exfalso
      grind
  · intro huv
    rw [huv] at h
    have : v * (x - y) = 0 := by grind
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      grind

theorem balance_apparent_asymmetry
    {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (h : imbalance x y u v = 0) (huv : u ≠ v) :
    x ≠ y := by
  intro hxy
  exact huv
    ((balance_density_eq_iff_flow_eq
      hx hy hu hv h).mp hxy)

theorem balance_density_order
    {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (h : imbalance x y u v = 0) :
    (u < v ↔ y < x) ∧ (v < u ↔ x < y) := by
  unfold imbalance at h
  constructor
  · constructor
    · intro huv
      by_cases hyx : y < x
      · exact hyx
      · exfalso
        have h1 : x * u ≤ y * u :=
          Rat.mul_le_mul_of_nonneg_right
            (by grind) (by grind)
        have h2 : y * u < y * v :=
          (Rat.mul_lt_mul_left hy).mpr huv
        grind
    · intro hyx
      by_cases huv : u < v
      · exact huv
      · exfalso
        have h1 : y * v ≤ y * u :=
          Rat.mul_le_mul_of_nonneg_left
            (by grind) (by grind)
        have h2 : y * u < x * u :=
          (Rat.mul_lt_mul_right hu).mpr hyx
        grind
  · constructor
    · intro hvu
      by_cases hxy : x < y
      · exact hxy
      · exfalso
        have h1 : y * v ≤ x * v :=
          Rat.mul_le_mul_of_nonneg_right
            (by grind) (by grind)
        have h2 : x * v < x * u :=
          (Rat.mul_lt_mul_left hx).mpr hvu
        grind
    · intro hxy
      by_cases hvu : v < u
      · exact hvu
      · exfalso
        have h1 : x * u ≤ x * v :=
          Rat.mul_le_mul_of_nonneg_left
            (by grind) (by grind)
        have h2 : x * v < y * v :=
          (Rat.mul_lt_mul_right hv).mpr hxy
        grind

theorem eqX_add_eqY {x y u v : Rat}
    (huv : u + v ≠ 0) :
    eqX x y u v + eqY x y u v = x + y := by
  unfold eqX eqY
  grind

theorem eq_balance {x y u v : Rat}
    (_huv : u + v ≠ 0) :
    imbalance (eqX x y u v) (eqY x y u v) u v
      = 0 := by
  unfold imbalance eqX eqY
  grind

theorem eqX_sub_eqY {x y u v : Rat}
    (_huv : u + v ≠ 0) :
    eqX x y u v - eqY x y u v
      = (x + y) * (v - u) / (u + v) := by
  unfold eqX eqY
  grind

theorem x_sub_eqX {x y u v : Rat}
    (huv : u + v ≠ 0) :
    x - eqX x y u v
      = imbalance x y u v / (u + v) := by
  unfold eqX imbalance
  grind

theorem y_sub_eqY {x y u v : Rat}
    (huv : u + v ≠ 0) :
    y - eqY x y u v
      = -imbalance x y u v / (u + v) := by
  unfold eqY imbalance
  grind

theorem eqX_pos {x y u v : Rat}
    (hxy : 0 < x + y) (hu : 0 < u) (hv : 0 < v) :
    0 < eqX x y u v := by
  unfold eqX
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hxy hv) (by grind)

theorem eqY_pos {x y u v : Rat}
    (hxy : 0 < x + y) (hu : 0 < u) (hv : 0 < v) :
    0 < eqY x y u v := by
  unfold eqY
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hxy hu) (by grind)

theorem eq_ratio {x y u v : Rat}
    (hxy : x + y ≠ 0) (hu : u ≠ 0)
    (huv : u + v ≠ 0) :
    eqX x y u v / eqY x y u v = v / u := by
  unfold eqX eqY
  grind

theorem eq_ratio_inv {x y u v : Rat}
    (hxy : x + y ≠ 0) (hv : v ≠ 0)
    (huv : u + v ≠ 0) :
    eqY x y u v / eqX x y u v = u / v := by
  unfold eqX eqY
  grind

theorem eq_flux {x y u v : Rat}
    (_huv : u + v ≠ 0) :
    eqX x y u v * u
      = (x + y) * u * v / (u + v) := by
  unfold eqX
  grind

theorem eq_densAsym {x y u v : Rat}
    (hxy : x + y ≠ 0) (huv : u + v ≠ 0) :
    densAsym (eqX x y u v) (eqY x y u v)
      = -flowAsym u v := by
  apply densAsym_eq_neg_flowAsym_of_balance
  · rw [eqX_add_eqY huv]
    exact hxy
  · exact huv
  · exact eq_balance huv

/-- Uniqueness: at fixed total density and flow
rates there is exactly one balanced state. -/
theorem balance_unique {x y u v x' y' : Rat}
    (huv : u + v ≠ 0)
    (htot : x' + y' = x + y)
    (hbal : imbalance x' y' u v = 0) :
    x' = eqX x y u v ∧ y' = eqY x y u v := by
  have h1 : x' - eqX x y u v
      = imbalance x' y' u v / (u + v) := by
    have e := x_sub_eqX (x := x') (y := y')
      (u := u) (v := v) huv
    have e2 : eqX x' y' u v = eqX x y u v := by
      unfold eqX
      rw [htot]
    rw [e2] at e
    exact e
  have h2 : y' - eqY x y u v
      = -imbalance x' y' u v / (u + v) := by
    have e := y_sub_eqY (x := x') (y := y')
      (u := u) (v := v) huv
    have e2 : eqY x' y' u v = eqY x y u v := by
      unfold eqY
      rw [htot]
    rw [e2] at e
    exact e
  rw [hbal] at h1 h2
  constructor <;> grind

theorem eqX_eq_of_balance {x y u v : Rat}
    (huv : u + v ≠ 0)
    (h : imbalance x y u v = 0) :
    eqX x y u v = x ∧ eqY x y u v = y := by
  have h1 := x_sub_eqX (x := x) (y := y)
    (u := u) (v := v) huv
  have h2 := y_sub_eqY (x := x) (y := y)
    (u := u) (v := v) huv
  rw [h] at h1 h2
  constructor <;> grind

theorem energy_nonneg {x y u v : Rat}
    (hu : 0 < u) (hv : 0 < v) :
    0 ≤ energy x y u v := by
  unfold energy
  exact div_nonneg_of_nonneg_of_pos
    (sq_nonneg _) (by grind)

theorem energy_eq_zero_iff {x y u v : Rat}
    (huv : u + v ≠ 0) :
    energy x y u v = 0 ↔ imbalance x y u v = 0 := by
  unfold energy
  constructor
  · intro h
    by_cases hi : imbalance x y u v = 0
    · exact hi
    · exfalso
      have hnum :
          imbalance x y u v * imbalance x y u v
            ≠ 0 := by grind
      grind
  · intro h
    rw [h]
    grind

theorem energy_eq_weighted_deviation
    {x y u v : Rat} (huv : u + v ≠ 0) :
    energy x y u v
      = (u + v) * ((x - eqX x y u v)
          * (x - eqX x y u v)) := by
  unfold energy
  rw [x_sub_eqX huv]
  grind

theorem densAsym_bounds {x y : Rat}
    (hx : 0 < x) (hy : 0 < y) :
    -1 < densAsym x y ∧ densAsym x y < 1 := by
  unfold densAsym
  constructor
  · rw [Rat.lt_div_iff (by grind : 0 < x + y)]
    grind
  · rw [Rat.div_lt_iff (by grind : 0 < x + y)]
    grind

theorem flowAsym_bounds {u v : Rat}
    (hu : 0 < u) (hv : 0 < v) :
    -1 < flowAsym u v ∧ flowAsym u v < 1 := by
  unfold flowAsym
  constructor
  · rw [Rat.lt_div_iff (by grind : 0 < u + v)]
    grind
  · rw [Rat.div_lt_iff (by grind : 0 < u + v)]
    grind

theorem densAsym_pos_iff {x y : Rat}
    (hx : 0 < x) (hy : 0 < y) :
    0 < densAsym x y ↔ y < x := by
  unfold densAsym
  have h := Rat.lt_div_iff
    (a := 0) (b := x - y) (c := x + y)
    (by grind : 0 < x + y)
  grind

theorem flowAsym_pos_iff {u v : Rat}
    (hu : 0 < u) (hv : 0 < v) :
    0 < flowAsym u v ↔ v < u := by
  unfold flowAsym
  have h := Rat.lt_div_iff
    (a := 0) (b := u - v) (c := u + v)
    (by grind : 0 < u + v)
  grind

/-! ## Main declarations: balance and equilibrium -/

/-- Balance characterization: equal flux is exactly
cancellation of density asymmetry by flow asymmetry;
equal densities balance exactly when flow rates are
equal; balanced unequal flow forces unequal density,
with the slower sector carrying more density. -/
theorem balance_characterization
    {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    (imbalance x y u v = 0 ↔ x * u = y * v)
      ∧ densAsym x y + flowAsym u v
          = 2 * imbalance x y u v
            / ((x + y) * (u + v))
      ∧ (imbalance x y u v = 0
          ↔ densAsym x y = -flowAsym u v)
      ∧ (imbalance x x u v = 0 ↔ u = v)
      ∧ (imbalance x y u v = 0 → (x = y ↔ u = v))
      ∧ (imbalance x y u v = 0 → u ≠ v → x ≠ y)
      ∧ (imbalance x y u v = 0
          → (u < v ↔ y < x) ∧ (v < u ↔ x < y))
      ∧ -1 < densAsym x y ∧ densAsym x y < 1
      ∧ -1 < flowAsym u v ∧ flowAsym u v < 1 := by
  have hxy : x + y ≠ 0 := by grind
  have huv : u + v ≠ 0 := by grind
  refine ⟨imbalance_eq_zero_iff,
    asym_sum_eq hxy huv, ?_,
    equal_density_balance_iff (by grind), ?_, ?_,
    ?_, (densAsym_bounds hx hy).1,
    (densAsym_bounds hx hy).2,
    (flowAsym_bounds hu hv).1,
    (flowAsym_bounds hu hv).2⟩
  · constructor
    · intro h
      exact densAsym_eq_neg_flowAsym_of_balance
        hxy huv h
    · intro h
      exact (balance_iff_asym_cancel hxy huv).mpr
        (by grind)
  · intro h
    exact balance_density_eq_iff_flow_eq
      hx hy hu hv h
  · intro h huv2
    exact balance_apparent_asymmetry
      hx hy hu hv h huv2
  · intro h
    exact balance_density_order hx hy hu hv h

/-- Equilibrium state: same total, exact balance,
inverse-ratio densities, positive, unique, and its
density asymmetry is exactly negative flow
asymmetry. The flow ratio is recovered from the
equilibrium density ratio. -/
theorem equilibrium_state
    {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    eqX x y u v + eqY x y u v = x + y
      ∧ imbalance (eqX x y u v) (eqY x y u v) u v
          = 0
      ∧ 0 < eqX x y u v ∧ 0 < eqY x y u v
      ∧ eqX x y u v / eqY x y u v = v / u
      ∧ eqY x y u v / eqX x y u v = u / v
      ∧ eqX x y u v - eqY x y u v
          = (x + y) * (v - u) / (u + v)
      ∧ eqX x y u v * u
          = (x + y) * u * v / (u + v)
      ∧ densAsym (eqX x y u v) (eqY x y u v)
          = -flowAsym u v
      ∧ x - eqX x y u v
          = imbalance x y u v / (u + v)
      ∧ y - eqY x y u v
          = -imbalance x y u v / (u + v)
      ∧ (∀ x' y' : Rat, x' + y' = x + y
          → imbalance x' y' u v = 0
          → x' = eqX x y u v
            ∧ y' = eqY x y u v) := by
  have hxy : x + y ≠ 0 := by grind
  have huv : u + v ≠ 0 := by grind
  refine ⟨eqX_add_eqY huv, eq_balance huv,
    eqX_pos (by grind) hu hv,
    eqY_pos (by grind) hu hv,
    eq_ratio hxy (by grind) huv,
    eq_ratio_inv hxy (by grind) huv,
    eqX_sub_eqY huv, eq_flux huv,
    eq_densAsym hxy huv, x_sub_eqX huv,
    y_sub_eqY huv, ?_⟩
  intro x' y' htot hbal
  exact balance_unique huv htot hbal
