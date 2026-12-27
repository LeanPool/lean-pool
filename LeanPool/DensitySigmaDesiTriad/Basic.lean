/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Density, sigma, DESI triad: three channels, one width

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
channel relations and the specified dynamics. No
values are assigned and no data is invented.

Joe's spine, stated plainly: density is the sector,
sigma is the width, the DESI beat is the timing
readout. Three channels each report an estimate of
the same dimensionless width ratio: the density
sector channel, the sigma width channel read by
light at declared load, and the DESI beat timing
channel. The candidate dynamics couples all three:
each estimate is pulled toward the other two by a
declared gain, so the triad evolves toward a common
consensus width ratio, and sigma is that consensus
times a declared scale. This is distinct from the
two-channel packages: with three channels the system
is overdetermined, dropping any one channel moves
the consensus unless that channel already agrees
with the mean of the other two, and a frozen
(dropout) channel biases the pair that keeps
evolving. Those are the new obstructions proved
here, with exact evolution, attainment, critical
and unstable gain regimes, driven attainment,
cross-channel prediction at consensus, and exact
falsification kill criteria.

Channel relations are the known ones, with declared
inputs only. Density readout at width ratio `x` is
the hesitance deficit fraction `x / (1 + x)`. Sigma
readout at declared load `u` is the light loss
fraction `u * y / (1 + u * y)`. Beat readout at
timing ratio `z` is the period ratio `1 / (1 + z)`:
a longer beat period means a smaller timing ratio,
so this channel is decreasing where the other two
increase, and that sign difference is part of the
test. Each readout inverts exactly to its ratio.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. DESI is credited for the
beat timing context only; no DESI data value is
used and no fit is claimed.
-/

namespace LeanPool.DensitySigmaDesiTriad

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

/-! ## The three channel readouts -/

/-- Density sector readout at width ratio `x`:
the hesitance deficit fraction. -/
@[expose] def mu (x : Rat) : Rat := x / (1 + x)

/-- Sigma width readout at declared load `u` and
width ratio `y`: the light loss fraction. -/
@[expose] def ell (u y : Rat) : Rat :=
  (u * y) / (1 + u * y)

/-- DESI beat timing readout at timing ratio `z`:
the beat period ratio. Decreasing in `z`. -/
@[expose] def beat (z : Rat) : Rat := 1 / (1 + z)

/-- Width ratio recovered from a density readout. -/
@[expose] def widthOfMu (m : Rat) : Rat := m / (1 - m)

/-- Width ratio recovered from a sigma readout. -/
@[expose] def widthOfEll (u l : Rat) : Rat :=
  l / (u * (1 - l))

/-- Timing ratio recovered from a beat readout. -/
@[expose] def ratioOfBeat (b : Rat) : Rat :=
  (1 - b) / b

theorem mu_nonneg {x : Rat} (hx : 0 ≤ x) :
    0 ≤ mu x := by
  unfold mu
  exact div_nonneg_of_nonneg_of_pos hx (by grind)

theorem mu_lt_one {x : Rat} (hx : 0 ≤ x) :
    mu x < 1 := by
  unfold mu
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + x)]
  grind

theorem ell_nonneg {u y : Rat} (hu : 0 < u)
    (hy : 0 ≤ y) : 0 ≤ ell u y := by
  unfold ell
  exact div_nonneg_of_nonneg_of_pos
    (Rat.mul_nonneg (by grind) hy) (by
      have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ u) hy
      grind)

theorem ell_lt_one {u y : Rat} (hu : 0 < u)
    (hy : 0 ≤ y) : ell u y < 1 := by
  unfold ell
  have hnn := Rat.mul_nonneg
    (by grind : (0 : Rat) ≤ u) hy
  rw [Rat.div_lt_iff (by grind :
    (0 : Rat) < 1 + u * y)]
  grind

theorem beat_pos {z : Rat} (hz : 0 ≤ z) :
    0 < beat z := by
  unfold beat
  exact div_pos_of_pos_of_pos (by grind) (by grind)

theorem beat_le_one {z : Rat} (hz : 0 ≤ z) :
    beat z ≤ 1 := by
  unfold beat
  by_cases h : z = 0
  · rw [h]; grind
  · have hlt : 1 / (1 + z) < 1 := by
      rw [Rat.div_lt_iff (by grind :
        (0 : Rat) < 1 + z)]
      grind
    grind

theorem widthOfMu_mu {x : Rat} (hx : 0 ≤ x) :
    widthOfMu (mu x) = x := by
  unfold widthOfMu mu
  have h1 : (1 : Rat) + x ≠ 0 := by grind
  have h2 : (1 : Rat) - x / (1 + x) = 1 / (1 + x) := by
    grind
  rw [h2]
  grind

theorem mu_widthOfMu {m : Rat} (_hm0 : 0 ≤ m)
    (hm1 : m < 1) : mu (widthOfMu m) = m := by
  unfold mu widthOfMu
  have h1 : (1 : Rat) - m ≠ 0 := by grind
  grind

theorem widthOfEll_ell {u y : Rat} (hu : 0 < u)
    (hy : 0 ≤ y) : widthOfEll u (ell u y) = y := by
  unfold widthOfEll ell
  have hnn := Rat.mul_nonneg
    (by grind : (0 : Rat) ≤ u) hy
  have h1 : (1 : Rat) + u * y ≠ 0 := by grind
  have h2 : (1 : Rat) - u * y / (1 + u * y)
      = 1 / (1 + u * y) := by grind
  rw [h2]
  grind

theorem ell_widthOfEll {u l : Rat} (hu : 0 < u)
    (_hl0 : 0 ≤ l) (hl1 : l < 1) :
    ell u (widthOfEll u l) = l := by
  unfold ell widthOfEll
  have h1 : u ≠ 0 := by grind
  have h2 : (1 : Rat) - l ≠ 0 := by grind
  grind

theorem ratioOfBeat_beat {z : Rat} (hz : 0 ≤ z) :
    ratioOfBeat (beat z) = z := by
  unfold ratioOfBeat beat
  have h1 : (1 : Rat) + z ≠ 0 := by grind
  have h2 : (1 : Rat) - 1 / (1 + z) = z / (1 + z) := by
    grind
  rw [h2]
  grind

theorem beat_ratioOfBeat {b : Rat} (hb0 : 0 < b)
    (_hb1 : b ≤ 1) : beat (ratioOfBeat b) = b := by
  unfold beat ratioOfBeat
  have h1 : b ≠ 0 := by grind
  grind

theorem ell_eq_mu {u y : Rat} :
    ell u y = mu (u * y) := by
  unfold ell mu
  grind

theorem mu_eq_zero {x : Rat} (hx : 0 ≤ x) :
    mu x = 0 ↔ x = 0 := by
  unfold mu
  constructor
  · intro h
    have h1 : (1 : Rat) + x ≠ 0 := by grind
    grind
  · intro h
    rw [h]
    grind

theorem ell_eq_zero {u y : Rat} (hu : 0 < u)
    (hy : 0 ≤ y) : ell u y = 0 ↔ y = 0 := by
  unfold ell
  have hnn := Rat.mul_nonneg
    (by grind : (0 : Rat) ≤ u) hy
  constructor
  · intro h
    have h1 : (1 : Rat) + u * y ≠ 0 := by grind
    have h2 : u * y = 0 := by grind
    rcases Rat.mul_eq_zero.mp h2 with h3 | h3
    · grind
    · exact h3
  · intro h
    rw [h]
    grind

theorem beat_eq_one {z : Rat} (hz : 0 ≤ z) :
    beat z = 1 ↔ z = 0 := by
  unfold beat
  constructor
  · intro h
    have h1 : (1 : Rat) + z ≠ 0 := by grind
    grind
  · intro h
    rw [h]
    grind

theorem beat_antitone {z w : Rat} (hz : 0 ≤ z)
    (h : z < w) : beat w < beat z := by
  unfold beat
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + w)]
  have e : 1 / (1 + z) * (1 + w) = (1 + w) / (1 + z) := by
    grind
  rw [e, Rat.lt_div_iff (by grind : (0 : Rat) < 1 + z)]
  grind

theorem mu_strictMono {x y : Rat} (hx : 0 ≤ x)
    (h : x < y) : mu x < mu y := by
  unfold mu
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + x)]
  have e : y / (1 + y) * (1 + x)
      = (y * (1 + x)) / (1 + y) := by grind
  rw [e, Rat.lt_div_iff (by grind : (0 : Rat) < 1 + y)]
  have h1 : x * y = y * x := by grind
  grind

/-- Main: the three readouts lie in range, invert
exactly, and the sigma readout is the density
readout of the loaded width. -/
theorem channel_readouts_and_inversion
    {u x y m l : Rat} (hu : 0 < u) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hl0 : 0 ≤ l) (hl1 : l < 1) :
    0 ≤ mu x ∧ mu x < 1
      ∧ 0 ≤ ell u y ∧ ell u y < 1
      ∧ widthOfMu (mu x) = x
      ∧ mu (widthOfMu m) = m
      ∧ widthOfEll u (ell u y) = y
      ∧ ell u (widthOfEll u l) = l
      ∧ ell u y = mu (u * y)
      ∧ (mu x = 0 ↔ x = 0)
      ∧ (ell u y = 0 ↔ y = 0)
      ∧ (x < y → mu x < mu y) := by
  refine ⟨mu_nonneg hx, mu_lt_one hx, ell_nonneg hu hy,
    ell_lt_one hu hy, widthOfMu_mu hx,
    mu_widthOfMu hm0 hm1, widthOfEll_ell hu hy,
    ell_widthOfEll hu hl0 hl1, ell_eq_mu,
    mu_eq_zero hx, ell_eq_zero hu hy, ?_⟩
  intro h
  exact mu_strictMono hx h

/-- Main: the beat timing readout is positive, at
most one, strictly decreasing, inverts exactly, and
equals one iff the timing ratio vanishes. The sign
of this channel is opposite the other two. -/
theorem beat_timing_readout
    {z w b : Rat} (hz : 0 ≤ z) (hb0 : 0 < b)
    (hb1 : b ≤ 1) :
    0 < beat z ∧ beat z ≤ 1
      ∧ ratioOfBeat (beat z) = z
      ∧ beat (ratioOfBeat b) = b
      ∧ (beat z = 1 ↔ z = 0)
      ∧ (z < w → beat w < beat z) := by
  refine ⟨beat_pos hz, beat_le_one hz,
    ratioOfBeat_beat hz, beat_ratioOfBeat hb0 hb1,
    beat_eq_one hz, ?_⟩
  intro h
  exact beat_antitone hz h

/-! ## Triad state, consensus, coupled step -/

/-- Triad state: density, sigma, and beat channel
estimates of the same dimensionless width ratio. -/
abbrev Triad := Rat × Rat × Rat

/-- Consensus width ratio: the mean of the three
channel estimates. Sigma is consensus times a
declared scale. -/
@[expose] def consensus (s : Triad) : Rat :=
  (s.1 + s.2.1 + s.2.2) / 3

/-- Deviation factor of the coupled step at gain
`g`: each deviation from consensus is multiplied
by exactly `1 - 3 * g`. -/
@[expose] def factor (g : Rat) : Rat := 1 - 3 * g

/-- Coupled triad step: each channel estimate is
pulled toward the other two by declared gain `g`.
No channel is a spectator. -/
@[expose] def step (g : Rat) (s : Triad) : Triad :=
  (s.1 + g * (s.2.1 + s.2.2 - 2 * s.1),
   s.2.1 + g * (s.1 + s.2.2 - 2 * s.2.1),
   s.2.2 + g * (s.1 + s.2.1 - 2 * s.2.2))

/-- Iterated coupled evolution. -/
@[expose] def evolve (g : Rat) (s : Triad) :
    Nat → Triad
  | 0 => s
  | n + 1 => step g (evolve g s n)

/-- Variance of the triad around consensus: sum of
squared deviations. -/
@[expose] def variance (s : Triad) : Rat :=
  (s.1 - consensus s) * (s.1 - consensus s)
    + (s.2.1 - consensus s) * (s.2.1 - consensus s)
    + (s.2.2 - consensus s) * (s.2.2 - consensus s)

theorem evolve_zero (g : Rat) (s : Triad) :
    evolve g s 0 = s := rfl

theorem evolve_succ (g : Rat) (s : Triad) (n : Nat) :
    evolve g s (n + 1) = step g (evolve g s n) := rfl

theorem consensus_step (g : Rat) (s : Triad) :
    consensus (step g s) = consensus s := by
  unfold consensus step
  grind

theorem step_fst_sub_consensus (g : Rat) (s : Triad) :
    (step g s).1 - consensus s
      = factor g * (s.1 - consensus s) := by
  unfold step consensus factor
  grind

theorem step_snd_sub_consensus (g : Rat) (s : Triad) :
    (step g s).2.1 - consensus s
      = factor g * (s.2.1 - consensus s) := by
  unfold step consensus factor
  grind

theorem step_thd_sub_consensus (g : Rat) (s : Triad) :
    (step g s).2.2 - consensus s
      = factor g * (s.2.2 - consensus s) := by
  unfold step consensus factor
  grind

theorem step_fst_move (g : Rat) (s : Triad) :
    (step g s).1 - s.1 = 3 * g * (consensus s - s.1) := by
  unfold step consensus
  grind

theorem step_snd_move (g : Rat) (s : Triad) :
    (step g s).2.1 - s.2.1
      = 3 * g * (consensus s - s.2.1) := by
  unfold step consensus
  grind

theorem step_thd_move (g : Rat) (s : Triad) :
    (step g s).2.2 - s.2.2
      = 3 * g * (consensus s - s.2.2) := by
  unfold step consensus
  grind

theorem consensus_of_equal {c : Rat} :
    consensus (c, c, c) = c := by
  unfold consensus
  grind

theorem variance_nonneg (s : Triad) :
    0 ≤ variance s := by
  unfold variance
  have h1 := sq_nonneg (s.1 - consensus s)
  have h2 := sq_nonneg (s.2.1 - consensus s)
  have h3 := sq_nonneg (s.2.2 - consensus s)
  grind

theorem variance_eq_pairwise (s : Triad) :
    variance s
      = ((s.1 - s.2.1) * (s.1 - s.2.1)
        + (s.2.1 - s.2.2) * (s.2.1 - s.2.2)
        + (s.2.2 - s.1) * (s.2.2 - s.1)) / 3 := by
  unfold variance consensus
  grind

theorem variance_eq_zero {s : Triad} :
    variance s = 0
      ↔ s.1 = s.2.1 ∧ s.2.1 = s.2.2 := by
  rw [variance_eq_pairwise]
  constructor
  · intro h
    have h1 := sq_nonneg (s.1 - s.2.1)
    have h2 := sq_nonneg (s.2.1 - s.2.2)
    have h3 := sq_nonneg (s.2.2 - s.1)
    have hsum : (s.1 - s.2.1) * (s.1 - s.2.1)
        + (s.2.1 - s.2.2) * (s.2.1 - s.2.2)
        + (s.2.2 - s.1) * (s.2.2 - s.1) = 0 := by
      grind
    have e1 : (s.1 - s.2.1) * (s.1 - s.2.1) = 0 := by
      grind
    have e2 : (s.2.1 - s.2.2) * (s.2.1 - s.2.2)
        = 0 := by grind
    constructor <;> grind
  · intro h
    obtain ⟨h1, h2⟩ := h
    grind

theorem variance_pos {s : Triad}
    (h : ¬ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)) :
    0 < variance s := by
  have h1 := variance_nonneg s
  have h2 : variance s ≠ 0 := by
    intro hc
    exact h (variance_eq_zero.mp hc)
  grind

end

end LeanPool.DensitySigmaDesiTriad
