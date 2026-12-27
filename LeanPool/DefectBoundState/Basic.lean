/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Defect bound state: basic definitions

Candidate model only. Claims only what Lean proves.

This project formalizes one specified model, stated in full so that every
hypothesis is visible: a nearest-neighbour harmonic chain on the half-line of
sites `n = 0, 1, 2, ...`, with one defect site at `n = 0`. Bulk sites `n + 1`
have on-site term `a` and coupling (stiffness) `t` to each neighbour. The
defect site has changed on-site term `a + d`, where `d` is the defect
strength, and coefficient `s` for site `1`. Site `1` uses the coefficient `t` for
site `0`, making the boundary rows asymmetric when `s ≠ t`. A mode of energy `E` and
amplitude profile `u` satisfies, at every bulk site,

`a * u (n+1) - t * (u n + u (n+2)) = E * u (n+1)`,

and at the defect site

`(a + d) * u 0 - s * u 1 = E * u 0`.

We study the geometric ansatz `u n = A * r ^ n` with `-1 < r < 1`, so the
amplitude decays by the factor `r` per site away from the defect: a bound mode
localized at the defect. The project proves the eigenvalue characterization of
the ansatz, the exact existence condition on the defect strength in the pure
on-site case `s = t` (a bound mode exists iff `d < -t` or `t < d`), the sign
regimes (a repulsive defect `d > t` gives an alternating mode above the band,
an attractive defect `d < -t` a monotone mode below it), that no bound mode
has energy in the bulk band `[a - 2t, a + 2t]`, the stiffness-only defect
characterization, uniqueness of the pure on-site bound mode, and the
localization theory: normalization sum in closed form, energy outside radius
`N` suppressed by exactly `(r^2) ^ N`, a mean-position (localization length)
bound `r^2 / (1 - r^2)` from the geometric moment sum, defect-site weight and
inverse participation ratio, falsification criteria, and anti-fitting: some
defect strength fits each nonzero rational decay rate in `(-1, 1)`, so existence alone is no
evidence unless `d` is fixed independently.

Background: Joseph Bolle, main paper, Zenodo DOI 10.5281/zenodo.24525538 (CC
BY 4.0 background record, distinct from this Apache-2.0 Lean source by Joe
Bolle with Kai). The chain, the defect, and the parameters `a`, `d`, `s`, `t`
are declared model inputs here; nothing in this project derives them from the
superfluid bubble model, from a continuum limit, or from measured data, and no
physical identification of the mode is claimed. The C19 lattice foundation is
Greg D. Partin's construction (c19-core), credited distinctly; Partin is not a
coauthor here, and no derivation from C19 dynamics is claimed.

Overlap fence, stated plainly. SigmaGeometry proves sector-geometry statements
about a declared healing-length candidate `xi^2 = 6 / 19`, its rational and
real enclosures, and a carbon spacing link; SectorReadout proves readout
inversion and heavy-sector coordinate transport for declared density channels.
This project contains no `xi`, no sigma candidate, no healing-length
identification, no sector readout, and no density channel, and re-proves none
of their mains. Its localization length is the mean position of a specified
chain mode, not sigma. Its subject is the spectral theory of one defect in one
specified chain: existence, sign regimes, band exclusion, and exponential
localization, with kill criteria.

All arithmetic is exact over `Rat`; amplitudes are real (rational) and signed,
and signs are labelled where they carry content. The half-line is infinite;
finite-chain edge effects, disorder, longer-range coupling, and complex
amplitudes are outside the specified model and are not claimed. No Mathlib;
geometric sums are proved by induction here.
-/

namespace LeanPool.DefectBoundState

public section

/-- Geometric ansatz profile: amplitude `A` at the
defect site `0`, multiplied by the decay factor `r`
at each step away from the defect. Signed: a
negative `r` alternates the sign site by site. -/
@[expose] def ansatz (A r : Rat) (n : Nat) : Rat :=
  A * r ^ n

/-- Bulk eigenvalue equation at every bulk site
`n + 1` of the half-line chain: on-site term `a`,
nearest-neighbour coupling `t`, energy `E`. The
shifted form `n + 1` keeps every index a natural
number with both neighbours present. -/
@[expose] def bulkHolds (a t E A r : Rat) : Prop :=
  ∀ n : Nat,
    a * ansatz A r (n + 1)
        - t * (ansatz A r n + ansatz A r (n + 2))
      = E * ansatz A r (n + 1)

/-- Defect eigenvalue equation at site `0`:
changed on-site term `a + d` and coefficient `s` for
site `1`. The reverse coefficient is `t`. The pure on-site defect
is `s = t`; the stiffness-only defect is `d = 0`. -/
@[expose] def defectHolds (a d s E A r : Rat) : Prop :=
  (a + d) * ansatz A r 0 - s * ansatz A r 1
    = E * ansatz A r 0

/-- A rational geometric bound mode: nonzero amplitude, decay factor
strictly inside `(-1, 1)` so the profile decays
away from the defect, satisfying the bulk equation
at every bulk site and the defect equation at
site `0`. -/
@[expose] def IsBoundMode
    (a d s t E A r : Rat) : Prop :=
  A ≠ 0 ∧ -1 < r ∧ r < 1
    ∧ bulkHolds a t E A r
    ∧ defectHolds a d s E A r

/-- Energy forced by the bulk equation on the
ansatz, for `r ≠ 0`: `a - t * (r^2 + 1) / r`. At
`r = 1` this is the lower band edge `a - 2t`, at
`r = -1` the upper edge `a + 2t`. -/
@[expose] def bulkEnergy (a t r : Rat) : Rat :=
  a - t * (r * r + 1) / r

/-- Energy forced by the defect equation on the
ansatz: `a + d - s * r`. A bound mode is exactly
where the bulk and defect energies agree. -/
@[expose] def defectEnergy (a d s r : Rat) : Rat :=
  a + d - s * r

/-- Defect relation: the polynomial condition on
the decay factor from equating bulk and defect
energies and clearing the denominator `r`,
`(t - s) * r^2 + d * r + t = 0`. Pure on-site
(`s = t`) it is linear, `d * r + t = 0`;
stiffness-only (`d = 0`) it is
`(t - s) * r^2 + t = 0`. -/
@[expose] def defectRelation
    (d s t r : Rat) : Prop :=
  (t - s) * (r * r) + d * r + t = 0

/-- Finite geometric sum `1 + q + ... + q^(N-1)`,
defined by recursion on `N`. The normalization and
localization sums of the mode are instances at
`q = r * r`. -/
@[expose] def geomSum (q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum q n + q ^ n

/-- Finite first-moment sum
`0 + q + 2 q^2 + ... + (N-1) q^(N-1)`, the
unnormalized mean position of squared amplitude
inside radius `N` at `q = r * r`. -/
@[expose] def momentSum (q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => momentSum q n + (n : Rat) * q ^ n

/-- Squared-amplitude energy inside radius `N`:
sites `0` to `N - 1` of the ansatz. -/
@[expose] def energyWithin (A r : Rat) (N : Nat) : Rat :=
  (A * A) * geomSum (r * r) N

/-- Squared-amplitude energy outside radius `N`, in
closed form: the geometric tail from site `N`
onward, `(A^2) * (r^2)^N / (1 - r^2)`. That this
is the tail is proved against `energyWithin` and
`totalEnergy`, not assumed. -/
@[expose] def energyTail (A r : Rat) (N : Nat) : Rat :=
  (A * A) * ((r * r) ^ N / (1 - r * r))

/-- Total squared-amplitude energy of the mode,
`A^2 / (1 - r^2)`, the normalization sum. -/
@[expose] def totalEnergy (A r : Rat) : Rat :=
  (A * A) / (1 - r * r)

/-- Fourth-power sum of the mode,
`A^4 / (1 - (r^2)^2)`, the numerator of the
inverse participation ratio. -/
@[expose] def totalFourth (A r : Rat) : Rat :=
  ((A * A) * (A * A)) / (1 - (r * r) * (r * r))

/-- Finite mean position of squared amplitude
inside radius `N` at squared decay `q`: moment sum
over geometric sum. Its bound `q / (1 - q)` is the
localization length of the mode. -/
@[expose] def finiteMean (q : Rat) (N : Nat) : Rat :=
  momentSum q N / geomSum q N

/-- Defect-site weight fraction of the normalized
mode, `1 - r^2`: the share of total squared
amplitude sitting on site `0`. -/
@[expose] def defectWeight (r : Rat) : Rat :=
  1 - r * r

/-- Inverse participation ratio of the mode,
`(1 - r^2) / (1 + r^2)`: fourth-power sum over
squared total energy. Near `1` the mode sits on
few sites; near `0` it is spread out. -/
@[expose] def ipr (r : Rat) : Rat :=
  (1 - r * r) / (1 + r * r)

/-! ## Rational order and power helpers

Core `Rat` supplies the strict division comparisons
and one-sided multiplication monotonicity; the
non-strict and two-sided forms used throughout are
derived here once. -/

theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

theorem div_le_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    a / w ≤ c ↔ a ≤ c * w := by
  constructor
  · intro h
    by_cases hlt : c * w < a
    · have h2 : c < a / w := by
        rw [Rat.lt_div_iff hw]; grind
      grind
    · grind
  · intro h
    exact div_le_of_le_mul hw h

theorem le_div_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    c ≤ a / w ↔ c * w ≤ a := by
  constructor
  · intro h
    by_cases hlt : a < c * w
    · have h2 : a / w < c := by
        rw [Rat.div_lt_iff hw]; grind
      grind
    · grind
  · intro h
    exact le_div_of_mul_le hw h

theorem div_pos_of_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem div_nonneg_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases hlt : a / b < 0
  · rw [Rat.div_lt_iff hb] at hlt; grind
  · grind

theorem mul_nonpos_of_nonpos_of_nonneg
    {a b : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a * b ≤ 0 := by
  have h := Rat.mul_nonneg
    (show (0 : Rat) ≤ -a by grind) hb
  grind

theorem mul_neg_of_neg_of_pos {a b : Rat}
    (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := Rat.mul_pos
    (show (0 : Rat) < -a by grind) hb
  grind

theorem mul_le_mul_nonneg {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcd
    (show (0 : Rat) ≤ b by grind)
  grind

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases (Rat.le_total (a := 0) (b := a)) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg
      (show (0 : Rat) ≤ -a by grind)
      (show (0 : Rat) ≤ -a by grind)
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < a * a := by
  rcases (Rat.le_total (a := 0) (b := a)) with h1 | h1
  · exact Rat.mul_pos (by grind) (by grind)
  · have := Rat.mul_pos
      (show (0 : Rat) < -a by grind)
      (show (0 : Rat) < -a by grind)
    grind

theorem sq_lt_sq_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  by_cases ha0 : a = 0
  · subst ha0
    have := sq_pos_of_ne (show b ≠ 0 by grind)
    grind
  · have h1 := Rat.mul_lt_mul_of_pos_left h
      (show (0 : Rat) < a by grind)
    have h2 := Rat.mul_lt_mul_of_pos_right h
      (show (0 : Rat) < b by grind)
    grind

theorem sq_le_sq_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  by_cases hlt : a < b
  · have := sq_lt_sq_of_nonneg ha hlt; grind
  · have : a = b := by grind
    subst this; grind

/-- Inside the unit interval the square is below
one: the squared decay `q = r * r` of a bound mode
satisfies `0 ≤ q < 1`, which is what makes every
normalization sum converge in closed form. -/
theorem sq_lt_one_of_mem {r : Rat}
    (h1 : -1 < r) (h2 : r < 1) :
    0 ≤ r * r ∧ r * r < 1 := by
  refine ⟨sq_nonneg r, ?_⟩
  have hprod : 0 < (1 - r) * (1 + r) :=
    Rat.mul_pos (by grind) (by grind)
  grind

theorem one_sub_sq_pos_of_mem {r : Rat}
    (h1 : -1 < r) (h2 : r < 1) :
    0 < 1 - r * r := by
  have h := (sq_lt_one_of_mem h1 h2).2
  grind

theorem natCast_nonneg (n : Nat) :
    (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => grind
  | succ k ih => push_cast; grind

theorem natCast_pos_succ (n : Nat) :
    (0 : Rat) < ((n + 1 : Nat) : Rat) := by
  push_cast
  have := natCast_nonneg n
  grind

theorem pow_nonneg {q : Rat} (hq : 0 ≤ q) (n : Nat) :
    0 ≤ q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih hq

theorem pow_pos_of_pos {q : Rat} (hq : 0 < q)
    (n : Nat) : 0 < q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_pos ih hq

theorem mul_pow_rat (a b : Rat) (n : Nat) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind

theorem pow_add_rat (a : Rat) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h1 : a ^ (m + (k + 1)) = a ^ (m + k) * a := by
      have : m + (k + 1) = (m + k) + 1 := by grind
      rw [this, Rat.pow_succ]
    rw [h1, ih, Rat.pow_succ]
    grind

theorem pow_le_one_of_mem {q : Rat}
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : Nat) :
    q ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [Rat.pow_succ]
    have h := mul_le_mul_nonneg ih h1
      (pow_nonneg h0 k) h0
    grind

theorem pow_lt_one_of_mem {q : Rat}
    (h0 : 0 ≤ q) (h1 : q < 1) (n : Nat) :
    q ^ (n + 1) < 1 := by
  rw [Rat.pow_succ]
  have hle : q ^ n ≤ 1 :=
    pow_le_one_of_mem h0 (by grind) n
  have h := mul_le_mul_nonneg hle (show q ≤ q by grind)
    (pow_nonneg h0 n) h0
  grind

theorem pow_succ_le_of_mem {q : Rat}
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : Nat) :
    q ^ (n + 1) ≤ q ^ n := by
  rw [Rat.pow_succ]
  have h := Rat.mul_le_mul_of_nonneg_left h1
    (pow_nonneg h0 n)
  grind

theorem pow_succ_lt_of_mem {q : Rat}
    (h0 : 0 < q) (h1 : q < 1) (n : Nat) :
    q ^ (n + 1) < q ^ n := by
  rw [Rat.pow_succ]
  have h := Rat.mul_lt_mul_of_pos_left h1
    (pow_pos_of_pos h0 n)
  grind

theorem pow_mono_base {q s : Rat}
    (h0 : 0 ≤ q) (h : q ≤ s) (n : Nat) :
    q ^ n ≤ s ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_le_mul_nonneg ih h
      (pow_nonneg h0 k) h0

/-- Bernoulli bound by induction:
`(1 + x) ^ n ≥ 1 + n * x` for `x ≥ 0`. This is
the engine of the exponential suppression bound:
applied at `x = (1 - q) / q` it bounds `q ^ n`
above by a rational function of `n`. -/
theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + (n : Rat) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [Rat.pow_succ]
    have hmul := Rat.mul_le_mul_of_nonneg_right ih
      (show (0 : Rat) ≤ 1 + x by grind)
    have hnn := natCast_nonneg k
    have hxx : 0 ≤ (k : Rat) * (x * x) :=
      Rat.mul_nonneg hnn (sq_nonneg x)
    have hexpand : (1 + ((k : Rat) + 1) * x)
        + (k : Rat) * (x * x)
        = (1 + (k : Rat) * x) * (1 + x) := by grind
    push_cast
    grind

/-! ## Geometric sums, proved by induction -/

theorem geomSum_zero (q : Rat) : geomSum q 0 = 0 := rfl

theorem geomSum_succ (q : Rat) (n : Nat) :
    geomSum q (n + 1) = geomSum q n + q ^ n := rfl

theorem geomSum_one (q : Rat) : geomSum q 1 = 1 := by
  show geomSum q (0 + 1) = 1
  rw [geomSum_succ, geomSum_zero]
  grind

theorem geomSum_two (q : Rat) :
    geomSum q 2 = 1 + q := by
  show geomSum q (1 + 1) = 1 + q
  rw [geomSum_succ, geomSum_one]
  grind

theorem geomSum_nonneg {q : Rat} (hq : 0 ≤ q)
    (n : Nat) : 0 ≤ geomSum q n := by
  induction n with
  | zero => rw [geomSum_zero]; grind
  | succ k ih =>
    rw [geomSum_succ]
    have := pow_nonneg hq k
    grind

theorem geomSum_succ_ge_one {q : Rat} (hq : 0 ≤ q)
    (n : Nat) : 1 ≤ geomSum q (n + 1) := by
  induction n with
  | zero => rw [geomSum_one]; grind
  | succ k ih =>
    rw [geomSum_succ]
    have := pow_nonneg hq (k + 1)
    grind

theorem geomSum_mono_succ {q : Rat} (hq : 0 ≤ q)
    (n : Nat) :
    geomSum q n ≤ geomSum q (n + 1) := by
  rw [geomSum_succ]
  have := pow_nonneg hq n
  grind

theorem geomSum_strictMono_succ {q : Rat}
    (hq : 0 < q) (n : Nat) :
    geomSum q n < geomSum q (n + 1) := by
  rw [geomSum_succ]
  have := pow_pos_of_pos hq n
  grind

/-- The geometric sum identity in multiplied form,
`(1 - q) * geomSum q N = 1 - q ^ N`, by induction.
No division, so it holds at `q = 1` too, where both
sides vanish. -/
theorem geomSum_mul_one_sub (q : Rat) (n : Nat) :
    (1 - q) * geomSum q n = 1 - q ^ n := by
  induction n with
  | zero => rw [geomSum_zero]; grind
  | succ k ih =>
    rw [geomSum_succ, Rat.pow_succ]
    grind

theorem geomSum_eq_div {q : Rat} (hq : q ≠ 1)
    (n : Nat) :
    geomSum q n = (1 - q ^ n) / (1 - q) := by
  have h := geomSum_mul_one_sub q n
  have hne : (1 : Rat) - q ≠ 0 := by grind
  grind

/-- For `0 ≤ q < 1` every finite geometric sum is
below the infinite-sum value `1 / (1 - q)`: the
normalization sum is approached from below, never
overshot. -/
theorem geomSum_le_inv {q : Rat}
    (h0 : 0 ≤ q) (h1 : q < 1) (n : Nat) :
    geomSum q n ≤ 1 / (1 - q) := by
  rw [geomSum_eq_div (by grind : q ≠ 1)]
  rw [div_le_iff_of_pos (by grind : (0 : Rat) < 1 - q)]
  have hpow : 0 ≤ q ^ n := pow_nonneg h0 n
  have h : (1 / (1 - q)) * (1 - q) = 1 := by grind
  grind

theorem geomSum_lt_inv_succ {q : Rat}
    (h0 : 0 < q) (h1 : q < 1) (n : Nat) :
    geomSum q (n + 1) < 1 / (1 - q) := by
  rw [geomSum_eq_div (by grind : q ≠ 1)]
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 - q)]
  have hpow : 0 < q ^ (n + 1) := pow_pos_of_pos h0 _
  have h : (1 / (1 - q)) * (1 - q) = 1 := by grind
  grind

/-- Splitting a geometric sum at radius `N`: the
part beyond `N` is exactly `q ^ N` times a fresh
geometric sum. This is the algebraic reason the
energy outside radius `N` carries the factor
`(r^2) ^ N` and nothing else. -/
theorem geomSum_split (q : Rat) (n m : Nat) :
    geomSum q (n + m)
      = geomSum q n + q ^ n * geomSum q m := by
  induction m with
  | zero => rw [geomSum_zero]; grind
  | succ k ih =>
    have hidx : n + (k + 1) = (n + k) + 1 := by grind
    rw [hidx, geomSum_succ, geomSum_succ, ih,
      pow_add_rat]
    grind

theorem geomSum_shift_mul (q : Rat) (n : Nat) :
    geomSum q (n + 1) = 1 + q * geomSum q n := by
  have h := geomSum_split q 1 n
  rw [geomSum_one] at h
  have hidx : 1 + n = n + 1 := by grind
  rw [hidx] at h
  grind

/-- Main: geometric sum closed form. The multiplied
identity at every `q`, the divided form away from
`q = 1`, the enclosure `1 ≤ geomSum q (N+1)` and
`geomSum q N ≤ 1 / (1 - q)` for `0 ≤ q < 1`, and
the split at any radius. Every normalization and
tail statement in this project is read off this. -/
theorem geometric_sum_closed :
    ∀ q : Rat, ∀ n : Nat,
      (1 - q) * geomSum q n = 1 - q ^ n
        ∧ (q ≠ 1 →
            geomSum q n = (1 - q ^ n) / (1 - q))
        ∧ (0 ≤ q → q < 1 →
            1 ≤ geomSum q (n + 1)
              ∧ geomSum q n ≤ 1 / (1 - q))
        ∧ (∀ m : Nat,
            geomSum q (n + m)
              = geomSum q n + q ^ n * geomSum q m) := by
  intro q n
  refine ⟨geomSum_mul_one_sub q n, ?_, ?_, ?_⟩
  · intro hq
    exact geomSum_eq_div hq n
  · intro h0 h1
    exact ⟨geomSum_succ_ge_one h0 n,
      geomSum_le_inv h0 h1 n⟩
  · intro m
    exact geomSum_split q n m

/-! ## Moment sums, proved by induction -/

theorem momentSum_zero (q : Rat) :
    momentSum q 0 = 0 := rfl

theorem momentSum_succ (q : Rat) (n : Nat) :
    momentSum q (n + 1)
      = momentSum q n + (n : Rat) * q ^ n := rfl

theorem momentSum_one (q : Rat) :
    momentSum q 1 = 0 := by
  show momentSum q (0 + 1) = 0
  rw [momentSum_succ, momentSum_zero]
  grind

theorem momentSum_two (q : Rat) :
    momentSum q 2 = q := by
  show momentSum q (1 + 1) = q
  rw [momentSum_succ, momentSum_one]
  grind

theorem momentSum_nonneg {q : Rat} (hq : 0 ≤ q)
    (n : Nat) : 0 ≤ momentSum q n := by
  induction n with
  | zero => rw [momentSum_zero]; grind
  | succ k ih =>
    rw [momentSum_succ]
    have h1 := natCast_nonneg k
    have h2 := pow_nonneg hq k
    have h3 := Rat.mul_nonneg h1 h2
    grind

theorem momentSum_mono_succ {q : Rat} (hq : 0 ≤ q)
    (n : Nat) :
    momentSum q n ≤ momentSum q (n + 1) := by
  rw [momentSum_succ]
  have h := Rat.mul_nonneg (natCast_nonneg n)
    (pow_nonneg hq n)
  grind

/-- The moment sum identity in multiplied form:
`(1 - q)^2 * momentSum q N`
`= q - N * q^N + (N - 1) * q^(N+1)`, by induction.
The correction terms are the finite-radius
truncation; both carry the factor `q ^ N`. -/
theorem momentSum_mul_sq (q : Rat) (n : Nat) :
    ((1 - q) * (1 - q)) * momentSum q n
      = q - (n : Rat) * q ^ n
        + ((n : Rat) - 1) * q ^ (n + 1) := by
  induction n with
  | zero =>
    rw [momentSum_zero]
    grind
  | succ k ih =>
    rw [momentSum_succ, Rat.pow_succ, Rat.pow_succ]
    push_cast
    grind

/-- For `0 ≤ q < 1` the finite moment sum is below
the infinite-sum value `q / (1 - q)^2`: the mean
position numerator is approached from below. -/
theorem momentSum_le {q : Rat}
    (h0 : 0 ≤ q) (h1 : q < 1) (n : Nat) :
    momentSum q n
      ≤ q / ((1 - q) * (1 - q)) := by
  have hden : (0 : Rat) < (1 - q) * (1 - q) :=
    Rat.mul_pos (by grind) (by grind)
  rw [le_div_iff_of_pos hden]
  have hformula := momentSum_mul_sq q n
  have hpow : 0 ≤ q ^ n := pow_nonneg h0 n
  have hcorr : (n : Rat) * q ^ n
      - ((n : Rat) - 1) * q ^ (n + 1) ≥ 0 := by
    rw [Rat.pow_succ]
    have hnn := natCast_nonneg n
    have hle : ((n : Rat) - 1) * q ≤ (n : Rat) := by
      have hnq : (n : Rat) * q ≤ (n : Rat) := by
        have h := Rat.mul_le_mul_of_nonneg_left
          (show q ≤ 1 by grind) hnn
        grind
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hle
      hpow
    grind
  grind

end

end LeanPool.DefectBoundState
