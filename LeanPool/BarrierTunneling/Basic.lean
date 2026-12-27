/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Barrier tunnelling: basic definitions

Candidate model only. Claims only what Lean proves.

This project formalizes a declared finite-barrier
model, in the setting of Joseph Bolle's main paper,
Zenodo DOI 10.5281/zenodo.24525538 (CC BY 4.0
background record, distinct from this Apache-2.0 Lean
source by Joe Bolle with Kai). A wave meets a barrier
region made of `n` lattice sites. Inside the barrier
the amplitude is evanescent: each site multiplies it
by a declared per-site decay factor `q` with
`0 < q < 1`. The amplitude after `n` sites is
therefore `a0 * q ^ n`, and the transmitted power
fraction, the transmission, is `(q ^ n) ^ 2`. The
content of the project is what follows from that
specification alone: exponential suppression in the
thickness `n`, exact thickness thresholds for a
target suppression, the resonance exception in which
a detuning parameter can defeat suppression, energy
flux balance in the declared scattering model, the
thickness-versus-decay identifiability tradeoff and
how a second measurement breaks it, and explicit
falsification criteria.

Overlap fence, stated plainly. BounceInterface
proves a sharp-interface reflection law: one interface
between two media, a reflection coefficient from an
impedance ratio, coherent stacks, and lattice flux.
This project proves none of that. Its object is a
finite-thickness region of `n` sites and the
evanescent decay across it; there is no impedance
ratio and no single-interface reflection coefficient
here, and the thickness `n` is the variable under
study. DefectBoundState, concerning a localized state
bound to a defect, is likewise a different object: no
bound-state energy or defect profile appears here.
The shared vocabulary of waves and lattices is the
only overlap.

Declared inputs, cited where used: the per-site
decay factor `q`, the incident amplitude `a0`, the
incident flux, and, in `ResonanceFlux`, a detuning
parameter `d`. Nothing here derives `q` from a
barrier height, a wave energy, or C19 dynamics; the
C19 lattice foundation is Greg D. Partin's
construction (c19-core), credited distinctly, and
Partin is not a coauthor here. A derivation of `q`
from first principles, the continuum limit, phase
coherence beyond the declared detuning model, and
any measured value of `q` remain open and are fenced
as such. All arithmetic is exact over `Rat`; no
floating point and no Mathlib.
-/

namespace LeanPool.BarrierTunneling

public section

/-- Amplitude profile through the barrier, defined
site by site: site `0` carries the incident
amplitude `a0`, and each further site multiplies the
amplitude by the evanescent decay factor `q`. -/
@[expose] def profile (a0 q : Rat) : Nat → Rat
  | 0 => a0
  | n + 1 => q * profile a0 q n

/-- Closed form of the profile: amplitude after `n`
sites is `a0 * q ^ n`. -/
@[expose] def amplitude (a0 q : Rat) (n : Nat) : Rat :=
  a0 * q ^ n

/-- Transmission: transmitted power fraction after
`n` sites, the square of the amplitude ratio
`q ^ n`. -/
@[expose] def transmission (q : Rat) (n : Nat) : Rat :=
  (q ^ n) ^ 2

/-- Transmitted energy flux for incident flux
`incident` in the declared lossless model. -/
@[expose] def transmittedFlux
    (incident q : Rat) (n : Nat) : Rat :=
  incident * transmission q n

/-- Reflected energy flux in the declared lossless
model: the incident flux not transmitted. That this
complements `transmittedFlux` exactly is proved in
`ResonanceFlux`, not assumed here beyond the
definition. -/
@[expose] def reflectedFlux
    (incident q : Rat) (n : Nat) : Rat :=
  incident * (1 - transmission q n)

/-- Product of per-site factors for a heterogeneous
barrier whose sites have different decay factors. -/
@[expose] def prodFactors : List Rat → Rat
  | [] => 1
  | f :: fs => f * prodFactors fs

/-- Amplitude after a heterogeneous barrier: incident
amplitude times the product of the site factors. -/
@[expose] def heteroAmplitude
    (a0 : Rat) (factors : List Rat) : Rat :=
  a0 * prodFactors factors

/-- Geometric sum `1 + r + ... + r ^ (n - 1)`,
defined term by term. With `r = q ^ 2` this is the
total intensity stored across the first `n` sites,
relative to the incident intensity. -/
@[expose] def geomSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum r n + r ^ n

/-- Resonant transmission in the declared detuning
model: with evanescent power factor `x = (q ^ n) ^ 2`
and detuning `d ≥ 0`, transmission is `x / (x + d)`.
Exact resonance is `d = 0`. This is a declared
scattering model, not a derived resonance formula. -/
@[expose] def resonantTransmission
    (q : Rat) (n : Nat) (d : Rat) : Rat :=
  (q ^ n) ^ 2 / ((q ^ n) ^ 2 + d)

/-- Resonant reflection in the same declared model:
`d / (x + d)` with `x = (q ^ n) ^ 2`. -/
@[expose] def resonantReflection
    (q : Rat) (n : Nat) (d : Rat) : Rat :=
  d / ((q ^ n) ^ 2 + d)

/-- Energy flux carried by a wave of amplitude `a`
when the incident flux is `incident` at unit
amplitude: flux is quadratic in amplitude. -/
@[expose] def amplitudeFlux
    (incident a : Rat) : Rat :=
  incident * a ^ 2

/-! ## Order and division helpers

Core `Rat` supplies strict division comparisons and
non-strict multiplication comparisons; the remaining
forms used throughout are derived here once. -/

theorem mul_lt_mul_of_pos_right {a b c : Rat}
    (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hpos := Rat.mul_pos
    (show (0 : Rat) < b - a by grind) hc
  grind

theorem mul_lt_mul_of_pos_left {a b c : Rat}
    (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hpos := Rat.mul_pos
    (show (0 : Rat) < b - a by grind) hc
  grind

theorem mul_le_mul_of_nonneg {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcd
    (show (0 : Rat) ≤ b by grind)
  grind

theorem mul_lt_mul_of_pos {a b c d : Rat}
    (hab : a < b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 < c) : a * c < b * d := by
  have h1 := mul_lt_mul_of_pos_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcd
    (show (0 : Rat) ≤ b by grind)
  grind

theorem mul_lt_mul_of_pos' {a b c d : Rat}
    (hab : a ≤ b) (hcd : c < d)
    (ha : 0 < a) (hc : 0 ≤ c) : a * c < b * d := by
  have h1 := mul_lt_mul_of_pos_right hcd ha
  have h2 := Rat.mul_le_mul_of_nonneg_right hab
    (show (0 : Rat) ≤ d by grind)
  grind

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

theorem div_le_iff_of_pos {a c w : Rat}
    (hw : 0 < w) : a / w ≤ c ↔ a ≤ c * w := by
  constructor
  · intro h
    by_cases hlt : c * w < a
    · have h2 : c < a / w := by
        rw [Rat.lt_div_iff hw]; grind
      grind
    · grind
  · intro h
    exact div_le_of_le_mul hw h

theorem le_div_iff_of_pos {a c w : Rat}
    (hw : 0 < w) : c ≤ a / w ↔ c * w ≤ a := by
  constructor
  · intro h
    by_cases hlt : a < c * w
    · have h2 : a / w < c := by
        rw [Rat.div_lt_iff hw]; grind
      grind
    · grind
  · intro h
    exact le_div_of_mul_le hw h

theorem sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  by_cases ha : 0 ≤ a
  · exact Rat.mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by grind
    have := Rat.mul_nonneg hneg hneg
    grind

theorem sq_pos_of_ne {a : Rat} (ha : a ≠ 0) :
    0 < a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  by_cases hpos : 0 < a
  · exact Rat.mul_pos hpos hpos
  · have hneg : 0 < -a := by grind
    have := Rat.mul_pos hneg hneg
    grind

theorem sq_eq_sq_of_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  by_cases hlt : a < b
  · have h1 : a * a < b * b :=
      mul_lt_mul_of_pos hlt (show a ≤ b by grind)
        (show (0 : Rat) ≤ a by grind) ha
    grind
  · by_cases hgt : b < a
    · have h1 : b * b < a * a :=
        mul_lt_mul_of_pos hgt (show b ≤ a by grind)
          (show (0 : Rat) ≤ b by grind) hb
      grind
    · grind

theorem mul_ne_zero_of_ne {a b : Rat}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hzero
  by_cases ha' : 0 < a
  · by_cases hb' : 0 < b
    · have := Rat.mul_pos ha' hb'; grind
    · have := Rat.mul_pos ha'
        (show (0 : Rat) < -b by grind)
      grind
  · by_cases hb' : 0 < b
    · have := Rat.mul_pos (show (0 : Rat) < -a by grind)
        hb'
      grind
    · have := Rat.mul_pos (show (0 : Rat) < -a by grind)
        (show (0 : Rat) < -b by grind)
      grind

/-! ## Powers over `Rat`, proved by induction -/

theorem pow_succ_eq (q : Rat) (n : Nat) :
    q ^ (n + 1) = q ^ n * q := by grind

theorem pow_add_eq (q : Rat) (n m : Nat) :
    q ^ (n + m) = q ^ n * q ^ m := by
  induction m with
  | zero => grind
  | succ k ih =>
    have hstep : n + (k + 1) = (n + k) + 1 := by
      omega
    rw [hstep, pow_succ_eq, ih, pow_succ_eq]
    grind

theorem mul_pow_eq (a b : Rat) (n : Nat) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => grind
  | succ k ih => rw [pow_succ_eq, ih]; grind

theorem pow_mul_eq (q : Rat) (m n : Nat) :
    (q ^ m) ^ n = q ^ (m * n) := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_eq, ih]
    have hstep : m * (k + 1) = m * k + m := by
      grind
    rw [hstep, pow_add_eq]

theorem sq_pow_eq (q : Rat) (n : Nat) :
    (q ^ n) ^ 2 = (q ^ 2) ^ n := by
  induction n with
  | zero => grind
  | succ k ih => rw [pow_succ_eq, pow_succ_eq]; grind

theorem one_pow_eq (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => grind
  | succ k ih => rw [pow_succ_eq, ih]; grind

theorem pow_pos_of_pos {q : Rat} (hq : 0 < q)
    (n : Nat) : 0 < q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_eq]
    exact Rat.mul_pos ih hq

theorem pow_ne_zero_of_ne {q : Rat} (hq : q ≠ 0)
    (n : Nat) : q ^ n ≠ 0 := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_eq]
    exact mul_ne_zero_of_ne ih hq

theorem pow_nonneg_of_nonneg {q : Rat} (hq : 0 ≤ q)
    (n : Nat) : 0 ≤ q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_eq]
    exact Rat.mul_nonneg ih hq

theorem pow_le_one {q : Rat} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (n : Nat) : q ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_eq]
    have h := mul_le_mul_of_nonneg ih hq1
      (pow_nonneg_of_nonneg hq0 k) hq0
    grind

theorem pow_lt_one {q : Rat} (hq0 : 0 < q)
    (hq1 : q < 1) {n : Nat} (hn : 0 < n) :
    q ^ n < 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [pow_succ_eq]
    have hle : q ^ k ≤ 1 :=
      pow_le_one (show (0 : Rat) ≤ q by grind)
        (show q ≤ 1 by grind) k
    have hpos := pow_pos_of_pos hq0 k
    have h := mul_lt_mul_of_pos hq1 hle
      (show (0 : Rat) ≤ q by grind) hpos
    grind

theorem pow_le_mono_base {a b : Rat}
    (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_eq, pow_succ_eq]
    exact mul_le_mul_of_nonneg ih hab
      (pow_nonneg_of_nonneg ha k) ha

theorem pow_strict_mono_base {a b : Rat}
    (ha : 0 < a) (hab : a < b) {n : Nat}
    (hn : 0 < n) : a ^ n < b ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [pow_succ_eq, pow_succ_eq]
    have hle : a ^ k ≤ b ^ k :=
      pow_le_mono_base (show (0 : Rat) ≤ a by grind)
        (show a ≤ b by grind) k
    exact mul_lt_mul_of_pos' hle hab
      (pow_pos_of_pos ha k)
      (show (0 : Rat) ≤ a by grind)

theorem pow_eq_base_of_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) {n : Nat}
    (hn : 0 < n) (h : a ^ n = b ^ n) : a = b := by
  by_cases hlt : a < b
  · have := pow_strict_mono_base ha hlt hn
    grind
  · by_cases hgt : b < a
    · have := pow_strict_mono_base hb hgt hn
      grind
    · grind

theorem pow_le_mono_exp {q : Rat} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {n m : Nat} (h : n ≤ m) :
    q ^ m ≤ q ^ n := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, m = n + k :=
    ⟨m - n, by omega⟩
  rw [hk, pow_add_eq]
  have hle : q ^ k ≤ 1 := pow_le_one hq0 hq1 k
  have hpos : 0 ≤ q ^ n := pow_nonneg_of_nonneg hq0 n
  have hmul := Rat.mul_le_mul_of_nonneg_left hle hpos
  grind

theorem pow_strict_anti_exp {q : Rat} (hq0 : 0 < q)
    (hq1 : q < 1) {n m : Nat} (h : n < m) :
    q ^ m < q ^ n := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, m = n + (k + 1) :=
    ⟨m - n - 1, by omega⟩
  rw [hk, pow_add_eq]
  have hlt : q ^ (k + 1) < 1 :=
    pow_lt_one hq0 hq1 (by omega)
  have hpos := pow_pos_of_pos hq0 n
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  grind

/-! ## The profile and its closed form -/

theorem profile_zero (a0 q : Rat) :
    profile a0 q 0 = a0 := rfl

theorem profile_succ (a0 q : Rat) (n : Nat) :
    profile a0 q (n + 1) = q * profile a0 q n := rfl

/-- Main: the site-by-site profile has the closed
form `a0 * q ^ n`, each site multiplies the amplitude
by exactly `q`, and for a positive incident amplitude
and `0 < q < 1` the profile is positive and strictly
decreasing in the number of sites. Evanescent decay
is geometric, by induction on sites. -/
theorem profile_closed_form {a0 q : Rat}
    (ha0 : 0 < a0) (hq0 : 0 < q) (hq1 : q < 1)
    (n : Nat) :
    profile a0 q n = amplitude a0 q n
      ∧ profile a0 q (n + 1) = q * profile a0 q n
      ∧ 0 < profile a0 q n
      ∧ profile a0 q (n + 1) < profile a0 q n := by
  have hclosed : profile a0 q n = a0 * q ^ n := by
    induction n with
    | zero => grind [profile]
    | succ k ih =>
      rw [profile_succ, ih, pow_succ_eq]
      grind
  refine ⟨?_, profile_succ a0 q n, ?_, ?_⟩
  · unfold amplitude; exact hclosed
  · rw [hclosed]
    exact Rat.mul_pos ha0 (pow_pos_of_pos hq0 n)
  · rw [profile_succ]
    have hpos : 0 < profile a0 q n := by
      rw [hclosed]
      exact Rat.mul_pos ha0 (pow_pos_of_pos hq0 n)
    have h := mul_lt_mul_of_pos_right hq1 hpos
    grind

theorem amplitude_zero (a0 q : Rat) :
    amplitude a0 q 0 = a0 := by
  unfold amplitude; grind

theorem amplitude_succ (a0 q : Rat) (n : Nat) :
    amplitude a0 q (n + 1)
      = q * amplitude a0 q n := by
  unfold amplitude
  rw [pow_succ_eq]; grind

theorem amplitude_add_sites (a0 q : Rat)
    (n m : Nat) :
    amplitude a0 q (n + m)
      = amplitude (amplitude a0 q n) q m := by
  unfold amplitude
  rw [pow_add_eq]; grind

theorem amplitude_ratio {a0 q : Rat}
    (ha0 : a0 ≠ 0) (hq : q ≠ 0) (n : Nat) :
    amplitude a0 q (n + 1) / amplitude a0 q n = q := by
  rw [amplitude_succ]
  unfold amplitude
  have hne : a0 * q ^ n ≠ 0 :=
    mul_ne_zero_of_ne ha0 (pow_ne_zero_of_ne hq n)
  grind

/-! ## Transmission, first facts -/

theorem transmission_zero (q : Rat) :
    transmission q 0 = 1 := by
  unfold transmission; grind

theorem transmission_succ (q : Rat) (n : Nat) :
    transmission q (n + 1)
      = q ^ 2 * transmission q n := by
  unfold transmission
  rw [pow_succ_eq]; grind

/-- Main: transmission is the exponential
`(q ^ 2) ^ n`, equivalently `q ^ (2 * n)`; for
`0 < q ≤ 1` it lies in `(0, 1]`, and for `0 < q < 1`
and at least one site it is strictly below `1`. The
per-site power factor is `q ^ 2`, so power decays
twice as fast in the exponent as amplitude. -/
theorem transmission_pow_form {q : Rat}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : Nat) :
    transmission q n = (q ^ 2) ^ n
      ∧ transmission q n = q ^ (2 * n)
      ∧ 0 < transmission q n
      ∧ transmission q n ≤ 1
      ∧ (q < 1 → 0 < n → transmission q n < 1) := by
  unfold transmission
  refine ⟨sq_pow_eq q n, ?_, ?_, ?_, ?_⟩
  · have h1 := sq_pow_eq q n
    have h2 := pow_mul_eq q 2 n
    grind
  · exact sq_pos_of_ne (by
      have := pow_pos_of_pos hq0 n; grind)
  · have hle : q ^ n ≤ 1 :=
      pow_le_one (show (0 : Rat) ≤ q by grind) hq1 n
    have hpos : 0 ≤ q ^ n :=
      pow_nonneg_of_nonneg (show (0 : Rat) ≤ q by grind) n
    have h := mul_le_mul_of_nonneg hle hle hpos hpos
    grind
  · intro hq1' hn
    have hlt : q ^ n < 1 := pow_lt_one hq0 hq1' hn
    have hpos : 0 < q ^ n := pow_pos_of_pos hq0 n
    have h := mul_lt_mul_of_pos hlt
      (show q ^ n ≤ 1 by grind)
      (show (0 : Rat) ≤ q ^ n by grind) hpos
    grind

theorem transmission_pos {q : Rat} (hq : 0 < q)
    (n : Nat) : 0 < transmission q n := by
  unfold transmission
  exact sq_pos_of_ne (pow_ne_zero_of_ne
    (show q ≠ 0 by grind) n)

theorem transmission_ne_zero {q : Rat} (hq : q ≠ 0)
    (n : Nat) : transmission q n ≠ 0 := by
  unfold transmission
  have hpos := sq_pos_of_ne (pow_ne_zero_of_ne hq n)
  grind

end

end LeanPool.BarrierTunneling
