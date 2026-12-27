/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Vortex core interface: peak and reciprocal pair

Known relations, stated plainly: a point vortex
outside its core has tangential speed given by a
declared circulation coefficient over radius, and
inside a finite core the speed rises from zero at
the centre instead of diverging. The vortex record
(Rankine combined vortex and Lamb-Oseen core
profiles) is cited qualitatively only; no measured
value is used anywhere, and no DOI is asserted for
it in this package. Candidate: the interface width
sigma is the core radius, and the speed profile is
the declared coefficient times radius over radius
squared plus sigma squared, with the coefficient
absorbing the known constants and declared, not
assigned. That profile has an interior peak
exactly at radius sigma, rises strictly inside the
core, falls strictly outside it, and gives equal
speeds at reciprocal radii whose product is sigma
squared. The peak location, the reciprocal pair,
and the two-sided monotonicity are the
discriminator: a sharp point vortex has none of
them. Distinct from BounceInterface (reflection at
a density step), CasimirInterfaceGap (boundary
force), and DiffusionWidthInterface (intercept
readout): here width is read from where the speed
turns over. Interval feasibility built in from
the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known vortex
relations and the specified dynamics. No values
are assigned and no data is invented. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; squares are carried as
repeated multiplication, no root, no pi, and no
floating point.
-/

namespace LeanPool.VortexCoreInterface

public section

/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_pos {a : Rat} (ha : 0 < a) :
    0 < a * a :=
  Rat.mul_pos ha ha

theorem mul_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b :=
  Rat.mul_pos ha hb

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
  · have hpos := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem div_lt_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]

theorem lt_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a < b / c ↔ a * c < b := by
  rw [Rat.lt_div_iff hc]

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    by_cases he : a / c = b
    · have h2 : a = b * c := by
        have h3 := congrArg (fun x => x * c) he
        rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at h3
        exact h3
      grind
    · have hlt : a / c < b := by grind
      rw [Rat.div_lt_iff hc] at hlt
      grind
  · intro h
    by_cases he : a = b * c
    · have h2 : a / c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b * c := by grind
      have h3 := (Rat.div_lt_iff hc).mpr hlt
      grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    by_cases he : a = b / c
    · have h2 : a * c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b / c := by grind
      rw [Rat.lt_div_iff hc] at hlt
      grind
  · intro h
    by_cases he : a * c = b
    · have h2 : a = b / c := by
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a * c < b := by grind
      have h3 := (Rat.lt_div_iff hc).mpr hlt
      grind

theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_of_pos hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, le_div_iff_of_pos hd]

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n := by
  induction n with
  | zero => omega
  | succ k _ =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]
    have hnn := nat_cast_nonneg k
    grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat)) ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## Candidate definitions -/

/-- Core denominator: radius squared plus width
squared, squares as repeated multiplication. -/
@[expose] def denom (sigma r : Rat) : Rat :=
  r * r + sigma * sigma

/-- Candidate tangential speed at radius `r` for a
vortex of declared circulation coefficient `G` and
core width `sigma`. -/
@[expose] def speed (G sigma r : Rat) : Rat :=
  G * r / denom sigma r

/-- Angular rate readout: coefficient over the core
denominator. Speed is radius times angular rate. -/
@[expose] def angular (G sigma r : Rat) : Rat :=
  G / denom sigma r

/-- Circulation fraction: radius squared over the
core denominator, the share of the declared
coefficient a radius readout recovers. -/
@[expose] def circFrac (sigma r : Rat) : Rat :=
  r * r / denom sigma r

/-- Peak speed, attained at radius equal to width. -/
@[expose] def peakSpeed (G sigma : Rat) : Rat :=
  G / (2 * sigma)

/-- Sharp point-vortex speed at zero width. -/
@[expose] def sharpSpeed (G r : Rat) : Rat :=
  G / r

/-- Width squared recovered from an angular readout
at a known radius. -/
@[expose] def recoveredSq (G r a : Rat) : Rat :=
  G / a - r * r

/-- Width recovered from a peak-speed readout. -/
@[expose] def recoveredWidthFromPeak
    (G p : Rat) : Rat :=
  G / (2 * p)

/-- Reciprocal partner radius: width squared over
radius. Partner radii read equal speeds. -/
@[expose] def partner (sigma r : Rat) : Rat :=
  sigma * sigma / r

/-- Radius ramp: start plus one declared increment
per step. -/
@[expose] def ramp (r0 d : Rat) (n : Nat) : Rat :=
  r0 + n * d

/-- Accumulated phase at a fixed radius: one
angular step per count. -/
@[expose] def phaseSum (G sigma r : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => phaseSum G sigma r n + angular G sigma r

/-- Accumulated speed readout at a fixed radius. -/
@[expose] def speedSum (G sigma r : Rat) :
    Nat -> Rat
  | 0 => 0
  | n + 1 => speedSum G sigma r n + speed G sigma r

theorem denom_def (sigma r : Rat) :
    denom sigma r = r * r + sigma * sigma := rfl

theorem speed_def (G sigma r : Rat) :
    speed G sigma r = G * r / denom sigma r := rfl

theorem angular_def (G sigma r : Rat) :
    angular G sigma r = G / denom sigma r := rfl

theorem circFrac_def (sigma r : Rat) :
    circFrac sigma r = r * r / denom sigma r := rfl

theorem peakSpeed_def (G sigma : Rat) :
    peakSpeed G sigma = G / (2 * sigma) := rfl

theorem sharpSpeed_def (G r : Rat) :
    sharpSpeed G r = G / r := rfl

theorem recoveredSq_def (G r a : Rat) :
    recoveredSq G r a = G / a - r * r := rfl

theorem partner_def (sigma r : Rat) :
    partner sigma r = sigma * sigma / r := rfl

theorem ramp_def (r0 d : Rat) (n : Nat) :
    ramp r0 d n = r0 + n * d := rfl

/-! ## Profile facts -/

theorem denom_pos {sigma r : Rat} (hs : 0 < sigma) :
    0 < denom sigma r := by
  have hss : 0 < sigma * sigma := sq_pos_of_pos hs
  have hrr : 0 ≤ r * r := sq_nonneg r
  show 0 < r * r + sigma * sigma
  grind

theorem denom_pos_of_radius {sigma r : Rat}
    (hr : 0 < r) : 0 < denom sigma r := by
  have hrr : 0 < r * r := sq_pos_of_pos hr
  have hss : 0 ≤ sigma * sigma := sq_nonneg sigma
  show 0 < r * r + sigma * sigma
  grind

theorem denom_ne_zero {sigma r : Rat} (hs : 0 < sigma) :
    denom sigma r ≠ 0 := by
  have h : 0 < denom sigma r := denom_pos hs
  grind

theorem speed_pos {G sigma r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr : 0 < r) :
    0 < speed G sigma r :=
  div_pos_of_pos_of_pos (Rat.mul_pos hG hr)
    (denom_pos hs)

theorem speed_nonneg {G sigma r : Rat} (hG : 0 ≤ G)
    (hs : 0 < sigma) (hr : 0 ≤ r) :
    0 ≤ speed G sigma r :=
  div_nonneg_of_nonneg_of_pos
    (Rat.mul_nonneg hG hr) (denom_pos hs)

theorem speed_zero_radius (G sigma : Rat) :
    speed G sigma 0 = 0 := by
  show G * 0 / denom sigma 0 = 0
  grind

theorem angular_pos {G sigma r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) : 0 < angular G sigma r :=
  div_pos_of_pos_of_pos hG (denom_pos hs)

theorem speed_eq_radius_mul_angular
    (G sigma r : Rat) :
    speed G sigma r = r * angular G sigma r := by
  show G * r / denom sigma r
      = r * (G / denom sigma r)
  by_cases hd : denom sigma r = 0
  · rw [hd]; grind
  · grind

theorem speed_at_peak {G sigma : Rat}
    (hs : 0 < sigma) :
    speed G sigma sigma = peakSpeed G sigma := by
  have hd : denom sigma sigma ≠ 0 := denom_ne_zero hs
  have hsne : sigma ≠ 0 := by grind
  show G * sigma / (sigma * sigma + sigma * sigma)
      = G / (2 * sigma)
  grind

theorem angular_at_zero {G sigma : Rat}
    (_hs : 0 < sigma) :
    angular G sigma 0 = G / (sigma * sigma) := by
  show G / (0 * 0 + sigma * sigma)
      = G / (sigma * sigma)
  grind

theorem circFrac_at_peak {sigma : Rat}
    (hs : 0 < sigma) : circFrac sigma sigma = 1 / 2 := by
  have hd : denom sigma sigma ≠ 0 := denom_ne_zero hs
  show sigma * sigma / (sigma * sigma + sigma * sigma)
      = 1 / 2
  have hss : sigma * sigma ≠ 0 :=
    by have := sq_pos_of_pos hs; grind
  grind

theorem circFrac_nonneg {sigma r : Rat}
    (hs : 0 < sigma) :
    0 ≤ circFrac sigma r :=
  div_nonneg_of_nonneg_of_pos (sq_nonneg r)
    (denom_pos hs)

theorem circFrac_lt_one {sigma r : Rat}
    (hs : 0 < sigma) : circFrac sigma r < 1 := by
  rw [circFrac_def, div_lt_iff_of_pos (denom_pos hs)]
  have hss : 0 < sigma * sigma := sq_pos_of_pos hs
  show r * r < 1 * (r * r + sigma * sigma)
  grind

theorem radius_mul_speed {G sigma r : Rat} :
    r * speed G sigma r = G * circFrac sigma r := by
  by_cases hd : denom sigma r = 0
  · show r * (G * r / denom sigma r)
        = G * (r * r / denom sigma r)
    rw [hd]; grind
  · show r * (G * r / denom sigma r)
        = G * (r * r / denom sigma r)
    grind

theorem speed_lt_sharp {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r) :
    speed G sigma r < sharpSpeed G r := by
  show G * r / denom sigma r < G / r
  rw [div_lt_div_of_pos (denom_pos hs) hr]
  have hss : 0 < sigma * sigma := sq_pos_of_pos hs
  have hGr : 0 < G * r := Rat.mul_pos hG hr
  have key : G * r * r < G * denom sigma r := by
    have h1 : G * denom sigma r
        = G * r * r + G * (sigma * sigma) := by
      show G * (r * r + sigma * sigma)
          = G * r * r + G * (sigma * sigma)
      grind
    have h2 : 0 < G * (sigma * sigma) :=
      Rat.mul_pos hG hss
    grind
  grind

theorem speed_ratio_sharp {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r) :
    speed G sigma r / sharpSpeed G r
      = circFrac sigma r := by
  have hd : denom sigma r ≠ 0 := denom_ne_zero hs
  have hGne : G ≠ 0 := by grind
  have hrne : r ≠ 0 := by grind
  show (G * r / denom sigma r) / (G / r)
      = r * r / denom sigma r
  grind

theorem peak_gap_exact {G sigma r : Rat}
    (hs : 0 < sigma) :
    peakSpeed G sigma - speed G sigma r
      = G * ((r - sigma) * (r - sigma))
        / (2 * sigma * denom sigma r) := by
  have hd : denom sigma r ≠ 0 := denom_ne_zero hs
  have hsne : sigma ≠ 0 := by grind
  have hd2 : r * r + sigma * sigma ≠ 0 := by
    have hpos : 0 < r * r + sigma * sigma := by
      have hss : 0 < sigma * sigma := sq_pos_of_pos hs
      have hrr : 0 ≤ r * r := sq_nonneg r
      grind
    grind
  show G / (2 * sigma) - G * r / (r * r + sigma * sigma)
      = G * ((r - sigma) * (r - sigma))
        / (2 * sigma * (r * r + sigma * sigma))
  grind

theorem speed_le_peak {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (_hr : 0 ≤ r) :
    speed G sigma r ≤ peakSpeed G sigma := by
  have hgap := peak_gap_exact (G := G) (r := r) hs
  have hnum : 0 ≤ G * ((r - sigma) * (r - sigma)) :=
    Rat.mul_nonneg (by grind) (sq_nonneg (r - sigma))
  have hden : 0 < 2 * sigma * denom sigma r :=
    Rat.mul_pos (by grind) (denom_pos hs)
  have hfrac : 0 ≤ G * ((r - sigma) * (r - sigma))
      / (2 * sigma * denom sigma r) :=
    div_nonneg_of_nonneg_of_pos hnum hden
  grind

theorem speed_eq_peak_iff {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (_hr : 0 ≤ r) :
    speed G sigma r = peakSpeed G sigma ↔ r = sigma := by
  constructor
  · intro h
    have hgap := peak_gap_exact (G := G) (r := r) hs
    have hzero : G * ((r - sigma) * (r - sigma))
        / (2 * sigma * denom sigma r) = 0 := by grind
    have hden : 2 * sigma * denom sigma r ≠ 0 := by
      have hpos : 0 < 2 * sigma * denom sigma r :=
        Rat.mul_pos (by grind) (denom_pos hs)
      grind
    have hnum : G * ((r - sigma) * (r - sigma)) = 0 := by
      apply Classical.byContradiction
      intro hne
      have hfrac : G * ((r - sigma) * (r - sigma))
          / (2 * sigma * denom sigma r) ≠ 0 := by grind
      grind
    have hsq : (r - sigma) * (r - sigma) = 0 := by
      apply Classical.byContradiction
      intro hne
      have : G * ((r - sigma) * (r - sigma)) ≠ 0 := by
        grind
      grind
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < (r - sigma) * (r - sigma) := by
      by_cases hsign : 0 < r - sigma
      · exact Rat.mul_pos hsign hsign
      · have hneg : r - sigma < 0 := by grind
        have h2 : 0 < -(r - sigma) := by grind
        have h3 := Rat.mul_pos h2 h2
        grind
    grind
  · intro h
    rw [h]
    exact speed_at_peak hs

theorem speed_factor_diff {G sigma r1 r2 : Rat} :
    G * r2 * denom sigma r1 - G * r1 * denom sigma r2
      = G * (r2 - r1) * (sigma * sigma - r1 * r2) := by
  show G * r2 * (r1 * r1 + sigma * sigma)
      - G * r1 * (r2 * r2 + sigma * sigma)
    = G * (r2 - r1) * (sigma * sigma - r1 * r2)
  grind

theorem speed_lt_speed_of_factor_pos
    {G sigma r1 r2 : Rat} (_hG : 0 < G) (hs : 0 < sigma)
    (hfact : 0 < G * (r2 - r1)
      * (sigma * sigma - r1 * r2)) :
    speed G sigma r1 < speed G sigma r2 := by
  show G * r1 / denom sigma r1
      < G * r2 / denom sigma r2
  rw [div_lt_div_of_pos (denom_pos hs) (denom_pos hs)]
  have hdiff := speed_factor_diff
    (G := G) (sigma := sigma) (r1 := r1) (r2 := r2)
  grind

theorem speed_mono_inside {G sigma r1 r2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (h1 : 0 < r1)
    (h2 : r1 < r2) (h3 : r2 ≤ sigma) :
    speed G sigma r1 < speed G sigma r2 := by
  apply speed_lt_speed_of_factor_pos hG hs
  have hprod : r1 * r2 < sigma * sigma := by
    have ha : r1 * r2 < sigma * r2 :=
      Rat.mul_lt_mul_of_pos_right (by grind)
        (by grind : (0 : Rat) < r2)
    have hb : sigma * r2 ≤ sigma * sigma :=
      Rat.mul_le_mul_of_nonneg_left h3 (by grind)
    grind
  have hpos1 : 0 < G * (r2 - r1) :=
    Rat.mul_pos hG (by grind)
  exact Rat.mul_pos hpos1 (by grind)

theorem speed_mono_outside {G sigma r1 r2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (h1 : sigma ≤ r1)
    (h2 : r1 < r2) :
    speed G sigma r2 < speed G sigma r1 := by
  have hswap := speed_lt_speed_of_factor_pos
    (G := G) (sigma := sigma) (r1 := r2) (r2 := r1)
    hG hs ?_
  · exact hswap
  · have hprod : sigma * sigma < r2 * r1 := by
      have ha : sigma * sigma ≤ r1 * sigma :=
        Rat.mul_le_mul_of_nonneg_right h1 (by grind)
      have hb : r1 * sigma < r1 * r2 :=
        Rat.mul_lt_mul_of_pos_left (by grind)
          (by grind : (0 : Rat) < r1)
      grind
    have hneg1 : G * (r1 - r2) < 0 := by
      have hpos : 0 < G * (r2 - r1) :=
        Rat.mul_pos hG (by grind)
      grind
    have hneg2 : sigma * sigma - r2 * r1 < 0 := by
      grind
    have hpos : 0 < (-(G * (r1 - r2)))
        * (-(sigma * sigma - r2 * r1)) :=
      Rat.mul_pos (by grind) (by grind)
    grind

theorem speed_eq_of_product {G sigma r1 r2 : Rat}
    (hs : 0 < sigma) (h : r1 * r2 = sigma * sigma) :
    speed G sigma r1 = speed G sigma r2 := by
  have hd1 : r1 * r1 + sigma * sigma ≠ 0 := by
    have hpos : 0 < r1 * r1 + sigma * sigma := by
      have hss : 0 < sigma * sigma := sq_pos_of_pos hs
      have hrr : 0 ≤ r1 * r1 := sq_nonneg r1
      grind
    grind
  have hd2 : r2 * r2 + sigma * sigma ≠ 0 := by
    have hpos : 0 < r2 * r2 + sigma * sigma := by
      have hss : 0 < sigma * sigma := sq_pos_of_pos hs
      have hrr : 0 ≤ r2 * r2 := sq_nonneg r2
      grind
    grind
  show G * r1 / (r1 * r1 + sigma * sigma)
      = G * r2 / (r2 * r2 + sigma * sigma)
  grind

theorem speed_eq_iff {G sigma r1 r2 : Rat}
    (_hG : 0 < G) (hs : 0 < sigma)
    (_h1 : 0 < r1) (_h2 : 0 < r2) :
    speed G sigma r1 = speed G sigma r2
      ↔ r1 = r2 ∨ r1 * r2 = sigma * sigma := by
  constructor
  · intro h
    have hfact := speed_factor_diff
      (G := G) (sigma := sigma) (r1 := r1) (r2 := r2)
    have hcross : G * r2 * denom sigma r1
        = G * r1 * denom sigma r2 := by
      have hd1 : denom sigma r1 ≠ 0 := denom_ne_zero hs
      have hd2 : denom sigma r2 ≠ 0 := denom_ne_zero hs
      have he : G * r1 / denom sigma r1
          = G * r2 / denom sigma r2 := h
      grind
    have hzero : G * (r2 - r1)
        * (sigma * sigma - r1 * r2) = 0 := by grind
    by_cases hdiff : r2 - r1 = 0
    · left; grind
    · right
      apply Classical.byContradiction
      intro hne
      have hprod : G * (r2 - r1)
          * (sigma * sigma - r1 * r2) ≠ 0 := by grind
      grind
  · intro h
    cases h with
    | inl he => rw [he]
    | inr hp => exact speed_eq_of_product hs hp

theorem partner_product {sigma r : Rat} (hr : r ≠ 0) :
    r * partner sigma r = sigma * sigma := by
  show r * (sigma * sigma / r) = sigma * sigma
  grind

theorem partner_pos {sigma r : Rat} (hs : 0 < sigma)
    (hr : 0 < r) : 0 < partner sigma r :=
  div_pos_of_pos_of_pos (sq_pos_of_pos hs) hr

theorem speed_partner {G sigma r : Rat}
    (hs : 0 < sigma) (hr : r ≠ 0) :
    speed G sigma (partner sigma r)
      = speed G sigma r := by
  have h := speed_eq_of_product
    (G := G) (sigma := sigma) (r1 := r)
    (r2 := partner sigma r) hs (partner_product hr)
  grind

theorem angular_anti_radius {G sigma r1 r2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (h1 : 0 ≤ r1) (h2 : r1 < r2) :
    angular G sigma r2 < angular G sigma r1 := by
  show G / denom sigma r2 < G / denom sigma r1
  rw [div_lt_div_of_pos (denom_pos hs) (denom_pos hs)]
  have hsq : r1 * r1 < r2 * r2 := by
    have ha : r1 * r1 ≤ r1 * r2 :=
      Rat.mul_le_mul_of_nonneg_left (by grind) h1
    have hb : r1 * r2 < r2 * r2 :=
      Rat.mul_lt_mul_of_pos_right h2 (by grind)
    grind
  have hpos : 0 < G * (r2 * r2 - r1 * r1) :=
    Rat.mul_pos hG (by grind)
  show G * (r1 * r1 + sigma * sigma)
      < G * (r2 * r2 + sigma * sigma)
  grind

theorem angular_eq_iff {G sigma r1 r2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (h1 : 0 < r1) (h2 : 0 < r2) :
    angular G sigma r1 = angular G sigma r2
      ↔ r1 = r2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    by_cases hlt : r1 < r2
    · have hanti := angular_anti_radius hG hs (by grind) hlt
      grind
    · have hlt2 : r2 < r1 := by grind
      have hanti := angular_anti_radius hG hs (by grind) hlt2
      grind
  · intro h; rw [h]

theorem speed_anti_width {G s1 s2 r : Rat}
    (hG : 0 < G) (hs1 : 0 < s1) (h : s1 < s2)
    (hr : 0 < r) :
    speed G s2 r < speed G s1 r := by
  show G * r / denom s2 r < G * r / denom s1 r
  rw [div_lt_div_of_pos (denom_pos (by grind))
    (denom_pos hs1)]
  have hsq : s1 * s1 < s2 * s2 := by
    have ha : s1 * s1 ≤ s1 * s2 :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
    have hb : s1 * s2 < s2 * s2 :=
      Rat.mul_lt_mul_of_pos_right h (by grind)
    grind
  have hpos : 0 < G * r * (s2 * s2 - s1 * s1) :=
    Rat.mul_pos (Rat.mul_pos hG hr) (by grind)
  show G * r * (r * r + s1 * s1)
      < G * r * (r * r + s2 * s2)
  grind

theorem angular_anti_width {G s1 s2 r : Rat}
    (hG : 0 < G) (hs1 : 0 < s1) (h : s1 < s2) :
    angular G s2 r < angular G s1 r := by
  show G / denom s2 r < G / denom s1 r
  rw [div_lt_div_of_pos (denom_pos (by grind))
    (denom_pos hs1)]
  have hsq : s1 * s1 < s2 * s2 := by
    have ha : s1 * s1 ≤ s1 * s2 :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
    have hb : s1 * s2 < s2 * s2 :=
      Rat.mul_lt_mul_of_pos_right h (by grind)
    grind
  have hpos : 0 < G * (s2 * s2 - s1 * s1) :=
    Rat.mul_pos hG (by grind)
  show G * (r * r + s1 * s1) < G * (r * r + s2 * s2)
  grind

theorem recoveredSq_angular {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) :
    recoveredSq G r (angular G sigma r)
      = sigma * sigma := by
  have hd : denom sigma r ≠ 0 := denom_ne_zero hs
  have hGne : G ≠ 0 := by grind
  have hden : denom sigma r = r * r + sigma * sigma := rfl
  have hd2 : r * r + sigma * sigma ≠ 0 := by grind
  show G / (G / (r * r + sigma * sigma)) - r * r
      = sigma * sigma
  grind

theorem recoveredWidthFromPeak_peak
    {G sigma : Rat} (hG : 0 < G) (hs : 0 < sigma) :
    recoveredWidthFromPeak G (peakSpeed G sigma)
      = sigma := by
  have hGne : G ≠ 0 := by grind
  have hsne : sigma ≠ 0 := by grind
  show G / (2 * (G / (2 * sigma))) = sigma
  grind

theorem circFrac_half_iff {sigma r : Rat}
    (hs : 0 < sigma) (hr : 0 < r) :
    1 / 2 ≤ circFrac sigma r ↔ sigma ≤ r := by
  show 1 / 2 ≤ r * r / denom sigma r ↔ sigma ≤ r
  rw [le_div_iff_of_pos (denom_pos hs)]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hlt
    have hlt2 : r < sigma := by grind
    have hsq : r * r < sigma * sigma := by
      have ha : r * r ≤ r * sigma :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
      have hb : r * sigma < sigma * sigma :=
        Rat.mul_lt_mul_of_pos_right hlt2 hs
      grind
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    grind
  · intro h
    have hsq : sigma * sigma ≤ r * r := by
      have ha : sigma * sigma ≤ sigma * r :=
        Rat.mul_le_mul_of_nonneg_left h (by grind)
      have hb : sigma * r ≤ r * r :=
        Rat.mul_le_mul_of_nonneg_right h (by grind)
      grind
    show 1 / 2 * (r * r + sigma * sigma) ≤ r * r
    grind

theorem angular_threshold {G sigma r t : Rat}
    (_hG : 0 < G) (hs : 0 < sigma) (ht : 0 < t) :
    t ≤ angular G sigma r
      ↔ r * r ≤ G / t - sigma * sigma := by
  show t ≤ G / denom sigma r
      ↔ r * r ≤ G / t - sigma * sigma
  rw [le_div_iff_of_pos (denom_pos hs)]
  constructor
  · intro h
    have h2 : t * denom sigma r ≤ G := h
    have h3 : denom sigma r ≤ G / t := by
      rw [le_div_iff_of_pos ht]
      grind
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    show r * r ≤ G / t - sigma * sigma
    grind
  · intro h
    have h3 : denom sigma r ≤ G / t := by
      show r * r + sigma * sigma ≤ G / t
      grind
    rw [le_div_iff_of_pos ht] at h3
    show t * denom sigma r ≤ G
    grind

/-! ## Main declarations: profile -/

theorem core_profile_exact {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r) :
    0 < speed G sigma r
      ∧ speed G sigma 0 = 0
      ∧ speed G sigma sigma = peakSpeed G sigma
      ∧ speed G sigma r = r * angular G sigma r
      ∧ r * speed G sigma r = G * circFrac sigma r
      ∧ speed G sigma r < sharpSpeed G r
      ∧ speed G sigma r / sharpSpeed G r
        = circFrac sigma r
      ∧ circFrac sigma sigma = 1 / 2
      ∧ 0 ≤ circFrac sigma r ∧ circFrac sigma r < 1
      ∧ angular G sigma 0 = G / (sigma * sigma) := by
  refine ⟨speed_pos hG hs hr, speed_zero_radius G sigma,
    speed_at_peak hs, speed_eq_radius_mul_angular G sigma r,
    radius_mul_speed, speed_lt_sharp hG hs hr,
    speed_ratio_sharp hG hs hr, circFrac_at_peak hs,
    circFrac_nonneg hs, circFrac_lt_one hs,
    angular_at_zero hs⟩

theorem peak_maximum {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 ≤ r) :
    speed G sigma r ≤ peakSpeed G sigma
      ∧ (speed G sigma r = peakSpeed G sigma
        ↔ r = sigma)
      ∧ peakSpeed G sigma - speed G sigma r
        = G * ((r - sigma) * (r - sigma))
          / (2 * sigma * denom sigma r)
      ∧ 0 < peakSpeed G sigma := by
  refine ⟨speed_le_peak hG hs hr,
    speed_eq_peak_iff hG hs hr, peak_gap_exact hs,
    div_pos_of_pos_of_pos hG (by grind)⟩

theorem side_monotonicity {G sigma r1 r2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (h1 : 0 < r1)
    (h2 : r1 < r2) :
    (r2 ≤ sigma
      → speed G sigma r1 < speed G sigma r2)
      ∧ (sigma ≤ r1
        → speed G sigma r2 < speed G sigma r1)
      ∧ angular G sigma r2 < angular G sigma r1 := by
  refine ⟨fun h => speed_mono_inside hG hs h1 h2 h,
    fun h => speed_mono_outside hG hs h h2,
    angular_anti_radius hG hs (by grind) h2⟩

theorem reciprocal_pair {G sigma r1 r2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (h1 : 0 < r1) (h2 : 0 < r2) :
    (speed G sigma r1 = speed G sigma r2
      ↔ r1 = r2 ∨ r1 * r2 = sigma * sigma)
      ∧ speed G sigma (partner sigma r1)
        = speed G sigma r1
      ∧ r1 * partner sigma r1 = sigma * sigma
      ∧ 0 < partner sigma r1 := by
  refine ⟨speed_eq_iff hG hs h1 h2,
    speed_partner hs (by grind),
    partner_product (by grind),
    partner_pos hs h1⟩

theorem width_identification {G sigma r : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r) :
    recoveredSq G r (angular G sigma r)
        = sigma * sigma
      ∧ recoveredWidthFromPeak G (peakSpeed G sigma)
        = sigma
      ∧ (∀ s2 : Rat, 0 < s2 → s2 * s2 = sigma * sigma
        → s2 = sigma)
      ∧ (angular G sigma r
          = angular G sigma (partner sigma r)
        → r = partner sigma r) := by
  refine ⟨recoveredSq_angular hG hs,
    recoveredWidthFromPeak_peak hG hs, ?_, ?_⟩
  · intro s2 hs2 he
    apply Classical.byContradiction
    intro hne
    by_cases hlt : s2 < sigma
    · have hsq : s2 * s2 < sigma * sigma := by
        have ha : s2 * s2 ≤ s2 * sigma :=
          Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
        have hb : s2 * sigma < sigma * sigma :=
          Rat.mul_lt_mul_of_pos_right hlt hs
        grind
      grind
    · have hlt2 : sigma < s2 := by grind
      have hsq : sigma * sigma < s2 * s2 := by
        have ha : sigma * sigma ≤ sigma * s2 :=
          Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
        have hb : sigma * s2 < s2 * s2 :=
          Rat.mul_lt_mul_of_pos_right hlt2 hs2
        grind
      grind
  · intro h
    have hiff := (angular_eq_iff hG hs hr
      (partner_pos hs hr)).mp h
    exact hiff

theorem readout_threshold {G sigma r t : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r)
    (ht : 0 < t) :
    (t ≤ angular G sigma r
      ↔ r * r ≤ G / t - sigma * sigma)
      ∧ (1 / 2 ≤ circFrac sigma r ↔ sigma ≤ r)
      ∧ (t ≤ peakSpeed G sigma
        ↔ sigma ≤ recoveredWidthFromPeak G t) := by
  refine ⟨angular_threshold hG hs ht,
    circFrac_half_iff hs hr, ?_⟩
  show t ≤ G / (2 * sigma) ↔ sigma ≤ G / (2 * t)
  rw [le_div_iff_of_pos (by grind : (0 : Rat) < 2 * sigma),
    le_div_iff_of_pos (by grind : (0 : Rat) < 2 * t)]
  have hcomm : t * (2 * sigma) = sigma * (2 * t) := by
    grind
  constructor
  · intro h
    rw [hcomm] at h
    exact h
  · intro h
    rw [hcomm]
    exact h

theorem circulation_fraction {G sigma r : Rat}
    (_hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r) :
    r * speed G sigma r = G * circFrac sigma r
      ∧ circFrac sigma r < 1
      ∧ (sigma ≤ r → 1 / 2 ≤ circFrac sigma r)
      ∧ (r < sigma → circFrac sigma r < 1 / 2)
      ∧ circFrac sigma (partner sigma r)
        = 1 - circFrac sigma r := by
  refine ⟨radius_mul_speed, circFrac_lt_one hs,
    fun h => (circFrac_half_iff hs hr).mpr h,
    fun h => by
      have hiff := circFrac_half_iff hs hr
      grind, ?_⟩
  have hd : denom sigma r ≠ 0 := denom_ne_zero hs
  have hrne : r ≠ 0 := by grind
  have hsne : sigma ≠ 0 := by grind
  have hdp : denom sigma (partner sigma r) ≠ 0 :=
    denom_ne_zero hs
  show partner sigma r * partner sigma r
        / denom sigma (partner sigma r)
      = 1 - r * r / denom sigma r
  have hd2 : r * r + sigma * sigma ≠ 0 := by
    have hpos : 0 < r * r + sigma * sigma := by
      have hss : 0 < sigma * sigma := sq_pos_of_pos hs
      have hrr : 0 ≤ r * r := sq_nonneg r
      grind
    grind
  have hss : sigma * sigma ≠ 0 := by
    have hpos : 0 < sigma * sigma := sq_pos_of_pos hs
    grind
  show (sigma * sigma / r) * (sigma * sigma / r)
        / ((sigma * sigma / r) * (sigma * sigma / r)
          + sigma * sigma)
      = 1 - r * r / (r * r + sigma * sigma)
  grind
