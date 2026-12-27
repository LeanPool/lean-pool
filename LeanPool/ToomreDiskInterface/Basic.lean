/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Toomre disk interface: unstable band

Known relation, stated plainly: for a thin
rotating disk with declared epicyclic frequency
squared `K`, declared gravity coupling `B`
absorbing the surface-density factor in
`2 * pi * G * Sigma`, declared sharp dispersion
speed `v`, and declared wavenumber magnitude
`k`, the Safronov-Toomre dispersion relation is
`omega^2 = K - B * k + v^2 * k^2`. Rotation
stabilizes long waves, dispersion stabilizes
short waves, and gravity can destabilize only a
finite intermediate band. The disk record is
cited qualitatively only; no measured value is
used anywhere, and no DOI is asserted for it in
this package. Candidate: an interface of width
`sigma` adds in quadrature to the dispersion,
so the disk reads the effective dispersion
squared `D = v^2 + sigma^2`. Width then moves
the fastest-growing wavenumber, shrinks the
unstable band, and past an exact Pythagorean
threshold removes the instability entirely,
with marginal stability attained at finite
width. The finite band, the quadrature
threshold, and the cross-readout agreement
between peak wavenumber, minimum frequency
squared, and squared Toomre parameter are the
discriminator. Distinct from JeansCollapse
(no rotation, no long-wave stabilization, no
finite band), GalaxyRotationMirage (rotation
curve readout), and PreparedStability (sector
energy convexity): here width is read from
where the dispersion minimum sits and how far
below zero it falls. Interval feasibility is
built in from the start.

Candidate model only. Claims only what Lean
proves. No added numbers: every quantity is a
declared input variable or falls out of the
known dispersion relation and the specified
dynamics. No values are assigned and no data is
invented. Greg D. Partin's C19 foundation is
credited distinctly in the card and
formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact
`Rat` throughout; squared frequencies and
squared speeds are carried directly, no root
and no floating point.
-/

namespace LeanPool.ToomreDiskInterface

public section

/-! ## Rational helpers -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {a : Rat} (ha : a ≠ 0) :
    0 < a * a := by
  by_cases h : 0 < a
  · exact Rat.mul_pos h h
  · have h2 : 0 < -a := by grind
    have h3 := Rat.mul_pos h2 h2
    grind

theorem mul_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b :=
  Rat.mul_pos ha hb

theorem mul_nonneg_of_nonneg_of_nonneg
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b :=
  Rat.mul_nonneg ha hb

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

theorem div_lt_iff_of_pos {a b c : Rat}
    (hc : 0 < c) : a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]

theorem lt_div_iff_of_pos {a b c : Rat}
    (hc : 0 < c) : a < b / c ↔ a * c < b := by
  rw [Rat.lt_div_iff hc]

theorem div_le_iff_of_pos {a b c : Rat}
    (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    by_cases he : a / c = b
    · have h2 : a = b * c := by
        have h3 := congrArg (fun x => x * c) he
        rw [Rat.div_mul_cancel
          (by grind : c ≠ 0)] at h3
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

theorem le_div_iff_of_pos {a b c : Rat}
    (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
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

theorem div_lt_div_of_pos {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_of_pos hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, le_div_iff_of_pos hd]

theorem sq_mono_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h2 := Rat.mul_le_mul_of_nonneg_left h
    (show (0 : Rat) ≤ b by grind)
  grind

theorem sq_lt_sq_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  by_cases ha0 : a = 0
  · rw [ha0]
    have hb : b ≠ 0 := by grind
    have hpos := sq_pos_of_ne hb
    grind
  · have hapos : 0 < a := by grind
    have h1 : a * a < b * a := by
      have := Rat.mul_lt_mul_of_pos_right h hapos
      grind
    have h2 : b * a ≤ b * b :=
      Rat.mul_le_mul_of_nonneg_left
        (show a ≤ b by grind)
        (show (0 : Rat) ≤ b by grind)
    grind

theorem nat_cast_nonneg (n : Nat) :
    (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [h]; grind

theorem nat_cast_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n := by
  induction n with
  | zero => omega
  | succ k _ =>
    have h : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [h]
    have hnn := nat_cast_nonneg k
    grind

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
          = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

theorem pow_nonneg_of_nonneg {r : Rat}
    (hr : 0 ≤ r) (n : Nat) : 0 ≤ r ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : r ^ (k + 1) = r ^ k * r := by grind
    rw [e]
    exact Rat.mul_nonneg ih hr

theorem pow_pos_of_pos {r : Rat}
    (hr : 0 < r) (n : Nat) : 0 < r ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : r ^ (k + 1) = r ^ k * r := by grind
    rw [e]
    exact Rat.mul_pos ih hr

theorem pow_mul_base (a b : Rat) (n : Nat) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => grind
  | succ k ih => grind

theorem pow_one_base (n : Nat) :
    (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => grind
  | succ k ih => grind

theorem bernoulli {x : Rat} (hx : 0 ≤ x)
    (n : Nat) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : (1 + x) ^ (k + 1)
        = (1 + x) ^ k * (1 + x) := by grind
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    have hnn := nat_cast_nonneg k
    have hprod : 0 ≤ (k : Rat) * x * x := by
      have h1 := Rat.mul_nonneg hnn hx
      exact Rat.mul_nonneg h1 hx
    have hstep : (1 + (k : Rat) * x) * (1 + x)
        ≤ (1 + x) ^ k * (1 + x) := by
      have hfac : (0 : Rat) ≤ 1 + x := by grind
      have h := Rat.mul_le_mul_of_nonneg_right ih hfac
      grind
    rw [e, hcast]
    grind

theorem exists_pow_mul_gt {r E0 T : Rat}
    (hr : 1 < r) (hE : 0 < E0) :
    ∃ n : Nat, T < r ^ n * E0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((T / E0) / (r - 1))
  refine ⟨n, ?_⟩
  have hx : (0 : Rat) ≤ r - 1 := by grind
  have hb := bernoulli hx n
  have e : (1 + (r - 1)) ^ n = r ^ n := by grind
  rw [e] at hb
  have hnpos : (0 : Rat) ≤ n := nat_cast_nonneg n
  have hgt : T / E0 < (n : Rat) * (r - 1) := by
    have h := (div_lt_iff_of_pos
      (show (0 : Rat) < r - 1 by grind)).mp hn
    grind
  have h1 : T / E0 < r ^ n := by grind
  have h2 := Rat.mul_lt_mul_of_pos_right h1 hE
  have e2 : T / E0 * E0 = T := by grind
  rw [e2] at h2
  grind

theorem exists_pow_mul_lt {r E0 eps : Rat}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hE : 0 ≤ E0) (heps : 0 < eps) :
    ∃ n : Nat, r ^ n * E0 < eps := by
  by_cases hE0 : E0 = 0
  · exact ⟨0, by rw [hE0]; grind⟩
  · have hEpos : 0 < E0 := by grind
    by_cases hr0' : r = 0
    · exact ⟨1, by rw [hr0']; grind⟩
    · have hrpos : 0 < r := by grind
      have hinv : 1 < 1 / r := by
        rw [lt_div_iff_of_pos hrpos]
        grind
      obtain ⟨n, hn⟩ := exists_pow_mul_gt hinv heps
      refine ⟨n, ?_⟩
      have hpowpos := pow_pos_of_pos hrpos n
      have hprod : r ^ n * (1 / r) ^ n = 1 := by
        have e1 : r ^ n * (1 / r) ^ n
            = (r * (1 / r)) ^ n := by
          rw [pow_mul_base]
        have e2 : r * (1 / r) = 1 := by grind
        rw [e1, e2, pow_one_base]
      have hmul := Rat.mul_lt_mul_of_pos_left hn
        hpowpos
      have e3 : r ^ n * ((1 / r) ^ n * eps)
          = eps := by
        have hassoc : r ^ n * ((1 / r) ^ n * eps)
            = (r ^ n * (1 / r) ^ n) * eps := by grind
        rw [hassoc, hprod]
        grind
      rw [e3] at hmul
      exact hmul

/-! ## Candidate definitions -/

/-- Effective dispersion squared: sharp dispersion
squared plus interface width squared. -/
@[expose] def dispSq (v sigma : Rat) : Rat :=
  v * v + sigma * sigma

/-- Squared frequency at epicyclic term `K`,
gravity coupling `B`, dispersion squared `D`,
and wavenumber magnitude `k`. -/
@[expose] def omegaSq (K B D k : Rat) : Rat :=
  K - B * k + D * k * k

/-- Wavenumber of the dispersion minimum. -/
@[expose] def peakK (B D : Rat) : Rat :=
  B / (2 * D)

/-- Minimum squared frequency over wavenumber. -/
@[expose] def minOmegaSq (K B D : Rat) : Rat :=
  K - B * B / (4 * D)

/-- Squared Toomre parameter. -/
@[expose] def qSq (K B D : Rat) : Rat :=
  4 * K * D / (B * B)

/-- Peak growth squared: negative minimum. -/
@[expose] def growthSq (K B D : Rat) : Rat :=
  B * B / (4 * D) - K

/-- Signed modal drive: negative squared
frequency. Positive drive is unstable. -/
@[expose] def drive (K B D k : Rat) : Rat :=
  B * k - K - D * k * k

/-- Dispersion discriminant. -/
@[expose] def disc (K B D : Rat) : Rat :=
  B * B - 4 * K * D

/-- Squared half-width of the unstable band in
wavenumber. -/
@[expose] def bandHalfSq (K B D : Rat) : Rat :=
  disc K B D / (4 * D * D)

/-- Critical dispersion squared for marginal
stability. -/
@[expose] def critDispSq (K B : Rat) : Rat :=
  B * B / (4 * K)

/-- Critical width squared: width squared needed
to reach marginal stability. -/
@[expose] def critWidthSq (K B v : Rat) : Rat :=
  critDispSq K B - v * v

/-- Dispersion squared recovered from a peak
wavenumber readout. -/
@[expose] def recoveredDispSqPeak
    (B p : Rat) : Rat :=
  B / (2 * p)

/-- Dispersion squared recovered from a minimum
readout. -/
@[expose] def recoveredDispSqMin
    (K B m : Rat) : Rat :=
  B * B / (4 * (K - m))

/-- Width squared recovered from dispersion
squared and sharp dispersion. -/
@[expose] def recoveredWidthSq
    (D v : Rat) : Rat :=
  D - v * v

/-! ## Profile and minimum -/

theorem dispSq_nonneg (v sigma : Rat) :
    0 ≤ dispSq v sigma := by
  unfold dispSq
  have h1 := sq_nonneg v
  have h2 := sq_nonneg sigma
  grind

theorem dispSq_pos_of_sigma_ne {v sigma : Rat}
    (hs : sigma ≠ 0) : 0 < dispSq v sigma := by
  unfold dispSq
  have h1 := sq_nonneg v
  have h2 := sq_pos_of_ne hs
  grind

theorem dispSq_pos_of_v_ne {v sigma : Rat}
    (hv : v ≠ 0) : 0 < dispSq v sigma := by
  unfold dispSq
  have h1 := sq_pos_of_ne hv
  have h2 := sq_nonneg sigma
  grind

theorem dispSq_eq_sharp_add (v sigma : Rat) :
    dispSq v sigma = v * v + sigma * sigma := rfl

theorem dispSq_ge_sharp (v sigma : Rat) :
    v * v ≤ dispSq v sigma := by
  unfold dispSq
  have h := sq_nonneg sigma
  grind

theorem dispSq_mono_sigma {v s1 s2 : Rat}
    (hs1 : 0 ≤ s1) (hs : s1 ≤ s2) :
    dispSq v s1 ≤ dispSq v s2 := by
  unfold dispSq
  have h := sq_mono_of_nonneg hs1 hs
  grind

theorem dispSq_lt_sigma {v s1 s2 : Rat}
    (hs1 : 0 ≤ s1) (hs : s1 < s2) :
    dispSq v s1 < dispSq v s2 := by
  unfold dispSq
  have h := sq_lt_sq_of_nonneg hs1 hs
  grind

theorem omegaSq_zero (K B D : Rat) :
    omegaSq K B D 0 = K := by
  unfold omegaSq; grind

theorem drive_eq_neg_omegaSq (K B D k : Rat) :
    drive K B D k = -omegaSq K B D k := by
  unfold drive omegaSq; grind

theorem omegaSq_complete_square
    {K B D k : Rat} (hD : D ≠ 0) :
    omegaSq K B D k
      = minOmegaSq K B D
        + D * (k - peakK B D) * (k - peakK B D) := by
  unfold omegaSq minOmegaSq peakK
  grind

theorem minOmegaSq_le_omegaSq
    {K B D k : Rat} (hD : 0 < D) :
    minOmegaSq K B D ≤ omegaSq K B D k := by
  rw [omegaSq_complete_square (by grind : D ≠ 0)]
  have h := sq_nonneg (k - peakK B D)
  have h2 := Rat.mul_nonneg
    (show (0 : Rat) ≤ D by grind) h
  grind

theorem omegaSq_eq_min_iff
    {K B D k : Rat} (hD : 0 < D) :
    omegaSq K B D k = minOmegaSq K B D
      ↔ k = peakK B D := by
  rw [omegaSq_complete_square (by grind : D ≠ 0)]
  constructor
  · intro h
    by_cases hk : k = peakK B D
    · exact hk
    · have hne : k - peakK B D ≠ 0 := by grind
      have hpos := sq_pos_of_ne hne
      have h2 := Rat.mul_pos hD hpos
      grind
  · intro h
    rw [h]; grind

theorem omegaSq_peak {K B D : Rat} (hD : D ≠ 0) :
    omegaSq K B D (peakK B D)
      = minOmegaSq K B D := by
  rw [omegaSq_complete_square hD]
  grind

theorem peakK_pos {B D : Rat}
    (hB : 0 < B) (hD : 0 < D) :
    0 < peakK B D := by
  unfold peakK
  exact div_pos_of_pos_of_pos hB (by grind)

theorem peakK_mul_dispSq {B D : Rat}
    (hD : D ≠ 0) : peakK B D * D = B / 2 := by
  unfold peakK; grind

theorem minOmegaSq_eq (K B D : Rat) :
    minOmegaSq K B D = K - B * B / (4 * D) := rfl

theorem growthSq_eq_neg_min (K B D : Rat) :
    growthSq K B D = -minOmegaSq K B D := by
  unfold growthSq minOmegaSq; grind

theorem drive_peak {K B D : Rat} (hD : D ≠ 0) :
    drive K B D (peakK B D) = growthSq K B D := by
  rw [drive_eq_neg_omegaSq, omegaSq_peak hD,
    growthSq_eq_neg_min]

theorem omegaSq_long_wave {K B D k : Rat}
    (_hK : 0 < K) (hB : 0 < B) (hD : 0 ≤ D)
    (_hk0 : 0 ≤ k) (hk : k < K / B) :
    0 < omegaSq K B D k := by
  unfold omegaSq
  have h1 : B * k < K := by
    have h := (lt_div_iff_of_pos hB).mp hk
    grind
  have h2 : 0 ≤ D * k * k := by
    have hs := sq_nonneg k
    have := Rat.mul_nonneg hD hs
    grind
  grind

theorem omegaSq_short_wave {K B D k : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D)
    (hk : B / D ≤ k) :
    0 < omegaSq K B D k := by
  unfold omegaSq
  have hk0 : 0 ≤ k := by
    have hp := div_pos_of_pos_of_pos hB hD
    grind
  have h1 : B ≤ D * k := by
    have h := (div_le_iff_of_pos hD).mp hk
    grind
  have h2 : B * k ≤ D * k * k := by
    have h := Rat.mul_le_mul_of_nonneg_right h1 hk0
    grind
  grind

/-! ## Threshold, band, and monotonicity -/

theorem qSq_pos {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    0 < qSq K B D := by
  unfold qSq
  exact div_pos_of_pos_of_pos (by
    have h1 := Rat.mul_pos hK hD
    grind) (sq_pos_of_ne (by grind : B ≠ 0))

theorem minOmegaSq_eq_qSq {K B D : Rat}
    (hK : K ≠ 0) (hB : B ≠ 0) (_hD : D ≠ 0) :
    minOmegaSq K B D = K - K / qSq K B D := by
  unfold minOmegaSq qSq
  grind

theorem growthSq_eq_qSq {K B D : Rat}
    (hK : K ≠ 0) (hB : B ≠ 0) (_hD : D ≠ 0) :
    growthSq K B D = K / qSq K B D - K := by
  unfold growthSq qSq
  grind

theorem disc_eq_qSq {K B D : Rat} (_hB : B ≠ 0) :
    disc K B D = B * B * (1 - qSq K B D) := by
  unfold disc qSq
  grind

theorem critDispSq_pos {K B : Rat}
    (hK : 0 < K) (hB : 0 < B) :
    0 < critDispSq K B := by
  unfold critDispSq
  exact div_pos_of_pos_of_pos
    (sq_pos_of_ne (by grind : B ≠ 0)) (by grind)

theorem qSq_ge_one_iff {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (_hD : 0 < D) :
    1 ≤ qSq K B D ↔ critDispSq K B ≤ D := by
  unfold qSq critDispSq
  constructor
  · intro h
    rw [le_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))] at h
    rw [div_le_iff_of_pos (by grind : (0:Rat) < 4 * K)]
    grind
  · intro h
    rw [div_le_iff_of_pos
      (by grind : (0:Rat) < 4 * K)] at h
    rw [le_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))]
    grind

theorem qSq_gt_one_iff {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (_hD : 0 < D) :
    1 < qSq K B D ↔ critDispSq K B < D := by
  unfold qSq critDispSq
  constructor
  · intro h
    rw [lt_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))] at h
    rw [div_lt_iff_of_pos (by grind : (0:Rat) < 4 * K)]
    grind
  · intro h
    rw [div_lt_iff_of_pos
      (by grind : (0:Rat) < 4 * K)] at h
    rw [lt_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))]
    grind

theorem qSq_lt_one_iff {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    qSq K B D < 1 ↔ D < critDispSq K B := by
  constructor
  · intro h
    by_cases hc : D < critDispSq K B
    · exact hc
    · have hge := (qSq_ge_one_iff hK hB hD).mpr
        (by grind)
      grind
  · intro h
    by_cases hq : qSq K B D < 1
    · exact hq
    · have hge := (qSq_ge_one_iff hK hB hD).mp
        (by grind)
      grind

theorem minOmegaSq_nonneg_iff {K B D : Rat}
    (_hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    0 ≤ minOmegaSq K B D ↔ 1 ≤ qSq K B D := by
  unfold minOmegaSq qSq
  constructor
  · intro h
    rw [le_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))]
    have h2 : B * B / (4 * D) ≤ K := by grind
    rw [div_le_iff_of_pos (by grind : (0:Rat) < 4 * D)]
      at h2
    grind
  · intro h
    rw [le_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))] at h
    have h2 : B * B ≤ K * (4 * D) := by grind
    have h3 : B * B / (4 * D) ≤ K :=
      (div_le_iff_of_pos
        (by grind : (0:Rat) < 4 * D)).mpr h2
    grind

theorem minOmegaSq_pos_iff {K B D : Rat}
    (_hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    0 < minOmegaSq K B D ↔ 1 < qSq K B D := by
  unfold minOmegaSq qSq
  constructor
  · intro h
    rw [lt_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))]
    have h2 : B * B / (4 * D) < K := by grind
    rw [div_lt_iff_of_pos (by grind : (0:Rat) < 4 * D)]
      at h2
    grind
  · intro h
    rw [lt_div_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))] at h
    have h2 : B * B < K * (4 * D) := by grind
    have h3 : B * B / (4 * D) < K :=
      (div_lt_iff_of_pos
        (by grind : (0:Rat) < 4 * D)).mpr h2
    grind

theorem minOmegaSq_neg_iff {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    minOmegaSq K B D < 0 ↔ qSq K B D < 1 := by
  constructor
  · intro h
    by_cases hq : qSq K B D < 1
    · exact hq
    · have hge := (minOmegaSq_nonneg_iff hK hB hD).mpr
        (by grind)
      grind
  · intro h
    by_cases hm : minOmegaSq K B D < 0
    · exact hm
    · have hge := (minOmegaSq_nonneg_iff hK hB hD).mp
        (by grind)
      grind

theorem stable_all_iff {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    (∀ k : Rat, 0 ≤ k → 0 ≤ omegaSq K B D k)
      ↔ 1 ≤ qSq K B D := by
  constructor
  · intro h
    have hp := peakK_pos hB hD
    have hmin := h (peakK B D) (by grind)
    rw [omegaSq_peak (by grind : D ≠ 0)] at hmin
    exact (minOmegaSq_nonneg_iff hK hB hD).mp hmin
  · intro h k _
    have hmin := (minOmegaSq_nonneg_iff hK hB hD).mpr h
    have hle : minOmegaSq K B D ≤ omegaSq K B D k :=
      minOmegaSq_le_omegaSq hD
    grind

theorem strict_stable_all_iff {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    (∀ k : Rat, 0 ≤ k → 0 < omegaSq K B D k)
      ↔ 1 < qSq K B D := by
  constructor
  · intro h
    have hp := peakK_pos hB hD
    have hmin := h (peakK B D) (by grind)
    rw [omegaSq_peak (by grind : D ≠ 0)] at hmin
    exact (minOmegaSq_pos_iff hK hB hD).mp hmin
  · intro h k _
    have hmin := (minOmegaSq_pos_iff hK hB hD).mpr h
    have hle : minOmegaSq K B D ≤ omegaSq K B D k :=
      minOmegaSq_le_omegaSq hD
    grind

theorem unstable_exists_iff {K B D : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    (∃ k : Rat, 0 ≤ k ∧ omegaSq K B D k < 0)
      ↔ qSq K B D < 1 := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := h
    have hmin : minOmegaSq K B D ≤ omegaSq K B D k :=
      minOmegaSq_le_omegaSq hD
    have : minOmegaSq K B D < 0 := by grind
    exact (minOmegaSq_neg_iff hK hB hD).mp this
  · intro h
    refine ⟨peakK B D, by
      have hp := peakK_pos hB hD; grind, ?_⟩
    rw [omegaSq_peak (by grind : D ≠ 0)]
    exact (minOmegaSq_neg_iff hK hB hD).mpr h

theorem omegaSq_band_form {K B D k : Rat}
    (hD : D ≠ 0) :
    omegaSq K B D k
      = D * ((k - peakK B D) * (k - peakK B D)
        - bandHalfSq K B D) := by
  unfold omegaSq peakK bandHalfSq disc
  grind

theorem omegaSq_neg_iff_band {K B D k : Rat}
    (hD : 0 < D) :
    omegaSq K B D k < 0
      ↔ (k - peakK B D) * (k - peakK B D)
        < bandHalfSq K B D := by
  rw [omegaSq_band_form (by grind : D ≠ 0)]
  constructor
  · intro h
    by_cases hc : (k - peakK B D)
        * (k - peakK B D) < bandHalfSq K B D
    · exact hc
    · have hge : 0 ≤ (k - peakK B D)
          * (k - peakK B D) - bandHalfSq K B D := by
        grind
      have := Rat.mul_nonneg
        (show (0:Rat) ≤ D by grind) hge
      grind
  · intro h
    have hneg : (k - peakK B D)
        * (k - peakK B D) - bandHalfSq K B D < 0 := by
      grind
    have := Rat.mul_pos hD
      (show (0:Rat) < -((
        (k - peakK B D) * (k - peakK B D)
        - bandHalfSq K B D)) by grind)
    grind

theorem omegaSq_zero_iff_band {K B D k : Rat}
    (hD : 0 < D) :
    omegaSq K B D k = 0
      ↔ (k - peakK B D) * (k - peakK B D)
        = bandHalfSq K B D := by
  rw [omegaSq_band_form (by grind : D ≠ 0)]
  constructor
  · intro h
    by_cases hc : (k - peakK B D)
        * (k - peakK B D) = bandHalfSq K B D
    · exact hc
    · have hne : (k - peakK B D)
          * (k - peakK B D) - bandHalfSq K B D ≠ 0 := by
        grind
      have hprod : D * ((k - peakK B D)
          * (k - peakK B D)
          - bandHalfSq K B D) ≠ 0 := by
        intro hz
        by_cases hD0 : D = 0
        · grind
        · have : (k - peakK B D)
              * (k - peakK B D)
              - bandHalfSq K B D = 0 := by
            have h2 := congrArg (fun x => x / D) hz
            grind
          grind
      grind
  · intro h
    grind

theorem omegaSq_pos_iff_band {K B D k : Rat}
    (hD : 0 < D) :
    0 < omegaSq K B D k
      ↔ bandHalfSq K B D
        < (k - peakK B D) * (k - peakK B D) := by
  constructor
  · intro h
    by_cases hc : bandHalfSq K B D
        < (k - peakK B D) * (k - peakK B D)
    · exact hc
    · by_cases he : (k - peakK B D)
          * (k - peakK B D) = bandHalfSq K B D
      · have hz := (omegaSq_zero_iff_band hD).mpr he
        grind
      · have hneg := (omegaSq_neg_iff_band hD).mpr
          (show (k - peakK B D) * (k - peakK B D)
            < bandHalfSq K B D by grind)
        grind
  · intro h
    by_cases hc : 0 < omegaSq K B D k
    · exact hc
    · by_cases hz : omegaSq K B D k = 0
      · have he := (omegaSq_zero_iff_band hD).mp hz
        grind
      · have hneg : omegaSq K B D k < 0 := by grind
        have hb := (omegaSq_neg_iff_band hD).mp hneg
        grind

theorem bandHalfSq_pos_iff {K B D : Rat}
    (_hK : 0 < K) (hB : 0 < B) (hD : 0 < D) :
    0 < bandHalfSq K B D ↔ qSq K B D < 1 := by
  unfold bandHalfSq disc qSq
  constructor
  · intro h
    rw [lt_div_iff_of_pos (by
      have hs := sq_pos_of_ne (by grind : D ≠ 0)
      grind)] at h
    rw [div_lt_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))]
    grind
  · intro h
    rw [div_lt_iff_of_pos
      (sq_pos_of_ne (by grind : B ≠ 0))] at h
    rw [lt_div_iff_of_pos (by
      have hs := sq_pos_of_ne (by grind : D ≠ 0)
      grind)]
    grind

theorem unstable_k_bounds {K B D k : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D)
    (hk : omegaSq K B D k < 0) :
    K / B < k ∧ k < B / D := by
  unfold omegaSq at hk
  constructor
  · rw [div_lt_iff_of_pos hB]
    have h2 : 0 ≤ D * k * k := by
      have hs := sq_nonneg k
      have := Rat.mul_nonneg
        (show (0:Rat) ≤ D by grind) hs
      grind
    grind
  · rw [lt_div_iff_of_pos hD]
    by_cases hk0 : 0 < k
    · have h1 : D * k * k < B * k := by grind
      by_cases hc : k * D < B
      · grind
      · have hge : B ≤ k * D := by grind
        have h2 := Rat.mul_le_mul_of_nonneg_right hge
          (show (0:Rat) ≤ k by grind)
        grind
    · have h2 : 0 ≤ D * k * k := by
        have hs := sq_nonneg k
        have := Rat.mul_nonneg
          (show (0:Rat) ≤ D by grind) hs
        grind
      have hBk : B * k ≤ 0 := by
        have hneg : 0 ≤ B * (-k) :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
      grind

theorem omegaSq_mono_dispSq {K B D1 D2 k : Rat}
    (hD : D1 ≤ D2) :
    omegaSq K B D1 k ≤ omegaSq K B D2 k := by
  unfold omegaSq
  have hs := sq_nonneg k
  have h := Rat.mul_le_mul_of_nonneg_right hD hs
  grind

theorem omegaSq_lt_dispSq {K B D1 D2 k : Rat}
    (hD : D1 < D2) (hk : k ≠ 0) :
    omegaSq K B D1 k < omegaSq K B D2 k := by
  unfold omegaSq
  have hs := sq_pos_of_ne hk
  have h := Rat.mul_lt_mul_of_pos_right hD hs
  grind

theorem omegaSq_dispSq_gap (K B D1 D2 k : Rat) :
    omegaSq K B D2 k - omegaSq K B D1 k
      = (D2 - D1) * k * k := by
  unfold omegaSq; grind

theorem minOmegaSq_mono_dispSq {K B D1 D2 : Rat}
    (hB : 0 < B) (hD1 : 0 < D1) (hD : D1 ≤ D2) :
    minOmegaSq K B D1 ≤ minOmegaSq K B D2 := by
  unfold minOmegaSq
  have hD2 : 0 < D2 := by grind
  have hfrac : B * B / (4 * D2)
      ≤ B * B / (4 * D1) := by
    rw [div_le_div_of_pos (by grind) (by grind)]
    have hs := sq_pos_of_ne (by grind : B ≠ 0)
    have h := Rat.mul_le_mul_of_nonneg_left hD
      (show (0:Rat) ≤ B * B by grind)
    grind
  grind

theorem minOmegaSq_lt_dispSq {K B D1 D2 : Rat}
    (hB : 0 < B) (hD1 : 0 < D1) (hD : D1 < D2) :
    minOmegaSq K B D1 < minOmegaSq K B D2 := by
  unfold minOmegaSq
  have hD2 : 0 < D2 := by grind
  have hfrac : B * B / (4 * D2)
      < B * B / (4 * D1) := by
    rw [div_lt_div_of_pos (by grind) (by grind)]
    have hs := sq_pos_of_ne (by grind : B ≠ 0)
    have h := Rat.mul_lt_mul_of_pos_left hD hs
    grind
  grind

theorem minOmegaSq_dispSq_gap {K B D1 D2 : Rat}
    (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0) :
    minOmegaSq K B D2 - minOmegaSq K B D1
      = B * B * (D2 - D1) / (4 * D1 * D2) := by
  unfold minOmegaSq; grind

theorem peakK_anti_dispSq {B D1 D2 : Rat}
    (hB : 0 < B) (hD1 : 0 < D1) (hD : D1 < D2) :
    peakK B D2 < peakK B D1 := by
  unfold peakK
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have h := Rat.mul_lt_mul_of_pos_left hD hB
  grind

theorem qSq_mono_dispSq {K B D1 D2 : Rat}
    (hK : 0 < K) (hB : 0 < B) (hD : D1 < D2) :
    qSq K B D1 < qSq K B D2 := by
  unfold qSq
  rw [div_lt_div_of_pos
    (sq_pos_of_ne (by grind : B ≠ 0))
    (sq_pos_of_ne (by grind : B ≠ 0))]
  have hs := sq_pos_of_ne (by grind : B ≠ 0)
  have h1 : 4 * K * D1 < 4 * K * D2 := by
    have h := Rat.mul_lt_mul_of_pos_left hD
      (show (0:Rat) < 4 * K by grind)
    grind
  have h2 := Rat.mul_lt_mul_of_pos_right h1 hs
  grind

theorem growthSq_anti_dispSq {K B D1 D2 : Rat}
    (hB : 0 < B) (hD1 : 0 < D1) (hD : D1 < D2) :
    growthSq K B D2 < growthSq K B D1 := by
  have h : minOmegaSq K B D1 < minOmegaSq K B D2 :=
    minOmegaSq_lt_dispSq hB hD1 hD
  rw [growthSq_eq_neg_min, growthSq_eq_neg_min]
  grind

theorem minOmegaSq_anti_gravity {K B1 B2 D : Rat}
    (hB1 : 0 < B1) (hB : B1 < B2) (hD : 0 < D) :
    minOmegaSq K B2 D < minOmegaSq K B1 D := by
  unfold minOmegaSq
  have hs := sq_lt_sq_of_nonneg
    (show (0:Rat) ≤ B1 by grind) hB
  have hfrac : B1 * B1 / (4 * D)
      < B2 * B2 / (4 * D) := by
    rw [div_lt_div_of_pos (by grind) (by grind)]
    have h := Rat.mul_lt_mul_of_pos_right hs
      (show (0:Rat) < 4 * D by grind)
    grind
  grind

theorem peakK_mono_gravity {B1 B2 D : Rat}
    (hB : B1 < B2) (hD : 0 < D) :
    peakK B1 D < peakK B2 D := by
  unfold peakK
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have h := Rat.mul_lt_mul_of_pos_right hB
    (show (0:Rat) < 2 * D by grind)
  grind

theorem qSq_anti_gravity {K B1 B2 D : Rat}
    (hK : 0 < K) (hB1 : 0 < B1) (hB : B1 < B2)
    (hD : 0 < D) :
    qSq K B2 D < qSq K B1 D := by
  unfold qSq
  rw [div_lt_div_of_pos
    (sq_pos_of_ne (by grind : B2 ≠ 0))
    (sq_pos_of_ne (by grind : B1 ≠ 0))]
  have hs := sq_lt_sq_of_nonneg
    (show (0:Rat) ≤ B1 by grind) hB
  have hnum : 0 < 4 * K * D := by
    have h1 := Rat.mul_pos hK hD
    grind
  have h := Rat.mul_lt_mul_of_pos_left hs hnum
  grind

theorem omegaSq_mono_epicyclic {K1 K2 B D k : Rat}
    (hK : K1 ≤ K2) :
    omegaSq K1 B D k ≤ omegaSq K2 B D k := by
  unfold omegaSq; grind

theorem minOmegaSq_mono_epicyclic {K1 K2 B D : Rat}
    (hK : K1 < K2) :
    minOmegaSq K1 B D < minOmegaSq K2 B D := by
  unfold minOmegaSq; grind

theorem qSq_mono_epicyclic {K1 K2 B D : Rat}
    (hK : K1 < K2) (hB : 0 < B) (hD : 0 < D) :
    qSq K1 B D < qSq K2 B D := by
  unfold qSq
  rw [div_lt_div_of_pos
    (sq_pos_of_ne (by grind : B ≠ 0))
    (sq_pos_of_ne (by grind : B ≠ 0))]
  have hs := sq_pos_of_ne (by grind : B ≠ 0)
  have h1 : 4 * K1 * D < 4 * K2 * D := by
    have h := Rat.mul_lt_mul_of_pos_right hK hD
    grind
  have h2 := Rat.mul_lt_mul_of_pos_right h1 hs
  grind

/-! ## Cross-readout and width elimination -/

theorem recoveredDispSqPeak_peak {B D : Rat}
    (hB : B ≠ 0) (hD : D ≠ 0) :
    recoveredDispSqPeak B (peakK B D) = D := by
  unfold recoveredDispSqPeak peakK
  grind

theorem recoveredDispSqMin_min {K B D : Rat}
    (hB : B ≠ 0) (hD : D ≠ 0) :
    recoveredDispSqMin K B (minOmegaSq K B D)
      = D := by
  unfold recoveredDispSqMin minOmegaSq
  grind

theorem recoveredWidthSq_dispSq (v sigma : Rat) :
    recoveredWidthSq (dispSq v sigma) v
      = sigma * sigma := by
  unfold recoveredWidthSq dispSq
  grind

theorem peak_min_relation {K B D : Rat}
    (hD : D ≠ 0) :
    minOmegaSq K B D + B * peakK B D / 2 = K := by
  unfold minOmegaSq peakK
  grind

theorem qSq_peak_relation {K B D : Rat}
    (hB : B ≠ 0) (hD : D ≠ 0) :
    qSq K B D * B * peakK B D = 2 * K := by
  unfold qSq peakK
  grind

theorem band_roots_sum_product {K B D r1 r2 : Rat}
    (hD : D ≠ 0) (h1 : omegaSq K B D r1 = 0)
    (h2 : omegaSq K B D r2 = 0) (hne : r1 ≠ r2) :
    r1 + r2 = B / D ∧ r1 * r2 = K / D := by
  unfold omegaSq at h1 h2
  constructor
  · by_cases hc : r1 + r2 = B / D
    · exact hc
    · have hfactor : (r1 - r2)
          * (D * (r1 + r2) - B) = 0 := by grind
      have hdiff : r1 - r2 ≠ 0 := by grind
      have hsecond : D * (r1 + r2) - B = 0 := by
        by_cases hz : D * (r1 + r2) - B = 0
        · exact hz
        · have hprod : (r1 - r2)
              * (D * (r1 + r2) - B) ≠ 0 := by
            intro hzz
            have h3 := congrArg
              (fun x => x / (r1 - r2)) hzz
            grind
          grind
      have : r1 + r2 = B / D := by grind
      grind
  · have hsum : r1 + r2 = B / D := by
      by_cases hc : r1 + r2 = B / D
      · exact hc
      · have hfactor : (r1 - r2)
            * (D * (r1 + r2) - B) = 0 := by grind
        have hdiff : r1 - r2 ≠ 0 := by grind
        have hsecond : D * (r1 + r2) - B = 0 := by
          by_cases hz : D * (r1 + r2) - B = 0
          · exact hz
          · have hprod : (r1 - r2)
                * (D * (r1 + r2) - B) ≠ 0 := by
              intro hzz
              have h3 := congrArg
                (fun x => x / (r1 - r2)) hzz
              grind
            grind
        have : r1 + r2 = B / D := by grind
        grind
    have hB : B = D * (r1 + r2) := by grind
    rw [hB] at h1
    have : D * (r1 * r2) = K := by grind
    grind

theorem width_elimination_iff {K B v sigma : Rat}
    (hK : 0 < K) (hB : 0 < B)
    (hD : 0 < dispSq v sigma) :
    1 ≤ qSq K B (dispSq v sigma)
      ↔ critWidthSq K B v ≤ sigma * sigma := by
  rw [qSq_ge_one_iff hK hB hD]
  unfold critWidthSq dispSq
  constructor <;> intro h <;> grind

theorem width_strict_stability_iff
    {K B v sigma : Rat}
    (hK : 0 < K) (hB : 0 < B)
    (hD : 0 < dispSq v sigma) :
    1 < qSq K B (dispSq v sigma)
      ↔ critWidthSq K B v < sigma * sigma := by
  rw [qSq_gt_one_iff hK hB hD]
  unfold critWidthSq dispSq
  constructor <;> intro h <;> grind

theorem width_unstable_iff {K B v sigma : Rat}
    (hK : 0 < K) (hB : 0 < B)
    (hD : 0 < dispSq v sigma) :
    qSq K B (dispSq v sigma) < 1
      ↔ sigma * sigma < critWidthSq K B v := by
  rw [qSq_lt_one_iff hK hB hD]
  unfold critWidthSq dispSq
  constructor <;> intro h <;> grind

theorem marginal_at_critical_width
    {K B v sigma : Rat}
    (hK : 0 < K) (hB : 0 < B)
    (hD : 0 < dispSq v sigma)
    (hcrit : sigma * sigma = critWidthSq K B v) :
    qSq K B (dispSq v sigma) = 1
      ∧ minOmegaSq K B (dispSq v sigma) = 0
      ∧ omegaSq K B (dispSq v sigma)
          (peakK B (dispSq v sigma)) = 0
      ∧ ∀ k : Rat, 0 ≤ k →
          0 ≤ omegaSq K B (dispSq v sigma) k := by
  have hge : critWidthSq K B v ≤ sigma * sigma := by
    grind
  have hqge := (width_elimination_iff hK hB hD).mpr hge
  have hnotlt : ¬ 1 < qSq K B (dispSq v sigma) := by
    intro hlt
    have := (width_strict_stability_iff hK hB hD).mp hlt
    grind
  have hq : qSq K B (dispSq v sigma) = 1 := by grind
  have hmin : minOmegaSq K B (dispSq v sigma) = 0 := by
    have hge2 := (minOmegaSq_nonneg_iff hK hB hD).mpr
      (by grind)
    have hnotpos :
        ¬ 0 < minOmegaSq K B (dispSq v sigma) := by
      intro hp
      have := (minOmegaSq_pos_iff hK hB hD).mp hp
      grind
    grind
  refine ⟨hq, hmin, ?_, ?_⟩
  · rw [omegaSq_peak (by grind : dispSq v sigma ≠ 0)]
    exact hmin
  · exact (stable_all_iff hK hB hD).mpr (by grind)

theorem critWidthSq_pos_of_sharp_unstable
    {K B v : Rat} (hK : 0 < K) (hB : 0 < B)
    (hv : 0 < v)
    (hsharp : qSq K B (v * v) < 1) :
    0 < critWidthSq K B v := by
  have hD : 0 < v * v := sq_pos_of_ne (by grind)
  have hlt := (qSq_lt_one_iff hK hB hD).mp hsharp
  unfold critWidthSq
  grind

/-! ## Basic mains -/

/-- Main: disk_profile_exact. -/
theorem disk_profile_exact
    {K B v sigma k : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hv : 0 < v)
    (_hs : 0 ≤ sigma)
    (hk : 0 ≤ k)
    :
    dispSq v sigma = v * v + sigma * sigma
      ∧ v * v ≤ dispSq v sigma
      ∧ 0 < dispSq v sigma
      ∧ omegaSq K B (dispSq v sigma) 0 = K
      ∧ drive K B (dispSq v sigma) k
        = -omegaSq K B (dispSq v sigma) k
      ∧ omegaSq K B (dispSq v sigma) k
        = K - B * k + dispSq v sigma * k * k
      ∧ (k < K / B →
          0 < omegaSq K B (dispSq v sigma) k)
      ∧ (B / dispSq v sigma ≤ k →
          0 < omegaSq K B (dispSq v sigma) k) := by
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  refine ⟨rfl, dispSq_ge_sharp v sigma, hD,
    omegaSq_zero K B _, drive_eq_neg_omegaSq K B _ k,
    rfl, ?_, ?_⟩
  · intro hkle
    exact omegaSq_long_wave hK hB
      (by grind) hk hkle
  · intro hkge
    exact omegaSq_short_wave hK hB hD hkge

/-- Main: dispersion_minimum. -/
theorem dispersion_minimum
    {K B D k : Rat}
    (_hK : 0 < K)
    (hB : 0 < B)
    (hD : 0 < D)
    :
    0 < peakK B D
      ∧ omegaSq K B D (peakK B D)
        = minOmegaSq K B D
      ∧ minOmegaSq K B D ≤ omegaSq K B D k
      ∧ (omegaSq K B D k = minOmegaSq K B D
          ↔ k = peakK B D)
      ∧ omegaSq K B D k
        = minOmegaSq K B D
          + D * (k - peakK B D) * (k - peakK B D)
      ∧ drive K B D (peakK B D) = growthSq K B D
      ∧ growthSq K B D = -minOmegaSq K B D := by
  refine ⟨peakK_pos hB hD,
    omegaSq_peak (by grind),
    minOmegaSq_le_omegaSq hD,
    omegaSq_eq_min_iff hD,
    omegaSq_complete_square (by grind),
    drive_peak (by grind),
    growthSq_eq_neg_min K B D⟩

/-- Main: stability_threshold. -/
theorem stability_threshold
    {K B D : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hD : 0 < D)
    :
    (1 ≤ qSq K B D ↔ critDispSq K B ≤ D)
      ∧ (1 < qSq K B D ↔ critDispSq K B < D)
      ∧ (qSq K B D < 1 ↔ D < critDispSq K B)
      ∧ (0 ≤ minOmegaSq K B D ↔ 1 ≤ qSq K B D)
      ∧ (0 < minOmegaSq K B D ↔ 1 < qSq K B D)
      ∧ (minOmegaSq K B D < 0 ↔ qSq K B D < 1)
      ∧ ((∀ k : Rat, 0 ≤ k →
            0 ≤ omegaSq K B D k)
          ↔ 1 ≤ qSq K B D)
      ∧ ((∀ k : Rat, 0 ≤ k →
            0 < omegaSq K B D k)
          ↔ 1 < qSq K B D)
      ∧ ((∃ k : Rat, 0 ≤ k ∧ omegaSq K B D k < 0)
          ↔ qSq K B D < 1) := by
  exact ⟨qSq_ge_one_iff hK hB hD,
    qSq_gt_one_iff hK hB hD,
    qSq_lt_one_iff hK hB hD,
    minOmegaSq_nonneg_iff hK hB hD,
    minOmegaSq_pos_iff hK hB hD,
    minOmegaSq_neg_iff hK hB hD,
    stable_all_iff hK hB hD,
    strict_stable_all_iff hK hB hD,
    unstable_exists_iff hK hB hD⟩

/-- Main: unstable_band. -/
theorem unstable_band
    {K B D k : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hD : 0 < D)
    :
    (omegaSq K B D k < 0
      ↔ (k - peakK B D) * (k - peakK B D)
        < bandHalfSq K B D)
      ∧ (omegaSq K B D k = 0
        ↔ (k - peakK B D) * (k - peakK B D)
          = bandHalfSq K B D)
      ∧ (0 < omegaSq K B D k
        ↔ bandHalfSq K B D
          < (k - peakK B D) * (k - peakK B D))
      ∧ (0 < bandHalfSq K B D ↔ qSq K B D < 1)
      ∧ (omegaSq K B D k < 0 → K / B < k ∧ k < B / D)
      ∧ omegaSq K B D k
        = D * ((k - peakK B D) * (k - peakK B D)
          - bandHalfSq K B D) := by
  exact ⟨omegaSq_neg_iff_band hD,
    omegaSq_zero_iff_band hD,
    omegaSq_pos_iff_band hD,
    bandHalfSq_pos_iff hK hB hD,
    fun hk => unstable_k_bounds hK hB hD hk,
    omegaSq_band_form (by grind)⟩

/-- Main: monotonicity_readouts. -/
theorem monotonicity_readouts
    {K B D1 D2 k : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hD1 : 0 < D1)
    (hD : D1 < D2)
    (hk : k ≠ 0)
    :
    omegaSq K B D1 k < omegaSq K B D2 k
      ∧ omegaSq K B D2 k - omegaSq K B D1 k
        = (D2 - D1) * k * k
      ∧ minOmegaSq K B D1 < minOmegaSq K B D2
      ∧ minOmegaSq K B D2 - minOmegaSq K B D1
        = B * B * (D2 - D1) / (4 * D1 * D2)
      ∧ peakK B D2 < peakK B D1
      ∧ qSq K B D1 < qSq K B D2
      ∧ growthSq K B D2 < growthSq K B D1 := by
  exact ⟨omegaSq_lt_dispSq hD hk,
    omegaSq_dispSq_gap K B D1 D2 k,
    minOmegaSq_lt_dispSq hB hD1 hD,
    minOmegaSq_dispSq_gap (by grind)
      (by grind : D2 ≠ 0),
    peakK_anti_dispSq hB hD1 hD,
    qSq_mono_dispSq hK hB hD,
    growthSq_anti_dispSq hB hD1 hD⟩

/-- Main: cross_readout_consistency. -/
theorem cross_readout_consistency
    {K B D v sigma r1 r2 : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hD : 0 < D)
    (hDeq : D = dispSq v sigma)
    (h1 : omegaSq K B D r1 = 0)
    (h2 : omegaSq K B D r2 = 0)
    (hne : r1 ≠ r2)
    :
    recoveredDispSqPeak B (peakK B D) = D
      ∧ recoveredDispSqMin K B (minOmegaSq K B D) = D
      ∧ recoveredWidthSq D v = sigma * sigma
      ∧ minOmegaSq K B D + B * peakK B D / 2 = K
      ∧ qSq K B D * B * peakK B D = 2 * K
      ∧ minOmegaSq K B D = K - K / qSq K B D
      ∧ growthSq K B D = K / qSq K B D - K
      ∧ r1 + r2 = B / D
      ∧ r1 * r2 = K / D := by
  have hroots := band_roots_sum_product
    (by grind : D ≠ 0) h1 h2 hne
  refine ⟨recoveredDispSqPeak_peak (by grind)
      (by grind),
    recoveredDispSqMin_min (by grind) (by grind),
    ?_, peak_min_relation (by grind),
    qSq_peak_relation (by grind) (by grind),
    minOmegaSq_eq_qSq (by grind) (by grind)
      (by grind),
    growthSq_eq_qSq (by grind) (by grind)
      (by grind),
    hroots.1, hroots.2⟩
  rw [hDeq]
  exact recoveredWidthSq_dispSq v sigma

/-- Main: width_elimination. -/
theorem width_elimination
    {K B v sigma : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hv : 0 < v)
    (_hs : 0 ≤ sigma)
    :
    (1 ≤ qSq K B (dispSq v sigma)
      ↔ critWidthSq K B v ≤ sigma * sigma)
      ∧ (1 < qSq K B (dispSq v sigma)
        ↔ critWidthSq K B v < sigma * sigma)
      ∧ (qSq K B (dispSq v sigma) < 1
        ↔ sigma * sigma < critWidthSq K B v)
      ∧ (sigma * sigma = critWidthSq K B v →
          qSq K B (dispSq v sigma) = 1
          ∧ minOmegaSq K B (dispSq v sigma) = 0
          ∧ ∀ k : Rat, 0 ≤ k →
              0 ≤ omegaSq K B (dispSq v sigma) k)
      ∧ (qSq K B (v * v) < 1 →
          0 < critWidthSq K B v) := by
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  refine ⟨width_elimination_iff hK hB hD,
    width_strict_stability_iff hK hB hD,
    width_unstable_iff hK hB hD, ?_, ?_⟩
  · intro hcrit
    have h := marginal_at_critical_width
      hK hB hD hcrit
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · intro hsharp
    exact critWidthSq_pos_of_sharp_unstable
      hK hB hv hsharp
