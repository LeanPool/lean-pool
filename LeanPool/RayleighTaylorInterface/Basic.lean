/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Rayleigh-Taylor interface: mixed-density threshold

Known relation, stated plainly: at an interface
between a heavy fluid over a light fluid, the
Rayleigh-Taylor growth rate squared is the Atwood
number times gravity times wavenumber, minus a
surface-tension term cubic in wavenumber. The
Atwood number is the density difference over the
density sum. The tension coefficient here is
declared and absorbs the known constants and the
density sum; it is not assigned. The
Rayleigh-Taylor record is cited qualitatively
only; no measured value is used anywhere, and no
DOI is asserted for it in this package.
Candidate: an interface width sigma mixes the two
densities toward each other. The mixed densities
keep the same sum, their difference shrinks by
exactly scale over scale plus sigma, so the
effective Atwood number and the buoyancy drive
shrink by that factor while the tension term,
which reads the preserved sum, is unchanged.
Width therefore cannot flip the sign of the
stratification, cannot create instability from a
stable arrangement, and with tension present
eliminates the instability past an exact width
threshold; without tension it never eliminates
it at finite width. That sign-and-threshold
structure is the discriminator. Distinct from
JeansCollapseInterface (pressure against gravity
in one cloud), ToomreDiskInterface (rotation
against gravity in a disk), ShockJumpInterface
(compression jump), and ClusterCollisionOffset
(centroid offset): here width is read from where
a heavy-over-light interface stops growing.
Interval feasibility built in from the start.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known
Rayleigh-Taylor relation and the specified
dynamics. No values are assigned and no data is
invented. Greg D. Partin's C19 foundation is
credited distinctly in the card and
formalization; Partin is not a coauthor and no
C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. Exact `Rat`
throughout; squared growth carried directly, no
root and no floating point.
-/

namespace LeanPool.RayleighTaylorInterface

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
        rw [← he]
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

theorem mul_ne_zero_of_ne {x y : Rat}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h2 : y = x⁻¹ * (x * y) := by grind
  rw [h] at h2
  grind

/-! ## Candidate definitions -/

/-- Softening factor: scale over scale plus width.
The density difference, the effective Atwood
number, and the buoyancy drive all shrink by
this factor. -/
@[expose] def soft (H sigma : Rat) : Rat :=
  H / (H + sigma)

/-- Hesitance fraction: width over scale plus
width, the share of the density difference mixed
away. -/
@[expose] def hes (H sigma : Rat) : Rat :=
  sigma / (H + sigma)

/-- Mixed heavy density across a width interface:
heavy density weighted by scale, mean density
weighted by width: mixing toward the mean. -/
@[expose] def mixHeavy (h l H sigma : Rat) : Rat :=
  (h * H + ((h + l) / 2) * sigma) / (H + sigma)

/-- Mixed light density across a width interface:
light density weighted by scale, mean density
weighted by width: mixing toward the mean. -/
@[expose] def mixLight (h l H sigma : Rat) : Rat :=
  (l * H + ((h + l) / 2) * sigma) / (H + sigma)

/-- Atwood number: density difference over density
sum, the known Rayleigh-Taylor contrast. -/
@[expose] def atwood (h l : Rat) : Rat :=
  (h - l) / (h + l)

/-- Effective Atwood number at width sigma: the
sharp Atwood number times softening. Proved
equal to the Atwood number of the mixed
densities. -/
@[expose] def atwoodEff (h l H sigma : Rat) : Rat :=
  atwood h l * soft H sigma

/-- Buoyancy drive: effective Atwood number times
gravity. The growth rate squared is this times
wavenumber minus the tension term. -/
@[expose] def buoy (h l g H sigma : Rat) : Rat :=
  atwoodEff h l H sigma * g

/-- Sharp buoyancy drive at zero width. -/
@[expose] def sharpBuoy (h l g : Rat) : Rat :=
  atwood h l * g

/-- Candidate growth rate squared at wavenumber
k: buoyancy drive times k minus declared tension
coefficient times k cubed. The tension
coefficient absorbs the known constants and the
density sum, which mixing preserves. -/
@[expose] def growthSq
    (h l g T H sigma k : Rat) : Rat :=
  buoy h l g H sigma * k - T * k * k * k

/-- Sharp growth rate squared at zero width. -/
@[expose] def sharpGrowthSq
    (h l g T k : Rat) : Rat :=
  sharpBuoy h l g * k - T * k * k * k

/-- Cutoff squared wavenumber: growth is positive
exactly below it, zero at it, negative above it,
when tension is present. -/
@[expose] def critKsq (h l g T H sigma : Rat) : Rat :=
  buoy h l g H sigma / T

/-- Width recovered from a buoyancy readout y,
given the sharp drive a = atwood * g. -/
@[expose] def recoveredWidth (a H y : Rat) : Rat :=
  H * (a / y - 1)

/-- Softening recovered from a buoyancy readout. -/
@[expose] def recoveredSoft (a y : Rat) : Rat :=
  y / a

/-- Buoyancy recovered from growth readouts at two
wavenumbers: each readout over its wavenumber is
buoyancy minus tension times squared wavenumber,
a two-by-two linear system. -/
@[expose] def buoyRec (G1 k1 G2 k2 : Rat) : Rat :=
  ((G1 / k1) * (k2 * k2) - (G2 / k2) * (k1 * k1))
    / (k2 * k2 - k1 * k1)

/-- Tension coefficient recovered from growth
readouts at two wavenumbers. -/
@[expose] def tensionRec (G1 k1 G2 k2 : Rat) : Rat :=
  ((G1 / k1) - (G2 / k2)) / (k2 * k2 - k1 * k1)

/-- Squared-wavenumber ramp: start plus one
declared increment per step. -/
@[expose] def uRamp (u0 d : Rat) (n : Nat) : Rat :=
  u0 + n * d

/-- Width ramp: start plus one declared increment
per step. -/
@[expose] def widthRamp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + n * d

/-- Amplitude evolution: multiply by a declared
step factor each step. -/
@[expose] def ampIter (a0 f : Rat) : Nat -> Rat
  | 0 => a0
  | n + 1 => ampIter a0 f n * f

/-- Accumulated cutoff margin along the
squared-wavenumber ramp, one margin readout per
step. -/
@[expose] def marginSum
    (h l g T H sigma u0 d : Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => marginSum h l g T H sigma u0 d n
      + (critKsq h l g T H sigma - uRamp u0 d n)

theorem soft_def (H sigma : Rat) :
    soft H sigma = H / (H + sigma) := rfl

theorem hes_def (H sigma : Rat) :
    hes H sigma = sigma / (H + sigma) := rfl

theorem mixHeavy_def (h l H sigma : Rat) :
    mixHeavy h l H sigma
      = (h * H + ((h + l) / 2) * sigma)
        / (H + sigma) := rfl

theorem mixLight_def (h l H sigma : Rat) :
    mixLight h l H sigma
      = (l * H + ((h + l) / 2) * sigma)
        / (H + sigma) := rfl

theorem atwood_def (h l : Rat) :
    atwood h l = (h - l) / (h + l) := rfl

theorem atwoodEff_def (h l H sigma : Rat) :
    atwoodEff h l H sigma
      = atwood h l * soft H sigma := rfl

theorem buoy_def (h l g H sigma : Rat) :
    buoy h l g H sigma
      = atwoodEff h l H sigma * g := rfl

theorem sharpBuoy_def (h l g : Rat) :
    sharpBuoy h l g = atwood h l * g := rfl

theorem growthSq_def (h l g T H sigma k : Rat) :
    growthSq h l g T H sigma k
      = buoy h l g H sigma * k - T * k * k * k := rfl

theorem sharpGrowthSq_def (h l g T k : Rat) :
    sharpGrowthSq h l g T k
      = sharpBuoy h l g * k - T * k * k * k := rfl

theorem critKsq_def (h l g T H sigma : Rat) :
    critKsq h l g T H sigma
      = buoy h l g H sigma / T := rfl

theorem recoveredWidth_def (a H y : Rat) :
    recoveredWidth a H y = H * (a / y - 1) := rfl

theorem recoveredSoft_def (a y : Rat) :
    recoveredSoft a y = y / a := rfl

theorem buoyRec_def (G1 k1 G2 k2 : Rat) :
    buoyRec G1 k1 G2 k2
      = ((G1 / k1) * (k2 * k2)
          - (G2 / k2) * (k1 * k1))
        / (k2 * k2 - k1 * k1) := rfl

theorem tensionRec_def (G1 k1 G2 k2 : Rat) :
    tensionRec G1 k1 G2 k2
      = ((G1 / k1) - (G2 / k2))
        / (k2 * k2 - k1 * k1) := rfl

theorem uRamp_def (u0 d : Rat) (n : Nat) :
    uRamp u0 d n = u0 + n * d := rfl

theorem widthRamp_def (s0 d : Rat) (n : Nat) :
    widthRamp s0 d n = s0 + n * d := rfl

/-! ## Softening and mixing lemmas -/

theorem soft_pos {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < soft H sigma :=
  div_pos_of_pos_of_pos hH (by grind)

theorem soft_nonneg {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 ≤ soft H sigma :=
  div_nonneg_of_nonneg_of_pos (by grind) (by grind)

theorem soft_lt_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    soft H sigma < 1 := by
  rw [soft_def, div_lt_iff_of_pos (by grind)]
  grind

theorem soft_le_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    soft H sigma ≤ 1 := by
  rw [soft_def, div_le_iff_of_pos (by grind)]
  grind

theorem hes_pos {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < hes H sigma :=
  div_pos_of_pos_of_pos hs (by grind)

theorem hes_lt_one {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    hes H sigma < 1 := by
  rw [hes_def, div_lt_iff_of_pos (by grind)]
  grind

theorem soft_add_hes {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    soft H sigma + hes H sigma = 1 := by
  have hne : H + sigma ≠ 0 := by grind
  rw [soft_def, hes_def]
  grind

theorem soft_zero {H : Rat} (hH : 0 < H) :
    soft H 0 = 1 := by
  have hne : H ≠ 0 := by grind
  rw [soft_def]
  grind

theorem hes_zero {H : Rat} (_hH : 0 < H) :
    hes H 0 = 0 := by
  rw [hes_def]
  grind

theorem soft_self {H : Rat} (hH : 0 < H) :
    soft H H = 1 / 2 := by
  have hne : H ≠ 0 := by grind
  rw [soft_def]
  grind

theorem soft_lt_soft {H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 < s1) (h2 : s1 < s2) :
    soft H s2 < soft H s1 := by
  rw [soft_def, soft_def,
    div_lt_div_of_pos (by grind) (by grind)]
  have hp : 0 < H * (s2 - s1) :=
    Rat.mul_pos hH (by grind)
  grind

theorem soft_le_soft {H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 < s1) (h2 : s1 ≤ s2) :
    soft H s2 ≤ soft H s1 := by
  by_cases he : s1 = s2
  · rw [he]
    grind
  · have hlt := soft_lt_soft hH h1
      (show s1 < s2 by grind)
    grind

theorem soft_eq_iff_width_eq {H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 < s1) (h2 : 0 < s2) :
    soft H s1 = soft H s2 ↔ s1 = s2 := by
  constructor
  · intro h
    by_cases he : s1 = s2
    · exact he
    · by_cases hlt : s1 < s2
      · have := soft_lt_soft hH h1 hlt
        grind
      · have := soft_lt_soft hH h2
          (show s2 < s1 by grind)
        grind
  · intro h; rw [h]

theorem soft_scale {c H sigma : Rat}
    (hc : 0 < c) (hH : 0 < H) (hs : 0 < sigma) :
    soft (c * H) (c * sigma) = soft H sigma := by
  have hne : c ≠ 0 := by grind
  have hne2 : H + sigma ≠ 0 := by grind
  rw [soft_def, soft_def]
  grind

theorem soft_large_bound {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    soft H sigma < H / sigma := by
  rw [soft_def,
    div_lt_div_of_pos (by grind) hs]
  have hp : 0 < H * H := Rat.mul_pos hH hH
  grind

theorem mix_sum {h l H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    mixHeavy h l H sigma + mixLight h l H sigma
      = h + l := by
  have hne : H + sigma ≠ 0 := by grind
  rw [mixHeavy_def, mixLight_def]
  grind

theorem mix_diff {h l H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    mixHeavy h l H sigma - mixLight h l H sigma
      = (h - l) * soft H sigma := by
  have hne : H + sigma ≠ 0 := by grind
  rw [mixHeavy_def, mixLight_def, soft_def]
  grind

theorem mixHeavy_pos {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l)
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < mixHeavy h l H sigma := by
  apply div_pos_of_pos_of_pos _ (by grind)
  have p1 : 0 < h * H := Rat.mul_pos hh hH
  have p2 : 0 < ((h + l) / 2) * sigma :=
    Rat.mul_pos (by grind) hs
  grind

theorem mixLight_pos {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l)
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < mixLight h l H sigma := by
  apply div_pos_of_pos_of_pos _ (by grind)
  have p1 : 0 < l * H := Rat.mul_pos hl hH
  have p2 : 0 < ((h + l) / 2) * sigma :=
    Rat.mul_pos (by grind) hs
  grind

theorem mixHeavy_lt_heavy {h l H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    mixHeavy h l H sigma < h := by
  rw [mixHeavy_def, div_lt_iff_of_pos (by grind)]
  have hp : 0 < ((h - l) / 2) * sigma :=
    Rat.mul_pos (by grind) hs
  have key : h * (H + sigma)
      - (h * H + ((h + l) / 2) * sigma)
      = ((h - l) / 2) * sigma := by grind
  grind

theorem light_lt_mixHeavy {h l H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    l < mixHeavy h l H sigma := by
  rw [mixHeavy_def, lt_div_iff_of_pos (by grind)]
  have hp : 0 < (h - l) * H :=
    Rat.mul_pos (by grind) hH
  have hp2 : 0 < ((h - l) / 2) * sigma :=
    Rat.mul_pos (by grind) hs
  have key : (h * H + ((h + l) / 2) * sigma)
      - l * (H + sigma)
      = (h - l) * H - ((h - l) / 2) * sigma
        + (h - l) * sigma := by grind
  grind

theorem mixLight_lt_heavy {h l H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    mixLight h l H sigma < h := by
  rw [mixLight_def, div_lt_iff_of_pos (by grind)]
  have hp : 0 < (h - l) * H :=
    Rat.mul_pos (by grind) hH
  have key : h * (H + sigma)
      - (l * H + ((h + l) / 2) * sigma)
      = (h - l) * H + ((h - l) / 2) * sigma := by
    grind
  have hp2 : 0 < ((h - l) / 2) * sigma :=
    Rat.mul_pos (by grind) hs
  grind

theorem light_lt_mixLight {h l H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    l < mixLight h l H sigma := by
  rw [mixLight_def, lt_div_iff_of_pos (by grind)]
  have hp : 0 < ((h - l) / 2) * sigma :=
    Rat.mul_pos (by grind) hs
  have key : (l * H + ((h + l) / 2) * sigma)
      - l * (H + sigma)
      = ((h - l) / 2) * sigma := by grind
  grind

theorem mixLight_lt_mixHeavy {h l H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    mixLight h l H sigma < mixHeavy h l H sigma := by
  have hd := mix_diff (h := h) (l := l) hH hs
  have hp : 0 < (h - l) * soft H sigma :=
    Rat.mul_pos (by grind) (soft_pos hH hs)
  grind

/-! ## Atwood lemmas -/

theorem atwood_lt_one {h l : Rat}
    (_hh : 0 < h) (hl : 0 < l) :
    atwood h l < 1 := by
  rw [atwood_def, div_lt_iff_of_pos (by grind)]
  grind

theorem neg_one_lt_atwood {h l : Rat}
    (hh : 0 < h) (_hl : 0 < l) :
    -1 < atwood h l := by
  rw [atwood_def, lt_div_iff_of_pos (by grind)]
  grind

theorem atwood_pos_of_lt {h l : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (hlt : l < h) :
    0 < atwood h l :=
  div_pos_of_pos_of_pos (by grind) (by grind)

theorem atwood_neg_of_lt {h l : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : h < l) :
    atwood h l < 0 := by
  have hp := atwood_pos_of_lt hl hh hlt
  have hswap : atwood l h = -atwood h l := by
    have hne : h + l ≠ 0 := by grind
    rw [atwood_def, atwood_def]
    grind
  grind

theorem atwood_eq_zero_of_eq {h l : Rat}
    (_hh : 0 < h) (he : h = l) :
    atwood h l = 0 := by
  rw [atwood_def, he]
  grind

theorem atwood_swap (h l : Rat) :
    atwood l h = -atwood h l := by
  by_cases hne : h + l = 0
  · rw [atwood_def, atwood_def]
    have h1 : l + h = 0 := by grind
    rw [h1, hne]
    grind
  · rw [atwood_def, atwood_def]
    grind

theorem atwood_scale {c h l : Rat}
    (hc : 0 < c) (hh : 0 < h) (hl : 0 < l) :
    atwood (c * h) (c * l) = atwood h l := by
  have hne : c ≠ 0 := by grind
  have hne2 : h + l ≠ 0 := by grind
  rw [atwood_def, atwood_def]
  grind

theorem atwood_lt_atwood_heavy {h1 h2 l : Rat}
    (hl : 0 < l) (h1p : 0 < h1) (hlt2 : h1 < h2) :
    atwood h1 l < atwood h2 l := by
  rw [atwood_def, atwood_def,
    div_lt_div_of_pos (by grind) (by grind)]
  have hp : 0 < (h2 - h1) * l :=
    Rat.mul_pos (by grind) hl
  grind

theorem atwood_antitone_light {h l1 l2 : Rat}
    (hh : 0 < h) (h1p : 0 < l1) (hlt2 : l1 < l2) :
    atwood h l2 < atwood h l1 := by
  rw [atwood_def, atwood_def,
    div_lt_div_of_pos (by grind) (by grind)]
  have hp : 0 < (l2 - l1) * h :=
    Rat.mul_pos (by grind) hh
  grind

theorem atwoodEff_eq_mixed {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l)
    (hH : 0 < H) (hs : 0 < sigma) :
    atwood (mixHeavy h l H sigma)
        (mixLight h l H sigma)
      = atwoodEff h l H sigma := by
  have hsum := mix_sum (h := h) (l := l) hH hs
  have hdiff := mix_diff (h := h) (l := l) hH hs
  have hne : h + l ≠ 0 := by grind
  rw [atwood_def, hsum, hdiff, atwoodEff_def,
    atwood_def]
  grind

theorem atwoodEff_pos_of_lt {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < atwoodEff h l H sigma :=
  Rat.mul_pos (atwood_pos_of_lt hh hl hlt)
    (soft_pos hH hs)

theorem atwoodEff_lt_atwood {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    atwoodEff h l H sigma < atwood h l := by
  have hA := atwood_pos_of_lt hh hl hlt
  have key := Rat.mul_lt_mul_of_pos_left
    (soft_lt_one hH hs) hA
  rw [atwoodEff_def]
  grind

theorem atwood_lt_atwoodEff_neg {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : h < l)
    (hH : 0 < H) (hs : 0 < sigma) :
    atwood h l < atwoodEff h l H sigma
      ∧ atwoodEff h l H sigma < 0 := by
  have hA : atwood h l < 0 :=
    atwood_neg_of_lt hh hl hlt
  have hsoft := soft_pos hH hs
  have hsoft1 := soft_lt_one hH hs
  constructor
  · rw [atwoodEff_def]
    have hp : 0 < (-atwood h l)
        * (1 - soft H sigma) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  · rw [atwoodEff_def]
    have hp : 0 < (-atwood h l) * soft H sigma :=
      Rat.mul_pos (by grind) hsoft
    grind

/-! ## Buoyancy and growth lemmas -/

theorem buoy_eq_sharp_mul_soft (h l g H sigma : Rat) :
    buoy h l g H sigma
      = sharpBuoy h l g * soft H sigma := by
  rw [buoy_def, atwoodEff_def, sharpBuoy_def]
  grind

theorem buoy_pos_of_lt {h l g H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    0 < buoy h l g H sigma :=
  Rat.mul_pos
    (atwoodEff_pos_of_lt hh hl hlt hH hs) hg

theorem sharpBuoy_pos_of_lt {h l g : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) :
    0 < sharpBuoy h l g :=
  Rat.mul_pos (atwood_pos_of_lt hh hl hlt) hg

theorem buoy_lt_sharp {h l g H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    buoy h l g H sigma < sharpBuoy h l g := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  have key := Rat.mul_lt_mul_of_pos_left
    (soft_lt_one hH hs) hsharp
  rw [buoy_eq_sharp_mul_soft]
  grind

theorem buoy_held_back {h l g H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    sharpBuoy h l g - buoy h l g H sigma
      = sharpBuoy h l g * hes H sigma := by
  have hsum := soft_add_hes hH hs
  rw [buoy_eq_sharp_mul_soft]
  grind

theorem buoy_antitone_sigma {h l g H s1 s2 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H)
    (h1 : 0 < s1) (h2 : s1 < s2) :
    buoy h l g H s2 < buoy h l g H s1 := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  have key := Rat.mul_lt_mul_of_pos_left
    (soft_lt_soft hH h1 h2) hsharp
  rw [buoy_eq_sharp_mul_soft, buoy_eq_sharp_mul_soft]
  grind

theorem buoy_le_of_sigma_le {h l g H s1 s2 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H)
    (h1 : 0 < s1) (h2 : s1 ≤ s2) :
    buoy h l g H s2 ≤ buoy h l g H s1 := by
  by_cases he : s1 = s2
  · rw [he]
    grind
  · have hlt2 := buoy_antitone_sigma hh hl hlt hg hH h1
      (show s1 < s2 by grind)
    grind

theorem buoy_eq_iff_sigma_eq {h l g H s1 s2 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H)
    (h1 : 0 < s1) (h2 : 0 < s2) :
    buoy h l g H s1 = buoy h l g H s2 ↔ s1 = s2 := by
  constructor
  · intro h
    by_cases he : s1 = s2
    · exact he
    · by_cases hlt2 : s1 < s2
      · have := buoy_antitone_sigma hh hl hlt hg hH
          h1 hlt2
        grind
      · have := buoy_antitone_sigma hh hl hlt hg hH
          h2 (show s2 < s1 by grind)
        grind
  · intro h; rw [h]

theorem recoveredWidth_buoy {h l g H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    recoveredWidth (sharpBuoy h l g) H
        (buoy h l g H sigma)
      = sigma := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  have hbuoy := buoy_pos_of_lt hh hl hlt hg hH hs
  have hne1 : sharpBuoy h l g ≠ 0 := by grind
  have hne2 : buoy h l g H sigma ≠ 0 := by grind
  have hne3 : H + sigma ≠ 0 := by grind
  rw [recoveredWidth_def, buoy_eq_sharp_mul_soft,
    soft_def]
  grind

theorem recoveredSoft_buoy {h l g H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma) :
    recoveredSoft (sharpBuoy h l g)
        (buoy h l g H sigma)
      = soft H sigma := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  have hne1 : sharpBuoy h l g ≠ 0 := by grind
  rw [recoveredSoft_def, buoy_eq_sharp_mul_soft]
  grind

theorem growthSq_factor (h l g T H sigma k : Rat) :
    growthSq h l g T H sigma k
      = k * (buoy h l g H sigma - T * k * k) := by
  rw [growthSq_def]
  grind

theorem growthSq_lt_sharp {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk : 0 < k) :
    growthSq h l g T H sigma k
      < sharpGrowthSq h l g T k := by
  have hb := buoy_lt_sharp hh hl hlt hg hH hs
  have key := Rat.mul_lt_mul_of_pos_right hb hk
  rw [growthSq_def, sharpGrowthSq_def]
  grind

theorem growthSq_gap_sharp {h l g T H sigma k : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    sharpGrowthSq h l g T k
        - growthSq h l g T H sigma k
      = sharpBuoy h l g * hes H sigma * k := by
  have h2 := soft_add_hes hH hs
  rw [growthSq_def, sharpGrowthSq_def,
    buoy_eq_sharp_mul_soft]
  grind

theorem critKsq_pos {h l g T H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) :
    0 < critKsq h l g T H sigma :=
  div_pos_of_pos_of_pos
    (buoy_pos_of_lt hh hl hlt hg hH hs) hT

theorem growthSq_pos_iff {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    0 < growthSq h l g T H sigma k
      ↔ k * k < critKsq h l g T H sigma := by
  have hb := buoy_pos_of_lt hh hl hlt hg hH hs
  rw [growthSq_factor, critKsq_def]
  constructor
  · intro hpos2
    have h2 : 0 < buoy h l g H sigma - T * k * k := by
      by_cases hc : 0 < buoy h l g H sigma - T * k * k
      · exact hc
      · have hp : k * (buoy h l g H sigma - T * k * k)
            ≤ 0 := by
          by_cases he : buoy h l g H sigma - T * k * k = 0
          · rw [he]; grind
          · have hneg : buoy h l g H sigma - T * k * k < 0 := by
              grind
            have hp2 : 0 < k
                * (-(buoy h l g H sigma - T * k * k)) :=
              Rat.mul_pos hk (by grind)
            grind
        grind
    rw [lt_div_iff_of_pos hT]
    have hp : 0 < (buoy h l g H sigma - T * k * k) := h2
    grind
  · intro hlt3
    rw [lt_div_iff_of_pos hT] at hlt3
    have h2 : T * k * k < buoy h l g H sigma := by
      grind
    have hp : 0 < k * (buoy h l g H sigma - T * k * k) :=
      Rat.mul_pos hk (by grind)
    grind

theorem growthSq_neg_iff {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    growthSq h l g T H sigma k < 0
      ↔ critKsq h l g T H sigma < k * k := by
  have hb := buoy_pos_of_lt hh hl hlt hg hH hs
  rw [growthSq_factor, critKsq_def]
  constructor
  · intro hneg3
    have h2 : buoy h l g H sigma - T * k * k < 0 := by
      by_cases hc : buoy h l g H sigma - T * k * k < 0
      · exact hc
      · have hp : 0 ≤ k
            * (buoy h l g H sigma - T * k * k) :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
    rw [div_lt_iff_of_pos hT]
    grind
  · intro hgt3
    rw [div_lt_iff_of_pos hT] at hgt3
    have hp : 0 < k
        * (-(buoy h l g H sigma - T * k * k)) :=
      Rat.mul_pos hk (by grind)
    grind

theorem growthSq_eq_zero_iff {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    growthSq h l g T H sigma k = 0
      ↔ k * k = critKsq h l g T H sigma := by
  have hpos := growthSq_pos_iff hh hl hlt hg hT hH hs hk
  have hneg := growthSq_neg_iff hh hl hlt hg hT hH hs hk
  constructor
  · intro heq3
    by_cases he : k * k = critKsq h l g T H sigma
    · exact he
    · by_cases hlt2 : k * k < critKsq h l g T H sigma
      · have := hpos.mpr hlt2
        grind
      · have hgt : critKsq h l g T H sigma < k * k := by
          grind
        have := hneg.mpr hgt
        grind
  · intro heq4
    by_cases he : growthSq h l g T H sigma k = 0
    · exact he
    · by_cases hlt2 : 0 < growthSq h l g T H sigma k
      · have := hpos.mp hlt2
        grind
      · have hneg2 : growthSq h l g T H sigma k < 0 := by
          grind
        have := hneg.mp hneg2
        grind

theorem buoy_lt_iff_width_gt {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    buoy h l g H sigma < T * k * k
      ↔ H * (sharpBuoy h l g / (T * k * k) - 1)
        < sigma := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  have hTk : 0 < T * k * k :=
    Rat.mul_pos (Rat.mul_pos hT hk) hk
  constructor
  · intro hlt4
    rw [buoy_eq_sharp_mul_soft, soft_def] at hlt4
    have h2 : sharpBuoy h l g * (H / (H + sigma))
        < T * k * k := hlt4
    rw [show sharpBuoy h l g * (H / (H + sigma))
        = sharpBuoy h l g * H / (H + sigma) by
        have hne : H + sigma ≠ 0 := by grind
        grind] at h2
    rw [div_lt_iff_of_pos (by grind : (0 : Rat) < H + sigma)]
      at h2
    show H * (sharpBuoy h l g / (T * k * k) - 1) < sigma
    rw [show H * (sharpBuoy h l g / (T * k * k) - 1)
        = H * (sharpBuoy h l g / (T * k * k)) - H by grind]
    have e1 : H * (sharpBuoy h l g / (T * k * k))
        = H * sharpBuoy h l g / (T * k * k) := by
      have hne : T * k * k ≠ 0 := by grind
      grind
    rw [e1]
    suffices hgoal : H * sharpBuoy h l g / (T * k * k)
        < sigma + H by grind
    rw [div_lt_iff_of_pos hTk]
    grind
  · intro hgt4
    have h2 : H * (sharpBuoy h l g / (T * k * k) - 1)
        < sigma := hgt4
    rw [show H * (sharpBuoy h l g / (T * k * k) - 1)
        = H * (sharpBuoy h l g / (T * k * k)) - H by grind]
      at h2
    have e1 : H * (sharpBuoy h l g / (T * k * k))
        = H * sharpBuoy h l g / (T * k * k) := by
      have hne : T * k * k ≠ 0 := by grind
      grind
    rw [e1] at h2
    have h3 : H * sharpBuoy h l g / (T * k * k)
        < sigma + H := by grind
    rw [div_lt_iff_of_pos hTk] at h3
    rw [buoy_eq_sharp_mul_soft, soft_def]
    rw [show sharpBuoy h l g * (H / (H + sigma))
        = sharpBuoy h l g * H / (H + sigma) by
        have hne : H + sigma ≠ 0 := by grind
        grind]
    rw [div_lt_iff_of_pos (by grind : (0 : Rat) < H + sigma)]
    grind

theorem buoy_gt_iff_width_lt {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    T * k * k < buoy h l g H sigma
      ↔ sigma
        < H * (sharpBuoy h l g / (T * k * k) - 1) := by
  have hlt_iff := buoy_lt_iff_width_gt hh hl hlt hg hT
    hH hs hk
  constructor
  · intro hgt5
    by_cases hc : sigma
        < H * (sharpBuoy h l g / (T * k * k) - 1)
    · exact hc
    · by_cases he : sigma
          = H * (sharpBuoy h l g / (T * k * k) - 1)
      · have hbuoy : buoy h l g H sigma = T * k * k := by
          have hrec := recoveredWidth_buoy hh hl hlt hg hH hs
          rw [recoveredWidth_def] at hrec
          have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
          have hb := buoy_pos_of_lt hh hl hlt hg hH hs
          have hTk : 0 < T * k * k :=
            Rat.mul_pos (Rat.mul_pos hT hk) hk
          have hne : buoy h l g H sigma ≠ 0 := by grind
          have hne2 : T * k * k ≠ 0 := by grind
          have hne3 : H ≠ 0 := by grind
          grind
        grind
      · have hgt : H * (sharpBuoy h l g / (T * k * k) - 1)
            < sigma := by grind
        have := hlt_iff.mpr hgt
        grind
  · intro hlt5
    by_cases hc : T * k * k < buoy h l g H sigma
    · exact hc
    · by_cases he : buoy h l g H sigma = T * k * k
      · have hrec := recoveredWidth_buoy hh hl hlt hg hH hs
        rw [recoveredWidth_def, he] at hrec
        grind
      · have hlt2 : buoy h l g H sigma < T * k * k := by
          grind
        have := hlt_iff.mp hlt2
        grind

theorem growthSq_neg_iff_width_gt
    {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    growthSq h l g T H sigma k < 0
      ↔ H * (sharpBuoy h l g / (T * k * k) - 1)
        < sigma := by
  have hiff := buoy_lt_iff_width_gt hh hl hlt hg hT
    hH hs hk
  rw [growthSq_factor]
  constructor
  · intro hneg3
    have h2 : buoy h l g H sigma - T * k * k < 0 := by
      by_cases hc : buoy h l g H sigma - T * k * k < 0
      · exact hc
      · have hp : 0 ≤ k
            * (buoy h l g H sigma - T * k * k) :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
    exact hiff.mp (by grind)
  · intro hgt6
    have h2 := hiff.mpr hgt6
    have hp : 0 < k
        * (-(buoy h l g H sigma - T * k * k)) :=
      Rat.mul_pos hk (by grind)
    grind

theorem growthSq_pos_iff_width_lt
    {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    0 < growthSq h l g T H sigma k
      ↔ sigma
        < H * (sharpBuoy h l g / (T * k * k) - 1) := by
  have hiff := buoy_gt_iff_width_lt hh hl hlt hg hT
    hH hs hk
  rw [growthSq_factor]
  constructor
  · intro hpos2
    have h2 : 0 < buoy h l g H sigma - T * k * k := by
      by_cases hc : 0 < buoy h l g H sigma - T * k * k
      · exact hc
      · have hp : k * (buoy h l g H sigma - T * k * k)
            ≤ 0 := by
          by_cases he : buoy h l g H sigma - T * k * k = 0
          · rw [he]; grind
          · have hp2 : 0 < k
                * (-(buoy h l g H sigma - T * k * k)) :=
              Rat.mul_pos hk (by grind)
            grind
        grind
    exact hiff.mp (by grind)
  · intro hlt6
    have h2 := hiff.mpr hlt6
    have hp : 0 < k * (buoy h l g H sigma - T * k * k) :=
      Rat.mul_pos hk (by grind)
    grind

theorem growthSq_pos_no_tension {h l g H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk : 0 < k) :
    0 < growthSq h l g 0 H sigma k := by
  have hb := buoy_pos_of_lt hh hl hlt hg hH hs
  rw [growthSq_def]
  have hp : 0 < buoy h l g H sigma * k :=
    Rat.mul_pos hb hk
  grind

theorem growthSq_neg_stable_stratification
    {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : h < l)
    (hg : 0 < g) (hT : 0 ≤ T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    growthSq h l g T H sigma k < 0 := by
  have hA : atwood h l < 0 := atwood_neg_of_lt hh hl hlt
  have heff : atwoodEff h l H sigma < 0 :=
    (atwood_lt_atwoodEff_neg hh hl hlt hH hs).2
  have hb : buoy h l g H sigma < 0 := by
    rw [buoy_def]
    have hp : 0 < (-atwoodEff h l H sigma) * g :=
      Rat.mul_pos (by grind) hg
    grind
  rw [growthSq_def]
  have hp1 : 0 < (-buoy h l g H sigma) * k :=
    Rat.mul_pos (by grind) hk
  have hp2 : 0 ≤ T * k * k * k := by
    apply Rat.mul_nonneg _ (by grind)
    apply Rat.mul_nonneg _ (by grind)
    exact Rat.mul_nonneg hT (by grind)
  grind

theorem growthSq_zero_equal_densities
    {h g T H sigma k : Rat}
    (hh : 0 < h) (_hg : 0 < g) (_hH : 0 < H)
    (_hs : 0 < sigma) (_hk : 0 < k) :
    growthSq h h g T H sigma k = -T * k * k * k := by
  have hA : atwood h h = 0 := atwood_eq_zero_of_eq hh rfl
  rw [growthSq_def, buoy_def, atwoodEff_def, hA]
  grind

/-! ## Two-wavenumber recovery -/

theorem sq_ne_of_pos_ne {k1 k2 : Rat}
    (h1 : 0 < k1) (h2 : 0 < k2) (hne : k1 ≠ k2) :
    k2 * k2 - k1 * k1 ≠ 0 := by
  intro h
  have hfact : (k2 - k1) * (k2 + k1) = 0 := by grind
  by_cases hc : k2 - k1 = 0
  · apply hne
    grind
  · have h2' : k2 + k1 = 0 := by
      have h3 : k2 + k1
          = (k2 - k1)⁻¹ * ((k2 - k1) * (k2 + k1)) := by
        grind
      rw [hfact] at h3
      grind
    grind

theorem buoyRec_correct {h l g T H sigma k1 k2 : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) :
    buoyRec (growthSq h l g T H sigma k1) k1
        (growthSq h l g T H sigma k2) k2
      = buoy h l g H sigma := by
  have hden := sq_ne_of_pos_ne hk1 hk2 hne
  have hne1 : k1 ≠ 0 := by grind
  have hne2 : k2 ≠ 0 := by grind
  rw [buoyRec_def, growthSq_def, growthSq_def]
  grind

theorem tensionRec_correct {h l g T H sigma k1 k2 : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) :
    tensionRec (growthSq h l g T H sigma k1) k1
        (growthSq h l g T H sigma k2) k2
      = T := by
  have hden := sq_ne_of_pos_ne hk1 hk2 hne
  have hne1 : k1 ≠ 0 := by grind
  have hne2 : k2 ≠ 0 := by grind
  rw [tensionRec_def, growthSq_def, growthSq_def]
  grind

/-! ## Monotonicity -/

theorem growthSq_antitone_sigma {h l g T H s1 s2 k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H)
    (h1 : 0 < s1) (h2 : s1 < s2) (hk : 0 < k) :
    growthSq h l g T H s2 k
      < growthSq h l g T H s1 k := by
  have hb := buoy_antitone_sigma hh hl hlt hg hH h1 h2
  have key := Rat.mul_lt_mul_of_pos_right hb hk
  rw [growthSq_def, growthSq_def]
  grind

theorem growthSq_antitone_tension {h l g T1 T2 H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma)
    (hT : T1 < T2) (hk : 0 < k) :
    growthSq h l g T2 H sigma k
      < growthSq h l g T1 H sigma k := by
  have hp : 0 < (T2 - T1) * k * k * k := by
    apply Rat.mul_pos _ hk
    apply Rat.mul_pos _ hk
    exact Rat.mul_pos (by grind) hk
  rw [growthSq_def, growthSq_def]
  grind

theorem buoy_lt_buoy_heavy {h1 h2 l g H sigma : Rat}
    (hl : 0 < l) (h1p : 0 < h1) (hlt2 : h1 < h2)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    buoy h1 l g H sigma < buoy h2 l g H sigma := by
  have hA := atwood_lt_atwood_heavy hl h1p hlt2
  have hsoft := soft_pos hH hs
  have key1 := Rat.mul_lt_mul_of_pos_right hA hsoft
  have key2 := Rat.mul_lt_mul_of_pos_right key1 hg
  rw [buoy_def, buoy_def, atwoodEff_def, atwoodEff_def]
  grind

theorem buoy_antitone_light {h l1 l2 g H sigma : Rat}
    (hh : 0 < h) (h1p : 0 < l1) (hlt2 : l1 < l2)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    buoy h l2 g H sigma < buoy h l1 g H sigma := by
  have hA := atwood_antitone_light hh h1p hlt2
  have hsoft := soft_pos hH hs
  have key1 := Rat.mul_lt_mul_of_pos_right hA hsoft
  have key2 := Rat.mul_lt_mul_of_pos_right key1 hg
  rw [buoy_def, buoy_def, atwoodEff_def, atwoodEff_def]
  grind

theorem buoy_lt_buoy_gravity {h l g1 g2 H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (_hg1 : 0 < g1) (hg : g1 < g2)
    (hH : 0 < H) (hs : 0 < sigma) :
    buoy h l g1 H sigma < buoy h l g2 H sigma := by
  have heff := atwoodEff_pos_of_lt hh hl hlt hH hs
  have key := Rat.mul_lt_mul_of_pos_left hg heff
  rw [buoy_def, buoy_def]
  grind

/-! ## Main declarations: basic -/

theorem mixing_profile_exact
    {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) :
    mixHeavy h l H sigma + mixLight h l H sigma
        = h + l
      ∧ mixHeavy h l H sigma - mixLight h l H sigma
        = (h - l) * soft H sigma
      ∧ atwood (mixHeavy h l H sigma)
          (mixLight h l H sigma)
        = atwoodEff h l H sigma
      ∧ l < mixLight h l H sigma
      ∧ mixLight h l H sigma < mixHeavy h l H sigma
      ∧ mixHeavy h l H sigma < h
      ∧ soft H sigma + hes H sigma = 1
      ∧ 0 < soft H sigma ∧ soft H sigma < 1
      ∧ soft H H = 1 / 2 := by
  exact ⟨mix_sum hH hs, mix_diff hH hs,
    atwoodEff_eq_mixed hh hl hH hs,
    light_lt_mixLight hh hl hlt hH hs,
    mixLight_lt_mixHeavy hh hl hlt hH hs,
    mixHeavy_lt_heavy hh hl hlt hH hs,
    soft_add_hes hH hs, soft_pos hH hs,
    soft_lt_one hH hs, soft_self hH⟩

theorem sign_regime_exact
    {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l)
    (hH : 0 < H) (hs : 0 < sigma) :
    (l < h → 0 < atwoodEff h l H sigma
      ∧ atwoodEff h l H sigma < atwood h l)
      ∧ (h = l → atwoodEff h l H sigma = 0)
      ∧ (h < l → atwood h l < atwoodEff h l H sigma
        ∧ atwoodEff h l H sigma < 0)
      ∧ -1 < atwood h l ∧ atwood h l < 1
      ∧ atwoodEff h l H sigma
        = atwood h l * soft H sigma := by
  refine ⟨fun hlt => ⟨atwoodEff_pos_of_lt hh hl hlt hH hs,
      atwoodEff_lt_atwood hh hl hlt hH hs⟩,
    fun he => ?_, fun hlt =>
      atwood_lt_atwoodEff_neg hh hl hlt hH hs,
    neg_one_lt_atwood hh hl, atwood_lt_one hh hl,
    atwoodEff_def h l H sigma⟩
  rw [atwoodEff_def, atwood_eq_zero_of_eq hh he]
  grind

theorem growth_band_threshold
    {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    (0 < growthSq h l g T H sigma k
      ↔ k * k < critKsq h l g T H sigma)
      ∧ (growthSq h l g T H sigma k = 0
        ↔ k * k = critKsq h l g T H sigma)
      ∧ (growthSq h l g T H sigma k < 0
        ↔ critKsq h l g T H sigma < k * k)
      ∧ 0 < critKsq h l g T H sigma
      ∧ growthSq h l g T H sigma k
        < sharpGrowthSq h l g T k
      ∧ sharpGrowthSq h l g T k
          - growthSq h l g T H sigma k
        = sharpBuoy h l g * hes H sigma * k := by
  exact ⟨growthSq_pos_iff hh hl hlt hg hT hH hs hk,
    growthSq_eq_zero_iff hh hl hlt hg hT hH hs hk,
    growthSq_neg_iff hh hl hlt hg hT hH hs hk,
    critKsq_pos hh hl hlt hg hT hH hs,
    growthSq_lt_sharp hh hl hlt hg hH hs hk,
    growthSq_gap_sharp hH hs⟩

theorem width_elimination_threshold
    {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    (growthSq h l g T H sigma k < 0
      ↔ H * (sharpBuoy h l g / (T * k * k) - 1)
        < sigma)
      ∧ (0 < growthSq h l g T H sigma k
        ↔ sigma
          < H * (sharpBuoy h l g / (T * k * k) - 1))
      ∧ 0 < growthSq h l g 0 H sigma k
      ∧ growthSq h l g T H sigma k
        < sharpGrowthSq h l g T k := by
  exact ⟨growthSq_neg_iff_width_gt hh hl hlt hg hT
      hH hs hk,
    growthSq_pos_iff_width_lt hh hl hlt hg hT hH hs hk,
    growthSq_pos_no_tension hh hl hlt hg hH hs hk,
    growthSq_lt_sharp hh hl hlt hg hH hs hk⟩

theorem cross_readout_consistency
    {h l g T H sigma k1 k2 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) :
    buoyRec (growthSq h l g T H sigma k1) k1
        (growthSq h l g T H sigma k2) k2
      = buoy h l g H sigma
      ∧ tensionRec (growthSq h l g T H sigma k1) k1
          (growthSq h l g T H sigma k2) k2
        = T
      ∧ recoveredWidth (sharpBuoy h l g) H
          (buoy h l g H sigma)
        = sigma
      ∧ recoveredSoft (sharpBuoy h l g)
          (buoy h l g H sigma)
        = soft H sigma := by
  exact ⟨buoyRec_correct hh hl hlt hg hH hs hk1 hk2 hne,
    tensionRec_correct hh hl hlt hg hH hs hk1 hk2 hne,
    recoveredWidth_buoy hh hl hlt hg hH hs,
    recoveredSoft_buoy hh hl hlt hg hH hs⟩

theorem width_identification
    {h l g H s1 s2 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H)
    (h1 : 0 < s1) (h2 : 0 < s2) :
    recoveredWidth (sharpBuoy h l g) H
        (buoy h l g H s1)
      = s1
      ∧ (buoy h l g H s1 = buoy h l g H s2
        ↔ s1 = s2)
      ∧ (soft H s1 = soft H s2 ↔ s1 = s2)
      ∧ (s1 < s2 → buoy h l g H s2
          < buoy h l g H s1) := by
  exact ⟨recoveredWidth_buoy hh hl hlt hg hH h1,
    buoy_eq_iff_sigma_eq hh hl hlt hg hH h1 h2,
    soft_eq_iff_width_eq hH h1 h2,
    fun hlt2 => buoy_antitone_sigma hh hl hlt hg hH
      h1 hlt2⟩

theorem monotonicity_exact
    {h1 h2 l1 l2 g1 g2 T1 T2 H s1 s2 k : Rat}
    (hh1 : 0 < h1) (hh2 : h1 < h2)
    (hl1 : 0 < l1) (hl2 : l1 < l2)
    (hg1 : 0 < g1) (hg2 : g1 < g2)
    (hT : T1 < T2) (hH : 0 < H)
    (hs1 : 0 < s1) (hs2 : s1 < s2) (hk : 0 < k)
    (hlt : l1 < h1) :
    buoy h1 l1 g1 H s2 < buoy h1 l1 g1 H s1
      ∧ growthSq h1 l1 g1 T1 H s2 k
        < growthSq h1 l1 g1 T1 H s1 k
      ∧ growthSq h1 l1 g1 T2 H s1 k
        < growthSq h1 l1 g1 T1 H s1 k
      ∧ buoy h1 l1 g1 H s1 < buoy h2 l1 g1 H s1
      ∧ buoy h1 l2 g1 H s1 < buoy h1 l1 g1 H s1
      ∧ buoy h1 l1 g1 H s1 < buoy h1 l1 g2 H s1 := by
  exact ⟨buoy_antitone_sigma hh1 hl1 hlt hg1 hH hs1 hs2,
    growthSq_antitone_sigma hh1 hl1 hlt hg1 hH hs1 hs2 hk,
    growthSq_antitone_tension hh1 hl1 hlt hg1 hH hs1 hT hk,
    buoy_lt_buoy_heavy hl1 hh1 hh2 hg1 hH hs1,
    buoy_antitone_light hh1 hl1 hl2 hg1 hH hs1,
    buoy_lt_buoy_gravity hh1 hl1 hlt hg1 hg2 hH hs1⟩
