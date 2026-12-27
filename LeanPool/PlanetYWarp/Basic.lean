/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

/-!
# Planet Y warp: declared inputs and rational toolkit

Candidate only. No discovery claim. Claims only what is proved
here.

Planet Y is the unseen Mercury-to-Earth-mass body at roughly
100-200 AU with inclination at least about ten degrees proposed
by Siraj, Chyba and Tremaine (2025) to explain a warped mean
plane of the distant Kuiper belt: "Measuring the Mean Plane of
the Distant Kuiper Belt", arXiv:2508.14156, MNRAS 543,
L27-L33 (2025), doi:10.1093/mnrasl/slaf091. That paper, its
Table 1 sample of 46 non-resonant trans-Neptunian objects at
80-400 AU, and its von Mises mean-plane estimator (its Eq. 16)
are the source of the declared paper inputs below. The paper is
cited as a source of inputs; no result of the paper is restated
as proved here, and no text, table, or code of the paper is
reproduced.

The reproduction and stress-test numbers declared below are
from Joseph Bolle's 2026-12-26 analysis record (Planet Y warp
reproduction, independent SBDynT-like clone classification, and
degradation index), computed against the JPL Small-Body
Database query API catalog fetched 2026-12-26. Headline
declared facts: on the paper's Table 1 sample the warp
reproduces at inclination 13.3 degrees, node 118 degrees,
significance 2.71 sigma against the paper's 2.74 sigma; on
independently classified samples the warp is not robust
(0.33, 0.63, 1.16 and 1.98 sigma across tiers); the proposed
degradation index gives model-example values 0.14 (fresh
Earth-mass), 0.57 (darkened Earth-mass), 0.81 (bare dark
Earth-mass), 0.29 (fresh Mercury-mass) and 0.75 (dark
Mercury-mass) at 150 AU. Every such number enters this package
as a declared rational input, rounded as reported, and is used
only inside explicit enclosures, orderings, and threshold
comparisons. Nothing here derives a warp, a significance, a
classification, an albedo, or a planet from first principles,
and nothing here claims Planet Y exists.

The degradation index is a proposed model of Joseph Bolle's,
calibrated on a dead-planet candidate; its methane,
atmosphere-loss and thermal components are unmeasured for
Planet Y. It is formalized as a declared weighted index with
proved bounds, monotonicity, ordering of the declared model
examples, and non-identifiability fences, never as a measured
property of a real body.

Naming: "Bolle" is recorded only as Joseph Bolle's naming
preference in the event of a future discovery by others. No
naming right, priority right, or discovery claim is asserted,
and the falsification module proves the preference is
conditional in exactly that sense.

No C19 context is used in this package, so no C19 credit
arises here; the wider programme's C19 lattice context is
Greg D. Partin's work and is distinct from everything below.
-/

namespace LeanPool.PlanetYWarp

public section

/-! ## Rational toolkit -/

/-- Absolute value on `Rat` (Lean core has no `|·|` for `Rat`). -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_zero : absRat 0 = 0 := by
  unfold absRat; split <;> grind

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> constructor <;> grind

theorem neg_absRat_le (x : Rat) : -absRat x ≤ x := by
  unfold absRat; split <;> grind

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_le_iff {x b : Rat} :
    absRat x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold absRat; split <;> constructor <;> grind

theorem absRat_lt_iff {x b : Rat} :
    absRat x < b ↔ -b < x ∧ x < b := by
  unfold absRat; split <;> constructor <;> grind

theorem absRat_of_nonpos {x : Rat} (h : x ≤ 0) :
    absRat x = -x := by
  unfold absRat; split <;> grind

/-- Membership in a closed rational interval, as a predicate so
enclosure statements stay explicit. -/
@[expose] def InInterval (lo hi x : Rat) : Prop := lo ≤ x ∧ x ≤ hi

theorem interval_width_nonneg {lo hi x : Rat}
    (h : InInterval lo hi x) : 0 ≤ hi - lo := by
  unfold InInterval at h; grind

theorem interval_mono {lo hi lo' hi' x : Rat}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (h : InInterval lo hi x) : InInterval lo' hi' x := by
  unfold InInterval at h ⊢; constructor <;> grind

theorem interval_midpoint_mem {lo hi : Rat} (h : lo ≤ hi) :
    InInterval lo hi ((lo + hi) / 2) := by
  unfold InInterval; constructor <;> grind

theorem interval_width_eq {lo hi : Rat} :
    hi - lo = (hi - lo) := rfl

/-- Clipping to the unit interval, the `clip` of the proposed
degradation index. -/
@[expose] def clip01 (x : Rat) : Rat :=
  if x < 0 then 0 else if 1 < x then 1 else x

theorem clip01_mem (x : Rat) : InInterval 0 1 (clip01 x) := by
  unfold clip01 InInterval
  split
  · constructor <;> grind
  · split <;> constructor <;> grind

theorem clip01_of_mem {x : Rat} (h : InInterval 0 1 x) :
    clip01 x = x := by
  unfold clip01 InInterval at *
  split
  · grind
  · split <;> grind

theorem clip01_mono {x y : Rat} (h : x ≤ y) :
    clip01 x ≤ clip01 y := by
  unfold clip01
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
    by_cases hx1 : 1 < x <;> by_cases hy1 : 1 < y <;>
    simp [hx, hy, hx1, hy1] <;> grind

theorem clip01_idempotent (x : Rat) :
    clip01 (clip01 x) = clip01 x :=
  clip01_of_mem (clip01_mem x)

theorem clip01_zero : clip01 0 = 0 := by
  unfold clip01; grind

theorem clip01_one : clip01 1 = 1 := by
  unfold clip01; grind

/-- Square monotonicity on non-negative rationals, in product
form so core `grind` can close the arithmetic. -/
theorem sq_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h3 := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b)
  grind

theorem sq_strictMono {a b : Rat} (ha : 0 ≤ a) (h : a < b) :
    a * a < b * b := by
  have h1 : a * a ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b := by
    by_cases hb : a = 0
    · subst hb
      have : 0 < b * b := Rat.mul_pos h h
      grind
    · exact Rat.mul_lt_mul_of_pos_right h (by grind)
  grind

theorem sq_le_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * a ≤ b * b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · exfalso
      have hlt : b * b < a * a := sq_strictMono hb (by grind)
      grind
  · exact sq_mono ha

theorem sq_lt_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * a < b * b ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hle : b * b ≤ a * a := sq_mono hb (by grind)
      grind
  · exact sq_strictMono ha

theorem mul_le_mul_of_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : a ≤ b) (h2 : c ≤ d) :
    a * c ≤ b * d := by
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 hc
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 (by grind : 0 ≤ b)
  grind

theorem div_pos_of {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · exfalso
    have hlt : a / b < 0 := by grind
    rw [Rat.div_lt_iff hb] at hlt
    grind

/-- Circular distance in degrees between two nodes, in
`[0, 180]`, for node-direction comparisons. Inputs are
declared node longitudes in `[0, 360)`. -/
@[expose] def nodeDistance (a b : Rat) : Rat :=
  if absRat (a - b) ≤ 180 then absRat (a - b)
  else 360 - absRat (a - b)

theorem nodeDistance_nonneg {a b : Rat}
    (_ha : InInterval 0 360 a) (_hb : InInterval 0 360 b) :
    0 ≤ nodeDistance a b := by
  unfold nodeDistance InInterval at *
  have h1 := absRat_nonneg (a - b)
  have h2 : absRat (a - b) ≤ 360 := by
    rw [absRat_le_iff]; constructor <;> grind
  split <;> grind

theorem nodeDistance_le_180 {a b : Rat}
    (_ha : InInterval 0 360 a) (_hb : InInterval 0 360 b) :
    nodeDistance a b ≤ 180 := by
  unfold nodeDistance InInterval at *
  have h1 := absRat_nonneg (a - b)
  split
  · assumption
  · grind

theorem nodeDistance_symm (a b : Rat) :
    nodeDistance a b = nodeDistance b a := by
  unfold nodeDistance
  have h : absRat (a - b) = absRat (b - a) := by
    have h2 : b - a = -(a - b) := by grind
    rw [h2, absRat_neg]
  rw [h]

theorem nodeDistance_self (a : Rat) : nodeDistance a a = 0 := by
  unfold nodeDistance
  have h : absRat (a - a) = 0 := by
    have h2 : a - a = (0 : Rat) := by grind
    rw [h2]; exact absRat_zero
  rw [h]
  split <;> grind

/-! ## Declared paper inputs (Siraj, Chyba and Tremaine 2025)

Cited for inputs only: arXiv:2508.14156, MNRAS 543, L27-L33
(2025), doi:10.1093/mnrasl/slaf091. Warp significance 2.52
sigma at 80-200 AU and 2.74 sigma at 80-400 AU against the
invariable plane (inclination 1.6 degrees, node 107 degrees);
warp roughly inclination 15 degrees, node 120 degrees, with
large errors; preferred perturber 0.06-1 Earth masses at
100-200 AU with inclination at least about 10 degrees. These
are declared inputs, not results proved here. -/

/-- Declared paper warp significance at 80-400 AU, 2.74 sigma. -/
@[expose] def paperSigma80400 : Rat := 274 / 100

/-- Declared paper warp significance at 80-200 AU, 2.52 sigma. -/
@[expose] def paperSigma80200 : Rat := 252 / 100

/-- Declared paper warp inclination, about 15 degrees. -/
@[expose] def paperWarpIncl : Rat := 15

/-- Declared paper warp node, about 120 degrees. -/
@[expose] def paperWarpNode : Rat := 120

/-- Declared invariable-plane inclination, 1.6 degrees. -/
@[expose] def invariableIncl : Rat := 16 / 10

/-- Declared invariable-plane node, 107 degrees. -/
@[expose] def invariableNode : Rat := 107

/-- Declared preferred perturber mass window, Earth masses. -/
@[expose] def planetYMassLo : Rat := 6 / 100

/-- Declared preferred perturber mass window top, Earth masses. -/
@[expose] def planetYMassHi : Rat := 1

/-- Declared preferred perturber distance window, AU. -/
@[expose] def planetYDistLo : Rat := 100

/-- Declared preferred perturber distance window top, AU. -/
@[expose] def planetYDistHi : Rat := 200

/-- Declared preferred perturber inclination floor, degrees. -/
@[expose] def planetYInclFloor : Rat := 10

/-! ## Declared reproduction inputs (2026-12-26 record)

Paper Table 1 sample, current JPL SBDB elements, paper Eq. 16
estimator. Declared rounded values from the analysis record;
heliocentric osculating elements against the paper's
barycentric snapshot is a recorded limitation, carried as a
fence in the card and README, not hidden. -/

/-- Reproduction warp inclination at 80-400 AU, 13.28 degrees. -/
@[expose] def reproIncl80400 : Rat := 1328 / 100

/-- Reproduction warp node at 80-400 AU, 117.94 degrees. -/
@[expose] def reproNode80400 : Rat := 11794 / 100

/-- Reproduction significance at 80-400 AU, 2.714 sigma. -/
@[expose] def reproSigma80400 : Rat := 2714 / 1000

/-- Reproduction delta log-likelihood at 80-400 AU, 3.6831. -/
@[expose] def reproDlogL80400 : Rat := 36831 / 10000

/-- Reproduction false-alarm probability at 80-400 AU, 2.51%. -/
@[expose] def reproFap80400 : Rat := 251 / 10000

/-- Reproduction sample size at 80-400 AU. -/
@[expose] def reproN80400 : Rat := 46

/-- Reproduction warp inclination at 80-200 AU, 13.25 degrees. -/
@[expose] def reproIncl80200 : Rat := 1325 / 100

/-- Reproduction warp node at 80-200 AU, 114.18 degrees. -/
@[expose] def reproNode80200 : Rat := 11418 / 100

/-- Reproduction significance at 80-200 AU, 2.37 sigma. -/
@[expose] def reproSigma80200 : Rat := 237 / 100

/-- Reproduction sample size at 80-200 AU. -/
@[expose] def reproN80200 : Rat := 32

/-- Reproduction warp inclination at 200-400 AU, 13.88 degrees. -/
@[expose] def reproIncl200400 : Rat := 1388 / 100

/-- Reproduction warp node at 200-400 AU, 124.7 degrees. -/
@[expose] def reproNode200400 : Rat := 1247 / 10

/-- Reproduction significance at 200-400 AU, 1.346 sigma. -/
@[expose] def reproSigma200400 : Rat := 1346 / 1000

/-- Reproduction sample size at 200-400 AU. -/
@[expose] def reproN200400 : Rat := 14

/-- Naive orbit-normal averaging inclination at 80-400 AU,
6.77 degrees: estimator choice matters, as the paper warned. -/
@[expose] def naiveIncl80400 : Rat := 677 / 100

/-- Naive orbit-normal averaging node at 80-400 AU, 136.95. -/
@[expose] def naiveNode80400 : Rat := 13695 / 100

/-- Bootstrap median warp inclination, 13.77 degrees. -/
@[expose] def bootstrapMedianIncl : Rat := 1377 / 100

/-- Bootstrap 16th percentile warp inclination, 10.41 degrees. -/
@[expose] def bootstrapInclLo : Rat := 1041 / 100

/-- Bootstrap 84th percentile warp inclination, 16.75 degrees. -/
@[expose] def bootstrapInclHi : Rat := 1675 / 100

/-- Null Monte Carlo fraction reaching observed delta logL at
80-400 AU, 2.5 percent of 1000 trials. -/
@[expose] def nullFrac80400 : Rat := 25 / 1000

/-- Null Monte Carlo fraction at 80-200 AU, 7.3 percent. -/
@[expose] def nullFrac80200 : Rat := 73 / 1000

/-! ## Declared independent-classification inputs

Independent SBDynT-like clone classification (not official
SBDynT: 3 heuristic clones over 0.5 Myr against SBDynT's 90
covariance clones over 10 Myr), current catalog, condition
code at most 6. Tier significances at 80-400 AU from the
analysis record's machine-readable results. -/

/-- Strict tier significance, 0.329 sigma, n = 110. -/
@[expose] def strictSigma : Rat := 329 / 1000

/-- Strict tier sample size at 80-400 AU. -/
@[expose] def strictN : Rat := 110

/-- Strict tier warp inclination, 1.98 degrees. -/
@[expose] def strictIncl : Rat := 198 / 100

/-- Strict tier warp node, 86.08 degrees. -/
@[expose] def strictNode : Rat := 8608 / 100

/-- Moderate tier significance, 0.63 sigma, n = 193. -/
@[expose] def moderateSigma : Rat := 63 / 100

/-- Moderate tier sample size at 80-400 AU. -/
@[expose] def moderateN : Rat := 193

/-- Moderate tier warp inclination, 2.26 degrees. -/
@[expose] def moderateIncl : Rat := 226 / 100

/-- Moderate tier warp node, 132.9 degrees. -/
@[expose] def moderateNode : Rat := 1329 / 10

/-- Any-clone non-librating tier significance, 1.156 sigma. -/
@[expose] def anyCloneSigma : Rat := 1156 / 1000

/-- Any-clone non-librating tier sample size. -/
@[expose] def anyCloneN : Rat := 215

/-- Strict tier with condition code at most 3: 1.978 sigma. -/
@[expose] def strictCc3Sigma : Rat := 1978 / 1000

/-- Strict condition-code-at-most-3 sample size. -/
@[expose] def strictCc3N : Rat := 55

/-- Strict cc-at-most-3 warp inclination, 9.61 degrees. -/
@[expose] def strictCc3Incl : Rat := 961 / 100

/-- Strict cc-at-most-3 warp node, 93.31 degrees. -/
@[expose] def strictCc3Node : Rat := 9331 / 100

/-- Non-librating cc-at-most-3 significance, 1.608 sigma. -/
@[expose] def nonlibCc3Sigma : Rat := 1608 / 1000

/-- Non-librating cc-at-most-3 warp node, 297.23 degrees:
directionally mixed against the paper node near 120. -/
@[expose] def nonlibCc3Node : Rat := 29723 / 100

/-- Table 1 objects passing the strict tier, 13 of 46. -/
@[expose] def table1PassStrict : Rat := 13

/-- Table 1 objects passing the moderate tier, 25 of 46. -/
@[expose] def table1PassModerate : Rat := 25

/-- Strict-tier null fraction reaching observed delta logL,
94.2 percent: the strict warp is null-consistent. -/
@[expose] def strictNullFrac : Rat := 942 / 1000

/-- Sensitivity: excluding inclination above 35 degrees from
the Table 1 sample drops significance to 1.864 sigma. -/
@[expose] def exclHighInclSigma : Rat := 1864 / 1000

/-- Sensitivity: excluding perihelion above 50 AU sednoids
leaves significance at 2.507 sigma. -/
@[expose] def exclSednoidSigma : Rat := 2507 / 1000

/-! ## Declared degradation-index model examples

Proposed model only. Components are declared scenario inputs;
methane, atmosphere-loss and thermal terms are unmeasured for
Planet Y. Magnitudes are declared model outputs at 150 AU
unless named otherwise. -/

/-- Fresh icy Earth-mass declared degradation index, 0.143. -/
@[expose] def diFreshEarth : Rat := 143 / 1000

/-- Darkened Earth-mass declared degradation index, 0.565. -/
@[expose] def diDarkenedEarth : Rat := 565 / 1000

/-- Bare dark Earth-mass declared degradation index, 0.811. -/
@[expose] def diBareEarth : Rat := 811 / 1000

/-- Fresh Mercury-mass declared degradation index, 0.291. -/
@[expose] def diFreshMercury : Rat := 291 / 1000

/-- Dark Mercury-mass declared degradation index, 0.752. -/
@[expose] def diDarkMercury : Rat := 752 / 1000

/-- Dead Planet Nine candidate calibration index, 0.787.
A distinct candidate, used only as the calibration anchor. -/
@[expose] def diDeadCandidate : Rat := 787 / 1000

/-- Fresh Earth-mass declared r magnitude at 150 AU, 16.45. -/
@[expose] def magFreshEarth150 : Rat := 1645 / 100

/-- Darkened Earth-mass declared r magnitude at 150 AU. -/
@[expose] def magDarkenedEarth150 : Rat := 184 / 10

/-- Bare dark Earth-mass declared r magnitude at 150 AU. -/
@[expose] def magBareEarth150 : Rat := 1989 / 100

/-- Fresh Mercury-mass declared r magnitude at 150 AU. -/
@[expose] def magFreshMercury150 : Rat := 1949 / 100

/-- Dark Mercury-mass declared r magnitude at 150 AU, 21.75. -/
@[expose] def magDarkMercury150 : Rat := 2175 / 100

/-- Dark Mercury-mass declared r magnitude at 100 AU. -/
@[expose] def magDarkMercury100 : Rat := 1998 / 100

/-- Dark Mercury-mass declared r magnitude at 200 AU. -/
@[expose] def magDarkMercury200 : Rat := 23

/-- Fresh Earth-mass declared r magnitude at 200 AU. -/
@[expose] def magFreshEarth200 : Rat := 177 / 10

/-- Bare dark Earth-mass declared r magnitude at 200 AU. -/
@[expose] def magBareEarth200 : Rat := 2115 / 100

end

end LeanPool.PlanetYWarp
