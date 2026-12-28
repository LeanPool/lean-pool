/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# AGC beam evolution: the specified model

Candidate only, not a confirmed dark galaxy. Claims only
what Lean proves.

This project is about *evolution and attainment* for the
beam-dilution and injection-recovery observables of the
AGC 322753 dark-galaxy candidate, not about static
identifiability identities on arbitrary states. The
specified dynamics is deliberately small and exact: a
state carries a source area, a beam area, and an injected
flux, all over `Rat`, and one step adds three declared
increments, one to each component. Iterating that step
is the evolution studied in the next module. The
questions are what the evolved dilution
`src / (src + beam)`, the evolved injection margin, and
the evolved signal-to-noise squared attain, when they
attain it, what explicit choice of increment forces
attainment after a prescribed number of steps, and which
attainments are impossible under the stated hypotheses.

Source for every observational number declared in this
file: Marco Monaci, Duncan A. Forbes, Warrick J. Couch,
and Jean P. Brodie, "AGC 322753: A dark galaxy candidate
detected by ALFALFA and FASHI", MNRAS 552(4), stag1874
(2026), DOI 10.1093/mnras/stag1874, together with the
[December 26 archival reanalysis](https://doi.org/10.5281/zenodo.25661461).
The archived g-band fractions in `04-agc-results.json` are encoded using the
report's 60 trials per cell at an exponential-disc mass-to-light ratio of 0.5.
Lean proves arithmetic consequences of the declared inputs and rational dynamics.
Lean does not prove that AGC 322753 is a dark galaxy,
that it has no stellar counterpart, that any area or
flux actually evolves by the declared increments, or
that any follow-up observation will detect anything.
The authors themselves call it a candidate, note it is
too massive to be totally starless in current models,
and do not exclude a tidal origin in principle. Those
fences are part of every claim in this project.

Model conventions, kept rational and abstract on purpose:

* Areas are carried directly, not as radii. A beam of
  declared width `w` enters through the area proxy
  `w ^ 2`; only ratios of such proxies are ever used, so
  no shape constant and no pi is evaluated anywhere.
* Dilution is `src / (src + beam)`: in the declared
  dilution model the observed peak surface brightness
  is the intrinsic peak times this factor. It is a
  declared model, not a beam pattern.
* The injection margin at declared threshold coefficient
  `c` is `flux - c * (src + beam)`: injected flux minus
  the flux a recovery cut at coefficient `c` over the
  total area would demand. Its sign is the recovery
  verdict of the declared cut, nothing more.
* Signal-to-noise is carried squared,
  `flux ^ 2 / (sigma ^ 2 * (src + beam))`, so no square
  root is ever evaluated. Recovery at signal-to-noise
  at least `5` is the squared inequality against `25`.
* Completeness is a plain recovered-over-trials
  fraction. No sampling model is assumed.

Magnitudes are not formalized. The increments of the
dynamics are declared model inputs, not measured rates:
the evolution is a specified scenario family (source
growth, beam change between instruments, deeper
injection), and every attainment statement is about
evolved states of this specified model only.
-/

namespace LeanPool.AgcBeamEvolution

public section

/-! ## Declared observational inputs (Monaci et al. 2026) -/

/-- Adopted HI mass, about `2 * 10 ^ 9` solar masses.
Declared input: Monaci et al. 2026,
DOI 10.1093/mnras/stag1874. Rounded; used only as
declared. -/
@[expose] def hiMass : Rat := 2 * 10 ^ 9

/-- Stellar-mass upper limit `5 * 10 ^ 7` solar masses
from the paper's injection tests at declared effective
radius and mass-to-light ratio. Declared,
model-dependent input: Monaci et al. 2026. -/
@[expose] def stellarMassLimit : Rat := 5 * 10 ^ 7

/-- Assumed mean distance 95 Mpc, about 310 million
light-years. Declared input: Monaci et al. 2026. -/
@[expose] def distanceMpc : Rat := 95

/-- ALFALFA (Arecibo) beam full width 3.5 arcmin.
Declared input: Monaci et al. 2026. -/
@[expose] def areciboBeamArcmin : Rat := 7 / 2

/-- FASHI (FAST) beam full width 3 arcmin. Declared
input: Monaci et al. 2026. -/
@[expose] def fastBeamArcmin : Rat := 3

/-- Separation of the two beam centres, 2.2 arcmin.
Declared input: Monaci et al. 2026. -/
@[expose] def beamSeparationArcmin : Rat := 11 / 5

/-- Arecibo beam area proxy: declared width squared,
`49 / 4`. Only ratios of area proxies are used. -/
@[expose] def areciboBeamArea : Rat := areciboBeamArcmin ^ 2

/-- FAST beam area proxy: declared width squared, `9`.
Only ratios of area proxies are used. -/
@[expose] def fastBeamArea : Rat := fastBeamArcmin ^ 2

/-- HI radius about 13 kpc from the size relation.
Declared input: Monaci et al. 2026. -/
@[expose] def hiRadiusKpc : Rat := 13

/-- Edge-on dynamical mass estimate about
`5.5 * 10 ^ 9` solar masses. Declared input:
Monaci et al. 2026. -/
@[expose] def dynamicalMassEdgeOn : Rat := 55 / 10 * 10 ^ 9

/-- The archived grid counts recoveries at signal-to-noise strictly greater than `5`.
The model uses `5` as its cutoff and `25` in the squared comparisons. -/
@[expose] def snrThreshold : Rat := 5

/-- Trials per archived grid cell, 60. -/
@[expose] def gridTrials : Rat := 60

/-- Recovered count from the archived fraction at stellar mass
`5 * 10 ^ 7`, effective radius 2 kpc, face-on: 50 of
60. -/
@[expose] def gridRe2M5e7I0 : Rat := 50

/-- Recovered count from the archived fraction at stellar mass
`5 * 10 ^ 7`, effective radius 4 kpc, face-on: 1 of
60. -/
@[expose] def gridRe4M5e7I0 : Rat := 1

/-- Recovered count from the archived fraction at stellar mass
`5 * 10 ^ 7`, effective radius 6 kpc, face-on: 0 of
60. -/
@[expose] def gridRe6M5e7I0 : Rat := 0

/-- Recovered count from the archived fraction at stellar mass
`10 ^ 8`, effective radius 6 kpc, face-on: 23 of 60. -/
@[expose] def gridRe6M1e8I0 : Rat := 23

/-! ## The specified state and parameters -/

/-- Declared parameters of the beam evolution: the
per-step increments of source area, beam area, and
injected flux. These are scenario inputs, not measured
rates; a negative beam increment models moving to a
smaller beam, a positive flux increment models deeper
injection, and so on. -/
structure BeamParams where
  /-- Change in source area per step, in pixel areas. -/
  srcStep : Rat
  /-- Change in beam area per step, in pixel areas. -/
  beamStep : Rat
  /-- Change in injected flux per step. -/
  fluxStep : Rat

/-- A state of the beam evolution: source area, beam
area, and injected flux, exact rationals. Areas and
flux are meaningful at positive values; every theorem
using them carries that hypothesis explicitly. -/
structure BeamState where
  /-- Current source area in pixel areas. -/
  src : Rat
  /-- Current beam area in pixel areas. -/
  beam : Rat
  /-- Current total injected flux. -/
  flux : Rat

/-- Closed interval membership, endpoints included. -/
@[expose] def InInterval (lo hi x : Rat) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- Total area over which the injected flux is spread
and against which the beam dilutes: source plus beam. -/
@[expose] def totalArea (s : BeamState) : Rat :=
  s.src + s.beam

/-- Beam dilution factor of a state:
`src / (src + beam)`. In the declared dilution model
the observed peak is the intrinsic peak times this
factor. -/
@[expose] def dilution (s : BeamState) : Rat :=
  s.src / totalArea s

/-- Diluted peak surface brightness in the declared
model: intrinsic peak times the dilution factor. -/
@[expose] def dilutedPeak (peak : Rat) (s : BeamState) :
    Rat :=
  peak * dilution s

/-- The cross drift of parameters against a state:
`srcStep * beam - beamStep * src`. Its sign is the
direction in which dilution moves, and it is invariant
through the evolution; both facts are proved in the
Evolution module. -/
@[expose] def crossDrift (p : BeamParams) (s : BeamState) :
    Rat :=
  p.srcStep * s.beam - p.beamStep * s.src

/-- Linear recovery margin with `c` in integrated flux per pixel area.
Both areas are measured in pixel areas on the same fixed pixel grid. -/
@[expose] def margin (c : Rat) (s : BeamState) : Rat :=
  s.flux - c * totalArea s

/-- Squared signal-to-noise on a fixed pixel-area scale.
Here `sigma` is the RMS noise of one independent pixel, in the same flux unit
as the integrated flux. Positive-emission detection also requires positive flux. -/
@[expose] def snrSq (sigma : Rat) (s : BeamState) : Rat :=
  s.flux ^ 2 / (sigma ^ 2 * totalArea s)

/-- Injection-recovery completeness: recovered over
trials. -/
@[expose] def completeness (recovered trials : Rat) :
    Rat :=
  recovered / trials

/-- The scaled state: every component multiplied by a
declared factor. Dilution is invariant under positive
scaling, which is one source of non-unique attainment
histories. -/
@[expose] def scaleState (k : Rat) (s : BeamState) :
    BeamState :=
  ⟨k * s.src, k * s.beam, k * s.flux⟩

/-- The scaled parameters: every increment multiplied
by a declared factor, matching `scaleState`. -/
@[expose] def scaleParams (k : Rat) (p : BeamParams) :
    BeamParams :=
  ⟨k * p.srcStep, k * p.beamStep, k * p.fluxStep⟩

/-! ## Division order toolkit (core has only strict forms) -/

theorem div_nonneg_of {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · exfalso
    have hlt : a / b < 0 := by grind
    rw [Rat.div_lt_iff hb] at hlt
    grind

theorem div_pos_of {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

/-- Cross-multiplication criterion for division order
at positive denominators: the workhorse for every
threshold transport in this project. -/
theorem div_le_div_of_cross {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v ≤ u * y) :
    x / y ≤ u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hnn : 0 ≤ (u * y - x * v) / (v * y) :=
    div_nonneg_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem div_lt_div_of_cross_lt {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v < u * y) :
    x / y < u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hpos : 0 < (u * y - x * v) / (v * y) :=
    div_pos_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem cross_le_of_div_le {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x / y ≤ u / v) :
    x * v ≤ u * y := by
  by_cases hc : x * v ≤ u * y
  · exact hc
  · exfalso
    have hlt : u / v - x / y < 0 := by
      have hdiff : u / v - x / y =
          (u * y - x * v) / (v * y) := by
        grind
      rw [hdiff, Rat.div_lt_iff (Rat.mul_pos hv hy)]
      grind
    grind

theorem cross_lt_of_div_lt {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x / y < u / v) :
    x * v < u * y := by
  by_cases hc : x * v < u * y
  · exact hc
  · exfalso
    have hle : u / v ≤ x / y :=
      div_le_div_of_cross hv hy (by grind)
    grind

theorem div_le_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y ≤ u / v ↔ x * v ≤ u * y :=
  ⟨cross_le_of_div_le hy hv, div_le_div_of_cross hy hv⟩

theorem div_lt_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y < u / v ↔ x * v < u * y :=
  ⟨cross_lt_of_div_lt hy hv, div_lt_div_of_cross_lt hy hv⟩

/-- A fraction with numerator between zero and
denominator lies in the unit interval: the
completeness bound. -/
theorem fraction_in_unit {a b : Rat}
    (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ b) :
    InInterval 0 1 (a / b) := by
  constructor
  · exact div_nonneg_of ha hb
  · have h' : a / b ≤ b / b :=
      div_le_div_of_cross hb hb
        (Rat.mul_le_mul_of_nonneg_right h (by grind))
    grind

/-! ## Square toolkit -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) :
    0 < x * x := by
  have h1 := sq_nonneg x
  have h2 : x * x ≠ 0 := by grind
  grind

theorem sq_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h3 := Rat.mul_le_mul_of_nonneg_left h
    (by grind : 0 ≤ b)
  grind

theorem sq_strictMono {a b : Rat} (ha : 0 ≤ a)
    (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b := by
    by_cases hb : a = 0
    · subst hb
      have hpos : 0 < b * b := sq_pos_of_ne (by grind)
      grind
    · exact Rat.mul_lt_mul_of_pos_right h (by grind)
  grind

theorem pow_two_eq (x : Rat) : x ^ 2 = x * x := by grind

/-! ## Static observable facts -/

theorem totalArea_pos {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) :
    0 < totalArea s := by
  unfold totalArea
  grind

theorem totalArea_ne_zero {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) :
    totalArea s ≠ 0 :=
  by have h := totalArea_pos hsrc hbeam; grind

/-- Dilution of a positive state lies in the unit
interval. The endpoints are never attained at positive
areas; that sharpening is a falsification main. -/
theorem dilution_in_unit {s : BeamState}
    (hsrc : 0 ≤ s.src) (hbeam : 0 < s.beam) :
    InInterval 0 1 (dilution s) := by
  unfold dilution totalArea
  apply fraction_in_unit hsrc (by grind)
  grind

theorem dilution_pos {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) :
    0 < dilution s := by
  unfold dilution
  exact div_pos_of hsrc (totalArea_pos hsrc hbeam)

theorem dilution_lt_one {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) :
    dilution s < 1 := by
  unfold dilution totalArea
  rw [Rat.div_lt_iff (by grind)]
  grind

theorem dilution_ne_zero {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) :
    dilution s ≠ 0 :=
  by have h := dilution_pos hsrc hbeam; grind

theorem dilution_ne_one {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam) :
    dilution s ≠ 1 :=
  by have h := dilution_lt_one hsrc hbeam; grind

/-- Half dilution exactly at equal areas: source area
equal to beam area is the half-attainment locus. -/
theorem dilution_eq_half_iff {s : BeamState}
    (_hsrc : 0 < s.src) (_hbeam : 0 < s.beam) :
    dilution s = 1 / 2 ↔ s.src = s.beam := by
  unfold dilution totalArea
  constructor <;> intro h <;> grind

theorem dilution_half_of_eq {a f : Rat} (ha : 0 < a) :
    dilution ⟨a, a, f⟩ = 1 / 2 := by
  unfold dilution totalArea
  grind

/-- Dilution is scale invariant: multiplying source
and beam areas by the same nonzero factor changes
nothing. One mechanism behind non-unique attainment. -/
theorem dilution_scale {k : Rat} {s : BeamState}
    (hk : k ≠ 0) :
    dilution (scaleState k s) = dilution s := by
  unfold dilution totalArea scaleState
  grind

theorem totalArea_scale (k : Rat) (s : BeamState) :
    totalArea (scaleState k s) = k * totalArea s := by
  unfold totalArea scaleState
  grind

theorem margin_scale (c k : Rat) (s : BeamState) :
    margin c (scaleState k s) = k * margin c s := by
  unfold margin totalArea scaleState
  grind

theorem crossDrift_scale (k : Rat) (p : BeamParams)
    (s : BeamState) :
    crossDrift (scaleParams k p) (scaleState k s) =
      k * k * crossDrift p s := by
  unfold crossDrift scaleParams scaleState
  grind

/-- Dilution is monotone in source area at fixed beam:
a larger source is diluted less. -/
theorem dilution_mono_src {a a' b f f' : Rat}
    (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ a') :
    dilution ⟨a, b, f⟩ ≤ dilution ⟨a', b, f'⟩ := by
  unfold dilution totalArea
  apply div_le_div_of_cross (by grind) (by grind)
  have h1 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ b)
  grind

theorem dilution_strictMono_src {a a' b f f' : Rat}
    (ha : 0 ≤ a) (hb : 0 < b) (h : a < a') :
    dilution ⟨a, b, f⟩ < dilution ⟨a', b, f'⟩ := by
  unfold dilution totalArea
  apply div_lt_div_of_cross_lt (by grind) (by grind)
  have h1 := Rat.mul_lt_mul_of_pos_right h hb
  grind

/-- Dilution is antitone in beam area at fixed source:
a larger beam dilutes more. -/
theorem dilution_antitone_beam {a b b' f f' : Rat}
    (ha : 0 < a) (hb : 0 < b) (h : b ≤ b') :
    dilution ⟨a, b', f'⟩ ≤ dilution ⟨a, b, f⟩ := by
  unfold dilution totalArea
  apply div_le_div_of_cross (by grind) (by grind)
  have h1 := Rat.mul_le_mul_of_nonneg_left h (by grind : (0 : Rat) ≤ a)
  grind

theorem dilution_strictAntitone_beam {a b b' f f' : Rat}
    (ha : 0 < a) (hb : 0 < b) (h : b < b') :
    dilution ⟨a, b', f'⟩ < dilution ⟨a, b, f⟩ := by
  unfold dilution totalArea
  apply div_lt_div_of_cross_lt (by grind) (by grind)
  have h1 := Rat.mul_lt_mul_of_pos_left h ha
  grind

/-- Dilution does not see the flux component at all:
states differing only in injected flux dilute alike.
Flux attainment and dilution attainment are therefore
independent targets, a point the Attainment module
uses. -/
theorem dilution_flux_irrel (a b f f' : Rat) :
    dilution ⟨a, b, f⟩ = dilution ⟨a, b, f'⟩ := by
  unfold dilution totalArea
  grind

/-- A positive peak is strictly dimmed by dilution at
positive areas, and a nonpositive peak is not raised:
dilution never brightens. -/
theorem dilutedPeak_lt {peak : Rat} {s : BeamState}
    (hpeak : 0 < peak) (hsrc : 0 < s.src)
    (hbeam : 0 < s.beam) :
    dilutedPeak peak s < peak := by
  unfold dilutedPeak
  have h1 := dilution_lt_one hsrc hbeam
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hpeak
  grind

theorem dilutedPeak_nonneg {peak : Rat} {s : BeamState}
    (hpeak : 0 ≤ peak) (hsrc : 0 ≤ s.src)
    (hbeam : 0 < s.beam) :
    0 ≤ dilutedPeak peak s := by
  unfold dilutedPeak
  exact Rat.mul_nonneg hpeak
    (dilution_in_unit hsrc hbeam).1

theorem dilutedPeak_le {peak : Rat} {s : BeamState}
    (hpeak : 0 ≤ peak) (hsrc : 0 ≤ s.src)
    (hbeam : 0 < s.beam) :
    dilutedPeak peak s ≤ peak := by
  unfold dilutedPeak
  have h1 := (dilution_in_unit hsrc hbeam).2
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hpeak
  grind

/-- The margin is affine in flux with slope one and
affine in total area with slope `-c`: the two handles
the driven constructions pull. -/
theorem margin_flux_add (c d : Rat) (s : BeamState) :
    margin c ⟨s.src, s.beam, s.flux + d⟩ =
      margin c s + d := by
  unfold margin totalArea
  grind

theorem margin_area_add (c d : Rat) (s : BeamState) :
    margin c ⟨s.src + d, s.beam, s.flux⟩ =
      margin c s - c * d := by
  unfold margin totalArea
  grind

theorem margin_nonneg_iff (c : Rat) (s : BeamState) :
    0 ≤ margin c s ↔ c * totalArea s ≤ s.flux := by
  unfold margin
  constructor <;> intro h <;> grind

theorem margin_pos_iff (c : Rat) (s : BeamState) :
    0 < margin c s ↔ c * totalArea s < s.flux := by
  unfold margin
  constructor <;> intro h <;> grind

theorem margin_eq_zero_iff (c : Rat) (s : BeamState) :
    margin c s = 0 ↔ s.flux = c * totalArea s := by
  unfold margin
  constructor <;> intro h <;> grind

/-- Signal-to-noise squared scales with flux squared:
doubling injected flux quadruples it, at fixed noise
and state areas. -/
theorem snrSq_flux_double (sigma : Rat) (s : BeamState) :
    snrSq sigma ⟨s.src, s.beam, 2 * s.flux⟩ =
      4 * snrSq sigma s := by
  unfold snrSq totalArea
  grind

theorem snrSq_nonneg {sigma : Rat} {s : BeamState}
    (hsigma : sigma ≠ 0) (harea : 0 < totalArea s) :
    0 ≤ snrSq sigma s := by
  unfold snrSq
  apply div_nonneg_of
  · rw [pow_two_eq]
    exact sq_nonneg _
  · have h1 : 0 < sigma ^ 2 := by
      rw [pow_two_eq]
      exact sq_pos_of_ne hsigma
    exact Rat.mul_pos h1 harea

/-- Completeness of a declared grid cell lies in the
unit interval whenever the recovered count does. -/
theorem completeness_in_unit {r n : Rat}
    (hr : 0 ≤ r) (hn : 0 < n) (h : r ≤ n) :
    InInterval 0 1 (completeness r n) := by
  unfold completeness
  exact fraction_in_unit hr hn h

/-! ## Declared-input arithmetic -/

theorem hiMass_pos : 0 < hiMass := by
  unfold hiMass
  grind

theorem stellarMassLimit_pos : 0 < stellarMassLimit := by
  unfold stellarMassLimit
  grind

theorem beams_pos :
    0 < areciboBeamArcmin ∧ 0 < fastBeamArcmin
      ∧ 0 < beamSeparationArcmin := by
  unfold areciboBeamArcmin fastBeamArcmin
    beamSeparationArcmin
  grind

theorem beam_areas_pos :
    0 < areciboBeamArea ∧ 0 < fastBeamArea
      ∧ fastBeamArea < areciboBeamArea := by
  unfold areciboBeamArea fastBeamArea fastBeamArcmin areciboBeamArcmin
  grind

/-- The declared beam area proxies are the squares of
the declared beam widths, in ratio `49 / 36`: the
Arecibo beam dilutes over an area proxy about a third
larger than the FAST beam. -/
theorem beam_area_ratio :
    areciboBeamArea = areciboBeamArcmin ^ 2
      ∧ fastBeamArea = fastBeamArcmin ^ 2
      ∧ areciboBeamArea / fastBeamArea = 49 / 36
      ∧ areciboBeamArea - fastBeamArea = 13 / 4 := by
  unfold areciboBeamArea fastBeamArea areciboBeamArcmin
    fastBeamArcmin
  grind

theorem beam_order :
    beamSeparationArcmin < fastBeamArcmin
      ∧ fastBeamArcmin < areciboBeamArcmin
      ∧ areciboBeamArcmin - fastBeamArcmin = 1 / 2 := by
  unfold beamSeparationArcmin fastBeamArcmin
    areciboBeamArcmin
  grind

theorem hi_over_stellar_limit :
    hiMass / stellarMassLimit = 40 := by
  unfold hiMass stellarMassLimit
  grind

theorem snr_threshold_sq : snrThreshold ^ 2 = 25 := by
  unfold snrThreshold
  grind

/-- The archived finite-trial recovery fraction at the stellar
mass limit falls from `5 / 6` at radius 2 kpc to
`1 / 60` at radius 4 kpc to `0` at radius 6 kpc,
for the face-on cells. This comparison uses the reported fractions at those settings. -/
theorem grid_completeness_declared :
    completeness gridRe2M5e7I0 gridTrials = 5 / 6
      ∧ completeness gridRe4M5e7I0 gridTrials = 1 / 60
      ∧ completeness gridRe6M5e7I0 gridTrials = 0
      ∧ completeness gridRe6M1e8I0 gridTrials = 23 / 60
      ∧ completeness gridRe2M5e7I0 gridTrials
          - completeness gridRe4M5e7I0 gridTrials
        = 49 / 60 := by
  unfold completeness gridRe2M5e7I0 gridRe4M5e7I0
    gridRe6M5e7I0 gridRe6M1e8I0 gridTrials
  grind

theorem declared_inputs_consistent :
    hiMass / stellarMassLimit = 40
      ∧ 0 < stellarMassLimit
      ∧ stellarMassLimit < hiMass
      ∧ beamSeparationArcmin < fastBeamArcmin
      ∧ fastBeamArcmin < areciboBeamArcmin
      ∧ areciboBeamArea / fastBeamArea = 49 / 36
      ∧ distanceMpc = 95
      ∧ hiRadiusKpc = 13
      ∧ snrThreshold = 5
      ∧ gridTrials = 60 := by
  unfold hiMass stellarMassLimit beamSeparationArcmin
    fastBeamArcmin areciboBeamArcmin areciboBeamArea
    fastBeamArea distanceMpc hiRadiusKpc snrThreshold
    gridTrials
  unfold areciboBeamArcmin fastBeamArcmin
  grind

end

end LeanPool.AgcBeamEvolution
