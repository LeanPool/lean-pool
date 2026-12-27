/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYSpinPerihelion.Attainment
public import LeanPool.PlanetYSpinPerihelion.Basic
public import LeanPool.PlanetYSpinPerihelion.Evolution
public import LeanPool.PlanetYSpinPerihelion.Falsification
public import LeanPool.PlanetYSpinPerihelion.Obstruction

/-!
# Planet Y spin axis, rotation speed, and perihelion

Source: doi:10.5281/zenodo.25661461, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/planet-y-spin-perihelion
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.PlanetYSpinPerihelion.evolve_closed_form`, `LeanPool.PlanetYSpinPerihelion.step_invertible_phases_never_merge`, `LeanPool.PlanetYSpinPerihelion.readout_trajectory_blind`, `LeanPool.PlanetYSpinPerihelion.kepler_period_and_mean_motion_window`, `LeanPool.PlanetYSpinPerihelion.perihelion_aphelion_bounds`, `LeanPool.PlanetYSpinPerihelion.perihelion_attainment_and_example`, `LeanPool.PlanetYSpinPerihelion.perihelion_minimax_no_predictor`, `LeanPool.PlanetYSpinPerihelion.current_distance_phase_obstruction`, `LeanPool.PlanetYSpinPerihelion.vis_viva_speed_not_determined`, `LeanPool.PlanetYSpinPerihelion.spin_axis_antipodal_no_predictor`, `LeanPool.PlanetYSpinPerihelion.spin_axis_attainment_every_direction`, `LeanPool.PlanetYSpinPerihelion.spin_rate_sign_free_and_phase`, `LeanPool.PlanetYSpinPerihelion.spin_rate_error_unbounded_no_predictor`, `LeanPool.PlanetYSpinPerihelion.declared_record_candidate_only`, `LeanPool.PlanetYSpinPerihelion.falsification_criteria_disjoint_capstone`
Tags: mathematical-physics, planetary-science, discrete-dynamics, attainment, identifiability
MSC: 85A04, 62F03
-/

/-!
## Overview

Candidate only. No discovery claim. The warp is not
robust. Claims only what Lean proves. Known data
only, no added numbers: declared inputs are the
existing Planet Y record, and every other number is
derived. Unit normalizations are declared and are
unit choices, not data.

The question: what does the known warp data
constrain about Planet Y's spin axis, rotation
speed, and perihelion? The record, from Siraj,
Chyba and Tremaine (2025), arXiv:2508.14156,
doi:10.1093/mnrasl/slaf091, and the 2026-12-26
reproduction and stress test, gives a warp at
80-400 AU at 98 percent confidence and 80-200 AU
at 96 percent, none at 50-80 or 200-400 AU, a
preferred perturber window of 0.06 to 1 Earth
masses at 100 to 200 AU with inclination at least
10 degrees (outside still possible, Pluto-mass not
ruled out), and independent tiers all below the 2
sigma floor. It gives no spin axis, no spin period
or rate, no eccentricity, no perihelion bound, and
no orbital phase. The simulation example mass 0.1,
semimajor axis 130 AU, perihelion 120 AU,
inclination 10 degrees is illustrative input, not a
measurement; its derived eccentricity is 1/13.

Headline content: a specified evolution advances
orbital phase by a declared mean-motion step, spin
phase by the signed spin rate, and precesses the
spin axis, with exact closed form and invariants;
the step is invertible and phases never merge; the
generous readout trajectory (exact mass, semimajor
axis, inclination) is blind at every time to
eccentricity, perihelion, phase, spin axis, spin
rate, and spin phase. Kepler in declared normalized
units fixes period squared and mean motion from the
semimajor axis alone, bracketed over the window by
100^3 and 200^3. Perihelion lies in (0, a] and
aphelion in [a, 2a), every perihelion in (0, a] is
attained at the identical readout, and any
perihelion prediction misses an identical-readout
alternative by at least a/2. Current distance lies
between perihelion and aphelion with both endpoints
attained; vis-viva scaled speed squared is (1+e)/q
at perihelion and (1-e)/Q at aphelion, perihelion
faster, and instantaneous speed is not determined
even though mean motion is. The antipodal spin axis
shares the readout at every time and stays exactly
opposite; every axis direction is attained; signed
spin rate is free prograde or retrograde with
unbounded prediction error in both senses. No
function of the exact readout is the perihelion,
the spin axis, or the spin rate. Defensible and
killed criteria are disjoint and the declared
record supports no spin or perihelion claim.

## Fences

Steps, rotations, and normalizations are declared
model inputs and unit choices, not derived constants
and not observations; no period in years is
asserted. Perihelion attainment near zero shows the
record gives no perihelion bound; it is not a claim
that small perihelion is physically viable, since
Neptune scattering and exterior-perihelion stability
are extra physics the paper does not quantify and
this package does not model. Spin axis and rate are
entirely unconstrained, including sign, because
there is no detection and no photometry. The
classifier behind the declared tiers is SBDynT-like,
not official SBDynT, mismatch both ways; nothing
here refutes the paper. Official SBDynT plus Rubin
growth decides the warp; only detection astrometry
and photometry decide phase, perihelion, and spin.
No naming right, priority, or discovery is asserted.

Background: Joe Bolle, Planet Y stress-test record,
Zenodo DOI 10.5281/zenodo.25661461 (CC BY background
record, distinct from this Apache-2.0 Lean source),
and main paper, Zenodo DOI 10.5281/zenodo.24525538
(CC BY 4.0 background record, distinct from this
Apache-2.0 Lean source by Joe Bolle and Kai). The
wider programme's C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here,
no C19 code is imported or copied, no C19 result is
used, and no derivation from C19 is claimed.

Overlap fence. PlanetYWarp proves the static
record, PlanetYWarpEvolution proves significance
accumulation and classifier filtering, and
PlanetYOrbitRegion proves coordinate identifiability
and ring attainment. This project re-proves none of
their mains. Its object is identifiability of spin
and perihelion: axis antipode and attainment,
signed-rate freedom with unbounded error, perihelion
attainment over (0, a] with a minimax bound, and
the split between mean motion, fixed by semimajor
axis, and instantaneous speed, not fixed.
-/
