/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# AgcDarkGalaxy

Candidate only, not a confirmed dark galaxy. Claims only
what Lean proves.

Archival faint-counterpart identifiability for AGC 322753,
the dark-galaxy candidate of Monaci, Forbes, Couch, and
Brodie, MNRAS 552(4), stag1874 (2026),
DOI 10.1093/mnras/stag1874: about `2 * 10 ^ 9` solar masses
of HI, almost no stars to the declared limits, about
310 million light-years away, no optical excess at the
ALFALFA/FASHI beam intersection in DESI Legacy DR10
archival imaging, and injection-recovery completeness with
strong effective-radius dependence. Surface-brightness
scaling, detection-threshold characterisation,
non-identifiability from surface brightness alone,
injection-recovery completeness bounds on declared grids,
beam dilution and geometry, HI-to-stellar lower bounds
conditional on declared limits, and falsification and
follow-up decision thresholds, with an interferometric
pinpoint before deep optical imaging as the strongest
supported follow-up ordering. Every observational number is
a declared input cited to the source paper or to the
2026-12-26 archival reanalysis; no counterpart, absence,
classification, or observation is proved.

Entry point: `LeanPool.AgcDarkGalaxy.Imports`.
-/
