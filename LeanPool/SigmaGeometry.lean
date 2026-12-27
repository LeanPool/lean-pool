/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SigmaGeometry.Basic
public import LeanPool.SigmaGeometry.Carbon
public import LeanPool.SigmaGeometry.Geometry
public import LeanPool.SigmaGeometry.Healing
public import LeanPool.SigmaGeometry.Normalization
public import LeanPool.SigmaGeometry.Obstruction

/-!
# SigmaGeometry

Candidate model only. Sigma is NOT derived. Claims only what Lean
proves.

Declared candidate healing-length squared `6 / 19`, exactly `19 / 2`
above the tangent ratio `12 / 361`; the 19-site shell count gives
face count fraction `6 / 19`, while action weights give weighted
face share `1 / 2`, and weighted share equals count share exactly
at mean class weight, so site-count normalization is the single
un-derived step. The sector healing ratio never exceeds `12 / 361`
at any density. Real healing-length enclosures:
`sqrt (6 / 19)` in `(5619 / 10000, 5620 / 10000)` and
`sqrt (12 / 361)` in `(1823 / 10000, 1824 / 10000)`; conditional
carbon spacing `(20975 / 10000) ^ (1 / 3 : ℝ)` in
`(128 / 100, 129 / 100)`. Sigma readout is conditional on the
healing-length identification and declared coefficient; signed
reflection `rSharp z = 3 / 100` holds exactly at `z = 103 / 97`
for every signed `z`.

This entry module publicly imports the core modules. The Lean code
is original work by Joe Bolle and Kai under Apache-2.0. Background
records are distinct: the Zenodo main paper
(doi:10.5281/zenodo.24525538) is CC BY 4.0 and is not the code
license, and Greg D. Partin's C19 / c19-core work is MIT-licensed,
credited as background only, not coauthorship; no C19 code is
imported or copied.
-/
