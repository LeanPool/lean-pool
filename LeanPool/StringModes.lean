/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# StringModes

Declared model only. String theory is NOT derived, the
wave-current picture is NOT derived from a substrate action, and
no measured value is used. Claims only what Lean proves.

This project formalizes the mode arithmetic of Joe Bolle's
string paper (Zenodo DOI 10.5281/zenodo.24525944, CC BY;
background main paper DOI 10.5281/zenodo.24525538, CC BY; both
distinct from this Apache-2.0 Lean source by Joe Bolle and Kai).
Declared inputs in scaled units: loop length `L`, wave speed
`c`, angular factor `w`, action unit `h`, density `rho`, and
comparison slope `s`. Phononic modes obey `omega_n = w c n / L`:
constant spacing equal to the gap, ratio `omega_n / omega_1 = n`,
mass proportional to `n`, mass-squared proportional to `n^2`,
no massless mode and no tachyon on a finite loop. The declared
string comparison law `M^2 = s (N - 1)` cannot agree with the
phononic mass-squared law at three consecutive levels. Declared
effective tension `T = rho c^2` has relative change exactly
equal to relative density change, with the paper's 5% band and
1% constancy falsification band exact. The declared Bogoliubov
crossover is `d k = c`; oscillator energy is nonnegative at all
states iff frequency-squared is nonnegative, and unbounded below
on the negative side. Real enclosures separate `sqrt 2` and
`sqrt 3` comparison ratios from the phononic rational ratios.

Distinct from SigmaGeometry (PR #1593) and SectorReadout
(PR #1592): no sigma, sector mass, or stiffness ratio appears.
Greg Partin's C19 work is distinct background credit only;
nothing here is Partin's and no C19 result is restated.

Entry point: `LeanPool.StringModes.Imports`.
-/
