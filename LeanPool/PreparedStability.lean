/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# PreparedStability

Original Lean formalization by Joe Bolle with Kai, released
under Apache-2.0 as in the file headers. Candidate model
only. Claims only what Lean proves.

Prepared-background stability of the declared compensated
C19 density model `S = S0`, `p = S0 - y`: exact two-site
splitting identity, `compFpp y > 0` for `y <= 177` and for
`y >= 545`, `compFpp y < 0` on `178 <= y <= 544`, finite
chains, interface ramps, transfer dynamics, Hessian
thresholds, phase-separation critical coupling, and the
common-frequency aligned rotating ansatz obstruction
(any root of `c19w y = y` lies in `(690, 691)` and is
unique; existence over `Rat` is not claimed).

Coupling normalization is aligned throughout: one bond
costs `(kappa / 2) * (b - a)^2`, so a split pair
`y + d, y - d` carries `2 * kappa * d^2`, matching the
merged DensityGradient (PR #1587) chain energy. This
project is distinct from DensityGradient: that project
carries sector masses and the splitting boundary as one
result; this project is the stability theory itself
(chains, ramps, dynamics, Hessian, phase separation,
aligned-ansatz obstruction). Full C19 dynamical stability,
prepared-background existence, and any measured tie are
not proved.

Background record: Joseph Bolle, "Density-Gradient and
Bounce Gate Tests, Planet Y and AGC 322753 Stress Tests",
Zenodo DOI 10.5281/zenodo.25661461, CC BY 4.0. That
background license is distinct from this Apache-2.0 Lean
source. The C19 local potential/action is Greg D. Partin's
work, credited distinctly in the project card and
`formalization.yaml`; Partin is not a coauthor of this
project.

Entry point: `LeanPool.PreparedStability.Imports`.
-/
