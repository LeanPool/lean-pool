/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.Dynamics
public import LeanPool.PreparedStability.Hessian
public import LeanPool.PreparedStability.Interface
public import LeanPool.PreparedStability.Obstruction
public import LeanPool.PreparedStability.PhaseSeparation
public import LeanPool.PreparedStability.Potential

/-!
# Prepared-background stability of the C19 compensated sector: splitting boundary, finite chains, interface ramps, transfer dynamics, and phase separation

Source: url:https://github.com/malahydeal/lean-pool/tree/37e7bc56137a8fdb315840a22dc1837cf017bea9/LeanPool/PreparedStability
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PreparedStability.splitting_identity`,
  `LeanPool.PreparedStability.compFpp_pos_low`, `LeanPool.PreparedStability.splitting_stable`,
  `LeanPool.PreparedStability.two_boundaries`, `LeanPool.PreparedStability.stabConstant_minimizer`,
  `LeanPool.PreparedStability.stabRamp_coupling`,
  `LeanPool.PreparedStability.stabSmoothing_threshold_iff`,
  `LeanPool.PreparedStability.transfer_dissipates_t_mem`,
  `LeanPool.PreparedStability.relaxIter_energy_sandwich`,
  `LeanPool.PreparedStability.twoSiteQ_psd_iff`, `LeanPool.PreparedStability.chainQ_le_gershgorin`,
  `LeanPool.PreparedStability.coupledDelta_neg_iff`,
  `LeanPool.PreparedStability.two_phase_184_beats_uniform`,
  `LeanPool.PreparedStability.freqMismatch_690_bounds`,
  `LeanPool.PreparedStability.freqMismatch_691_bounds`
Tags: mathematical-physics, stability, phase-separation
MSC: 81Q05, 35P25
-/

/-!
## Compensated model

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

One bond costs `(kappa / 2) * (b - a)^2`, so a split pair
`y + d, y - d` carries `2 * kappa * d^2`. The same bond
cost in [DensityGradient][density-gradient] uses `coupling = kappa / 2`. The
chain minimizers, ramp comparison, transfer dynamics and Hessian bounds
build on the compensated potential and splitting identity shared with
DensityGradient. Full C19 dynamical stability,
prepared-background existence, and any measured tie are
not proved.

Background record: Joseph Bolle, "Density-Gradient and
Bounce Gate Tests, Planet Y and AGC 322753 Stress Tests",
Zenodo DOI 10.5281/zenodo.25661461, CC BY 4.0. That
background license is distinct from this Apache-2.0 Lean
source. The reduced on-site potential specializes
[Greg D. Partin's C19 action][action].

The full public aggregate is `LeanPool.PreparedStability.Imports`.

[action]: https://github.com/gpartin/C19Core/blob/08d4e14fc0b26857a08f631224cb58794a5abeae/C19Core/Action.lean#L35-L45
[density-gradient]: https://github.com/LeanPool/lean-pool/blob/f717ebbe69276d699750e652fbe1a0227409b696/LeanPool/DensityGradient/CoupledEnergy.lean#L112-L114
-/
