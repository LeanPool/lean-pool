/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.JumpTimes
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Jump
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Simplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Reference
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Normalization
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.H
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Weight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.IntegralDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Model
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Z
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.F
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Q
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.V
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.G
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.OneLevelPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalAlong
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Horizontal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpaceMeasurable
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.PathOutput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.FreeEnergyOutput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.ScaledLogGammaLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.IsStandardBrownianOn
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.ClosedSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageEnergy
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LastPassageModel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.L
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LppVertical
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LppOutput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.LppHorizontal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RTerminalEnvironment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RModel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RAtTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RAtZero
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RH
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RZ
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RF
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RL
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RUniformError
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureLimit

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLaws
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Model -/

@[expose] public section

/-!
# Stationary O'Connell–Yor polymers on all levels

Z: arXiv:2609.18214v1, `sec:model`, `eq:reference`, `eq:shifted-reference`,
`eq:H`, `eq:Z`, `eq:Q`, `eq:top`, `eq:vertical`, `subsec:path-variables`,
`eq:BLPP-value`, `eq:BLPP-vertical`.
The printed Poisson normalization and terminal point mass are retained (ZH-E1
is not an erratum). ZH-E2 and ZH-E8 concern intermediate proof identities;
neither changes these definitions. ZH-E6 remains a proof obligation at every
terminal level; no localization or moment estimates are assumptions here.

Tail coordinates list gamma_(k+1), ..., gamma_n; gamma_k is fixed at zero.
At one jump the reference law is the imported one-level reference, transported
to its one-coordinate product space. The one-level comparison statements are
in the companion file. All partition integrals and logarithms are restricted
to the actual finite positive integral domain. Last-passage suprema likewise
have a boundedness guard, whose almost-sure validity is a theorem to prove.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open scoped ENNReal

namespace PathLaws.StationaryOCY

/-! ## The zero-temperature input used in Z `cor:BLPP-Burke`

R is arXiv:2609.02064v1, `Z_gen`, `not_zero`, `zero_sec`, `FE_blpp`,
`unif_Lp0`, and `as_zero`. The parameter alpha is R's terminal strength;
alpha = 1 is Z's stationary model. The domain below holds simultaneously
at every positive inverse temperature, so the limit uses one Brownian
environment throughout. Its almost-sure validity is a separate assertion,
not an additional estimate assumed by the Burke corollary. No r1 definition
is generalized or changed.
-/

namespace R

end R

end PathLaws.StationaryOCY
