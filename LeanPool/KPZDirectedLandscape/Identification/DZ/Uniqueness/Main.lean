/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.Existence.IsDLLaw
import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Exchange
import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Identification
import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Steps
import LeanPool.KPZDirectedLandscape.Identification.DZ.Glue.Invariance
import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.BranchingEstimate
import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.Main
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStep
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.RescaleStep
import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.Step
import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.Stationarity

/-!
# A-K4 given Statement M

Dauvergne–Zhang (arXiv:2412.13032) Theorem 1.1 for the host's `IsDLLaw`, with every step proved:
the only hypothesis is `MarginalFact P` (proved in `Existence/Assembly/Main.lean`), the
Matetski–Quastel–Remenik formula for the
finite-wedge marginals of the Dauvergne–Ortmann–Virág law (Nica–Quastel–Remenik).

The steps are those of `uniqueness_of_inputs_of_steps`. Proposition 3.11 is used directly in the
form `branchingEstimate_of_stationaryHorizonInvariance`, so the bounded-density input
`AiryBrownianDensityStatement` of that skeleton is not needed.
-/

public section

open MeasureTheory

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Existence PathLaws.DL.Draft

/-- **Uniqueness given Statement M.** If the DOV law `P` has the MQR finite-wedge marginals, every
law satisfying `IsDLLaw` is `P` carried to the field space. -/
theorem eq_dovFieldLaw_of_isDLLaw_of_marginalFact
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) (μ : FieldLaw) (hμ : IsDLLaw μ) : μ = dovFieldLaw P := by
  have hSH := stationaryHorizonInvariance_of_dzStationarity
    StationaryHorizon.dzStationarityStatement_holds P hP
  have hBr := Branching.branchingEstimate_of_stationaryHorizonInvariance P hP hM hSH
  have hunit : ∀ ν : FieldLaw, IsDLLaw ν → SlabFddAgree ν (dovFieldLaw P) 0 1 zero_lt_one :=
    fun ν hν => Tilt.tiltStepStatement P hP hM ν hν (stationaryAgree_of_exchangeCoupling
      (Coupling.couplingStepStatement_holds P hP hM hSH hBr ν hν)
      (interpTailStepStatement_holds P hP hM ν hν))
  exact uniqueness_of_slabFddAgree hμ P hP (rescaleStepStatement_holds P hP hM hunit μ hμ)

/-- **A-K4 given Statement M.** -/
theorem isDLLaw_iff_eq_dovFieldLaw_of_marginalFact
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) (μ : FieldLaw) : IsDLLaw μ ↔ μ = dovFieldLaw P :=
  ⟨eq_dovFieldLaw_of_isDLLaw_of_marginalFact P hP hM μ, fun h =>
    h ▸ isDLLaw_dovFieldLaw_of_marginalFact P hP hM⟩

end KPZIdentification.DZ

end
