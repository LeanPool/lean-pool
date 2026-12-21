/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.DZ.Uniqueness.Main
import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.Main
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.Holds

/-! Provider for `KPZIdentification.isDLLaw_iff_eq_dovFieldLaw` (A-K4).

* Existence: the Dauvergne–Ortmann–Virág law has the Matetski–Quastel–Remenik finite-wedge
  marginals (`Existence.Assembly.marginalFact_of_kernelConvergence`, from the Nica–Quastel–Remenik
  formula for Brownian last-passage percolation and its kernel limit).
* Uniqueness: Dauvergne–Zhang (`DZ.isDLLaw_iff_eq_dovFieldLaw_of_marginalFact`). -/

public section

open MeasureTheory

namespace KPZIdentification.Provider

open KPZDirectedLandscape PathLaws.DL.Draft

theorem isDLLaw_iff_eq_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (hP : IsDirectedLandscapeLaw P) (μ : FieldLaw) : IsDLLaw μ ↔ μ = dovFieldLaw P :=
  DZ.isDLLaw_iff_eq_dovFieldLaw_of_marginalFact P hP
    (Existence.Assembly.marginalFact_of_kernelConvergence
      RBM.KernelLimit.nqrRbmKernelConvergence_holds P hP) μ

end KPZIdentification.Provider

end
