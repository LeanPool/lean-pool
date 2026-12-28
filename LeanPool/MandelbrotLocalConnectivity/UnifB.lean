/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RectFactC
public import LeanPool.MandelbrotLocalConnectivity.UzD

/-!
# `CoverFacts.PlaneUnif`

`planeUnif`: a plane domain that omits two points is covered by the disk. PROVED in
`MLC/UzD.lean`; the two hypotheses are proved and not used.
-/

public section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section
namespace MLC.Unif
open MLC.SCov MLC.RectF
open MLC.Harnack (differentiableOn_of_lift)

/-- **PlaneUniformization of plane domains.** -/
theorem planeUnif (_ : CovFact) (_ : PlaneUniformization) : CoverFacts.PlaneUnif := Uz.planeUnif

end MLC.Unif
