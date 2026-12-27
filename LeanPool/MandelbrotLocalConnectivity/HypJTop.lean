/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.JulExtB
public import LeanPool.MandelbrotLocalConnectivity.TopBase

/-! # The top theorem with the facts on hyperbolic Julia sets and on the rays at a vertex proved -/

public section

open Set Filter Topology Metric Complex

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim

/-- `JuliaRays` from the Riemann mapping theorem -/
lemma juliaRays (hRM : Ident.RiemannMapping) : JuliaRays := ⟨HypJ.juliaExt, HypJ.allRays hRM⟩

end MLC
