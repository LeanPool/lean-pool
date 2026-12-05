/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.CapChart
public import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.TorusBoundary

/-!
Matching the surgery-stage gluing data with adapted corner coordinates.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling

open Manifolds TorusCap

/-- The chart compatibility with `cornerChart`, `right`, `tube`. -/
structure ChartCompatibility (s : PairedFillings) (c : AmbientCapPoint → s.filling .old)
  : Prop where
  cornerChart : CornerChart 10 c
  right : (s.glue .old).right = c ∘ DiskBundle.val
  tube : (s.glue .old).tube.embedding =
    fun v => c (DiskBundle.markedPolar .old (1 - v.1, v.2))

end Yamabe.Surgery.Drilling

end

end ExoticFourSphere
