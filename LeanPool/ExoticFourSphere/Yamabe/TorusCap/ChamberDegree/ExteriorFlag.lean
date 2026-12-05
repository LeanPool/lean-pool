/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.ChamberDegree.ExteriorBasic
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.ChamberDegree.RowFlagConditions

/-!
# Chamber Degree: Exterior Flag
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

open Set Filter Topology
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole Yamabe.TorusCap.Chambers

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData

variable (e : ExteriorData)

/-- The flag sol subset of `e.i.Configurations`. -/
def flagSol (c : Chamber) (t : TorusAngles) : Set e.i.Configurations :=
  {x | x ∈ e.U t ∧ e.i.equationWithTrace (flagRow c t) x = 0}

/-- Relative (absolute) count with a flag row, defined if index zero and orientable.
Used for t in the closed chamber (thus including singular labels). -/
def flagDegree (c : Chamber) (t : TorusAngles) : Option ℕ :=
  e.i.deg? (flagBoundaryTarget c t) (flagRow c t) (e.flagSol c t)

end Yamabe.TorusCap.ChamberDegree.ExteriorData

end

end

end ExoticFourSphere
