/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.BankTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# A trial at fixed target widths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section
structure Route where
  T : Tower
  [laws : T.Laws]
  [levels : T.Levels]
  [bridge : T.Bridge]
  W : Coh
  D : Coh
  [cw : W.Coords]
  [cd : D.Coords]
  [tw' : W.TorComplete]
  [td : D.TorComplete]
  [sw : W.Scaled]
  [sd : D.Scaled]
  Ps : GoodSet
  [rw' : W.RRegular Ps]
  [rd : D.RRegular Ps]
  G : QGroup
  i : W.Strong D
  [ci : i.Coords]
  Q : Tests T W.N
  R : Rotation (W.evalBase Ps) G
  K : ℝ
  n : ℕ
  M : Mix T D n
  [core : M.Core]
  [energy : M.Energy]
  [transfer : M.Transfer]
  j : Fin n
  o : Renew.Output W D Ps G T
  d : ℕ
  v : PhaseV T W Ps G
  V : Vertical T D
  Q' : Tests T D.N
  s : PhaseV T D Ps G
  p : Fin d → Post n
  q : PacketRF D Ps T.E
  w : ℚ
  A : ℚ
  t : Fin d → ℚ
  b : Bank D T.E
  wp : 0 < w
  Ap : 0 < A
  stock : Stock i Q R K M j o (d := d) v V Q' s
  posts : PostsOK p j
  model : Model q s.q d K (Vertical.base v o) o.J
  balance (B) : Balance d B (V.pen B B.mass)
  opened : Opened q b w t V

attribute [scoped instance] Route.laws Route.levels Route.bridge Route.cw Route.cd Route.tw'
  Route.td Route.sw Route.sd Route.rw' Route.rd Route.ci Route.core Route.energy Route.transfer

namespace Route

variable (r : Route)
abbrev aim := r.b.loom r.M r.p r.t r.A
abbrev base := Vertical.base r.v r.o

end Route
end

class Geometry : Prop where
  law (r : Route) (τ) : r.aim.Law r.Ps (shape r.p r.w r.A) (offset r.p τ)

class Shipping : Prop where
  freight (r : Route) : Freight r.p r.q r.base r.aim r.w r.A

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
