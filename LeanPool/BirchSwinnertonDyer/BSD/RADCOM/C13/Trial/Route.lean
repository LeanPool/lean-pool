/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.BankTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Bank.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial.Numeric

/-!
# A trial at fixed target widths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section
/-- The bundled input of a trial: towers, ambient categories, good set, rotation, mixed system and
fixed target data. -/
structure Route where
  /-- The tower of the route. -/
  T : Tower
  [laws : T.Laws]
  [levels : T.Levels]
  /-- The bridge structure on the tower `T`. -/
  [bridge : T.Bridge]
  /-- The first coefficient system of the route. -/
  W : Coh
  /-- The second coefficient system, the target of the strong map `i`. -/
  D : Coh
  /-- The coordinate structure on `W`. -/
  [cw : W.Coords]
  /-- The coordinate structure on `D`. -/
  [cd : D.Coords]
  [tw' : W.TorComplete]
  [td : D.TorComplete]
  [sw : W.Scaled]
  [sd : D.Scaled]
  /-- The good set of primes. -/
  Ps : GoodSet
  [rw' : W.RRegular Ps]
  [rd : D.RRegular Ps]
  /-- The quaternion group parameter of the route. -/
  G : QGroup
  /-- The strong map from `W` to `D`. -/
  i : W.Strong D
  [ci : i.Coords]
  /-- The tests for the tower into `W.N`. -/
  Q : Tests T W.N
  /-- The rotation over the base of `W` evaluated at `Ps`. -/
  R : Rotation (W.evalBase Ps) G
  /-- The real constant `K` of the fixed target data. -/
  K : ℝ
  /-- The number of components of the mixed system. -/
  n : ℕ
  /-- The mixed system from `T` to `D` with `n` components. -/
  M : Mix T D n
  [core : M.Core]
  [energy : M.Energy]
  [transfer : M.Transfer]
  /-- The chosen component index of the mix. -/
  j : Fin n
  /-- The output of the renewal step. -/
  o : Renew.Output W D Ps G T
  /-- The number of posts. -/
  d : ℕ
  /-- The phase data into `W`. -/
  v : PhaseV T W Ps G
  /-- The vertical system from `T` to `D`. -/
  V : Vertical T D
  /-- The tests for the tower into `D.N`. -/
  Q' : Tests T D.N
  /-- The phase data into `D`. -/
  s : PhaseV T D Ps G
  /-- The post chosen for each of the `d` indices. -/
  p : Fin d → Post n
  /-- The packet rank filtration on `D` for the curve of the tower. -/
  q : PacketRF D Ps T.E
  /-- The positive rational width `w`. -/
  w : ℚ
  /-- The positive rational width `A`. -/
  A : ℚ
  /-- The rational number attached to each of the `d` indices. -/
  t : Fin d → ℚ
  /-- The rank-filtration family with packet sequence on `D`. -/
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
/-- The loom built from the route's bank, mixed system, `p`, `t` and `A`. -/
abbrev aim := r.b.loom r.M r.p r.t r.A
/-- The vertical base determined by `r.v` and `r.o`. -/
abbrev base := Vertical.base r.v r.o

end Route
end

/-- Proposition class: the route's loom satisfies its law for the shape of `p, w, A` and each
offset. -/
class Geometry : Prop where
  law (r : Route) (τ) : r.aim.Law r.Ps (shape r.p r.w r.A) (offset r.p τ)

/-- Proposition class: every route satisfies `Freight` between its base and loom at widths `w`, `A`.
-/
class Shipping : Prop where
  freight (r : Route) : Freight r.p r.q r.base r.aim r.w r.A

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
