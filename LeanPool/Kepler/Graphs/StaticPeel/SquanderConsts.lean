/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Kepler.Graphs.StaticPeel.SquanderConsts — Zero-import pure-`Nat` squander
  constants shared cleanly by `Tame`, `TameTight`, `TameCorrFloor`,
  `VertexStarLP`, and `S7FilterFgraph` with ZERO `PlaneGraphs` / `Graph` imports.

  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

module

@[expose] public section

namespace Kepler.Graphs

/-- `Tame.thy: squanderTarget`. -/
def squanderTarget : Nat := 15410

/-- `Tame.thy: excessTCount` (a). -/
def excessTCount : Nat := 6295

/-- `Tame.thy: squanderVertex` (b). Constant table, values copied verbatim. -/
def squanderVertex (p q : Nat) : Nat :=
  if p = 0 ∧ q = 3 then 6177
  else if p = 0 ∧ q = 4 then 9696
  else if p = 1 ∧ q = 2 then 6557
  else if p = 1 ∧ q = 3 then 6176
  else if p = 2 ∧ q = 1 then 7967
  else if p = 2 ∧ q = 2 then 4116
  else if p = 2 ∧ q = 3 then 12846
  else if p = 3 ∧ q = 1 then 3106
  else if p = 3 ∧ q = 2 then 8165
  else if p = 4 ∧ q = 0 then 3466
  else if p = 4 ∧ q = 1 then 3655
  else if p = 5 ∧ q = 0 then 395
  else if p = 5 ∧ q = 1 then 11354
  else if p = 6 ∧ q = 0 then 6854
  else if p = 7 ∧ q = 0 then 14493
  else squanderTarget

/-- `Tame.thy: squanderFace` (d). -/
def squanderFace (n : Nat) : Nat :=
  if n = 3 then 0
  else if n = 4 then 2058
  else if n = 5 then 4819
  else if n = 6 then 7120
  else squanderTarget

end Kepler.Graphs

namespace Kepler.Graphs.TameTight

open Kepler.Graphs

/-- Exact `S7` total vertex-squander lower bound table for `(t, q, r5, r6)`.
All values are floor-safe integers derived with zero new NLI (exact rational duals). -/
def squanderVertexS7 (t q r5 r6 : Nat) : Nat :=
  let r := r5 + r6
  let deg := t + q + r
  if r = 0 then squanderVertex t q
  else if deg < 3 ∨ 6 < deg then squanderTarget
  else if deg = 6 ∧ ¬(t = 5 ∧ q = 0 ∧ r = 1) then squanderTarget
  else if t = 5 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 0 then 12160
  else if t = 5 ∧ q = 0 ∧ r5 = 0 ∧ r6 = 1 then 13415
  else if t = 2 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 0 then 6553
  else if t = 2 ∧ q = 0 ∧ r5 = 0 ∧ r6 = 1 then 8854
  else if t = 3 ∧ q = 1 ∧ r5 = 1 ∧ r6 = 0 then 8963
  else if t = 3 ∧ q = 1 ∧ r5 = 0 ∧ r6 = 1 then 10284
  else if t = 2 ∧ q = 2 ∧ r5 = 1 ∧ r6 = 0 then 13466
  else if t = 2 ∧ q = 2 ∧ r5 = 0 ∧ r6 = 1 then 14787
  else if t = 2 ∧ q = 1 ∧ r5 = 2 ∧ r6 = 0 then 14392
  else if t = 2 ∧ q = 1 ∧ r5 = 1 ∧ r6 = 1 then squanderTarget
  else if t = 2 ∧ q = 1 ∧ r5 = 0 ∧ r6 = 2 then squanderTarget
  else if t = 1 ∧ q = 3 ∧ r = 1 then squanderTarget
  else if t = 4 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 0 then 5915
  else if t = 4 ∧ q = 0 ∧ r5 = 0 ∧ r6 = 1 then 7655
  else if t = 3 ∧ q = 0 ∧ r5 = 2 ∧ r6 = 0 then 11819
  else if t = 2 ∧ q = 0 ∧ r5 = 2 ∧ r6 = 0 then 9916
  else if t = 2 ∧ q = 0 ∧ r5 = 3 ∧ r6 = 0 then squanderTarget
  else if t = 3 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 1 then 12714
  else if t = 0 ∧ q = 3 ∧ r5 = 1 ∧ r6 = 0 then 11555
  else 2058 * q + 4819 * r5 + 7120 * r6

end Kepler.Graphs.TameTight
