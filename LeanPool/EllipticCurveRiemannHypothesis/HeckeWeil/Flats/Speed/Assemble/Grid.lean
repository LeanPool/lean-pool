/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Cell
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Advance

/-!
# Contract of a spliced grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {c : Scale}

namespace Stage
variable (s : Stage c)

open scoped Classical in
@[oom_inline] abbrev Descriptor := s.Pos → s.CellScore
open scoped Classical in
@[oom_inline] abbrev GridInput (r : Rep s.src) := s.Pos → Frame s.src r.key
open scoped Classical in
@[oom_inline] abbrev GridWire := s.Pos × s.Wire

open scoped Classical in
@[oom_hint] def gridMass := 2 ^ ⌜60⌝ * s.cells * s.src.mass
open scoped Classical in
@[oom_hint] def gridCost := 2 ^ ⌜60⌝ * s.cells * s.src.cost
open scoped Classical in
@[oom_hint] def gridBase :=
  (2 * c.k * (s.cells * s.src.B)) * s.L +
    512 * radixExtra * (s.cells * s.src.volume)

open scoped Classical in
def terminal (t : Tip c.k) : Point c.k := (s.L : ℝ) • pole t

open scoped Classical in
def farView (π : c.Partition) : View (Point c.k) (c.Tick → c.Socket) :=
  (c.socketView π).map (fun y => (s.L : ℝ) • y)

end Stage

open scoped Classical in
/-- Grid substitution. Returns product of block values; no catalysts needed.
Price quote uses commands for these blocks: given these and fixing settings,
we price a coefficient as a function of socket inputs present at far terminals. -/
structure Spliced (π : c.Partition) (s : Stage c) (r : Rep s.src) where
  coeff : s.Descriptor → s.GridInput r → ℚ
  contract (y) : Contract c s.gridMass aggregate (fun d => coeff d y)
    (∏ a, r.block (y a))
  price (d) (cmd : s.Pos → Command s.src r.key) (z) : Paid (s.farView π)
    (fun x => coeff d (fun a => (cmd a).frame (populate z x)))
    (s.gridBase + fee c s.dst.hop (aggregate d))

  bank : Bank
  small : width bank.α ≤ s.gridMass
  run : s.Descriptor × s.GridInput r × bank.α → Finish s.focus.b s.focus.w s.GridWire
  gates : Gates run s.gridCost
  spec (d y) : coeff d y = ∑ u, weight (run (d, y, u))
  visited (d y u) : weight (run (d, y, u)) ≠ 0 →
    visits (run (d, y, u)) ≤ (aggregate d).room.val

open scoped Classical in
attribute [oom_hint] Spliced.small
open scoped Classical in
attribute [wire_rule] Spliced.gates

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
