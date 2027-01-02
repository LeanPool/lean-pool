/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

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
/-- A cell score for every position. -/
@[oom_inline] abbrev Descriptor := s.Pos → s.CellScore
open scoped Classical in
/-- A frame of the source for every position. -/
@[oom_inline] abbrev GridInput (r : Rep s.src) := s.Pos → Frame s.src r.key
open scoped Classical in
/-- A position together with a wire. -/
@[oom_inline] abbrev GridWire := s.Pos × s.Wire

open scoped Classical in
/-- The mass bound of a grid, `2 ^ 60 * cells` times the source mass. -/
@[oom_hint] def gridMass := 2 ^ ⌜60⌝ * s.cells * s.src.mass
open scoped Classical in
/-- The cost bound of a grid, `2 ^ 60 * cells` times the source cost. -/
@[oom_hint] def gridCost := 2 ^ ⌜60⌝ * s.cells * s.src.cost
open scoped Classical in
/-- The base cost of a grid, in terms of the number of cells, `L`, the source `B` and the source
volume. -/
@[oom_hint] def gridBase :=
  (2 * c.k * (s.cells * s.src.B)) * s.L +
    512 * radixExtra * (s.cells * s.src.volume)

open scoped Classical in
/-- The point `L • pole t` at the end of tip `t`. -/
def terminal (t : Tip c.k) : Point c.k := (s.L : ℝ) • pole t

open scoped Classical in
/-- The socket view of `π` with its points scaled by `L`. -/
def farView (π : c.Partition) : View (Point c.k) (c.Tick → c.Socket) :=
  (c.socketView π).map (fun y => (s.L : ℝ) • y)

end Stage

open scoped Classical in
/-- Grid substitution. Returns product of block values; no catalysts needed.
Price quote uses commands for these blocks: given these and fixing settings,
we price a coefficient as a function of socket inputs present at far terminals. -/
structure Spliced (π : c.Partition) (s : Stage c) (r : Rep s.src) where
  /-- The rational coefficient for each descriptor and grid input. -/
  coeff : s.Descriptor → s.GridInput r → ℚ
  contract (y) : Contract c s.gridMass aggregate (fun d => coeff d y)
    (∏ a, r.block (y a))
  price (d) (cmd : s.Pos → Command s.src r.key) (z) : Paid (s.farView π)
    (fun x => coeff d (fun a => (cmd a).frame (populate z x)))
    (s.gridBase + fee c s.dst.hop (aggregate d))

  /-- The bank of guesses, whose width is at most the grid mass. -/
  bank : Bank
  small : width bank.α ≤ s.gridMass
  /-- The program computing, for each descriptor, input and guess, a finishing configuration. -/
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
