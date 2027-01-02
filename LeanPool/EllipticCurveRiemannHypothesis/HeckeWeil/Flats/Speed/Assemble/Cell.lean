/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Contract
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Representation

/-!
# After substituting the catalyst boxes: cell specification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

namespace Stage
variable {c : Scale} (s : Stage c)

/-! Catalyst inputs for this cell: regrouped by bundles (of B bits).
This is the shape useful in splicing with rail inputs. -/

open scoped Classical in
/-- Positions for B bits (time in block, page within tip, slot within page,
bit within chunk) -/
@[oom_inline] abbrev Mark :=
  s.src.Time × Fin (c.P / c.q / c.T) × Fin c.T × Fin c.q

open scoped Classical in
/-- A Boolean assignment to the marks. -/
@[oom_inline] abbrev Bundle := s.Mark → Bool
open scoped Classical in
/-- A bundle for every tip and every index below `s.Q`. -/
@[oom_inline] abbrev Ports := Tip c.k → Fin s.Q → s.Bundle

open scoped Classical in
/-- The input of a cell: a frame for the representative's key together with the port contents. -/
@[oom_inline] abbrev CellInput (r : Rep s.src) := Frame s.src r.key × s.Ports

open scoped Classical in
/-- Original frame input at zero; catalyst bits on contact points -/
def cellView (r : Rep s.src) : View (Point c.k) (s.CellInput r) :=
  (View.atom 0 _).prod (s.layout.portView _)

/-! Scores, budgets, quotation -/

open scoped Classical in
/-- The number of slots times the box score of the focus. -/
@[oom_inline] abbrev cellM := Nat.card s.Slot * boxScore s.focus
open scoped Classical in
/-- The number of slots times `slots c`. -/
@[oom_inline] abbrev cellP := Nat.card s.Slot * slots c

open scoped Classical in
/-- Scores with parameters `cellM` and `cellP`. -/
@[oom_inline] abbrev CellScore := Score s.cellM s.cellP

open scoped Classical in
/-- The mass bound of a cell, `2 ^ 40` times the source mass. -/
@[oom_hint] def cellMass := 2 ^ 40 * s.src.mass
open scoped Classical in
/-- The cost bound of a cell, `2 ^ 40` times the source cost. -/
@[oom_hint] def cellCost := 2 ^ 40 * s.src.cost

open scoped Classical in
/-- The base cost of a cell, in terms of the layout size, `Q`, the source `B` and the source volume.
-/
@[oom_hint] def cellBase :=
  2 * s.layout.M * c.k * (s.Q * s.src.B) + 256 * (radixExtra * s.src.volume)

end Stage

open scoped Classical in
/-- Substitution within a cell. Expands block value times catalyst identity.
As in `Box`: per-score quotation and implementation by guess-and-check
with destination-level queries; visits within room on contributing guesses. -/
structure Cell {c : Scale} (s : Stage c) (r : Rep s.src) where
  /-- The rational coefficient for each score and input of the cell. -/
  coeff : s.CellScore → s.CellInput r → ℚ
  contract (x) : Contract c s.cellMass id (fun k => coeff k x)
    (r.block x.1 * returnRail x.2)
  price (k) : Paid (s.cellView r) (coeff k) (s.cellBase + fee c s.dst.hop k)

  /-- The bank of guesses, whose width is at most the cell mass. -/
  bank : Bank
  small : width bank.α ≤ s.cellMass
  /-- The program computing, for each score, input and guess, a finishing configuration. -/
  run : s.CellScore × s.CellInput r × bank.α → Finish s.focus.b s.focus.w s.Wire
  gates : Gates run s.cellCost
  spec (k x) : coeff k x = ∑ u, weight (run (k, x, u))
  visited (k x u) : weight (run (k, x, u)) ≠ 0 → visits (run (k, x, u)) ≤ k.room.val

open scoped Classical in
attribute [oom_hint] Cell.small
open scoped Classical in
attribute [wire_rule] Cell.gates

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
