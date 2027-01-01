/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Stage
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Chart
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gems.Catalog
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Kit

/-! # Theater parameters, clock and ports -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Gems
open scoped NumberField

namespace Stage
variable (t : Stage) (r : Shard)

/-- Normalized entropy unit. -/
def E := t.n * Nat.card (t.RowLabel r) * t.W

/-- Price unit. -/
def Z := t.E r * t.n

theorem n_pos : 0 < (t.n : ℝ) := by cash [t.n_large]

theorem E_pos : 0 < t.E r :=
  mul_pos (mul_pos t.n_pos (Nat.cast_pos.mpr Nat.card_pos)) t.W_pos

theorem Z_pos : 0 < t.Z r := mul_pos (t.E_pos r) t.n_pos

end Stage

/-- Stage inputs plus arithmetic pressure setup with axes and clock. -/
structure Theater extends Stage where
  /-- The field of the theater, a number field Galois over `ℚ`. -/
  K : Type
  [field : Field K]
  [num : NumberField K]
  [gal : IsGalois ℚ K]
  /-- The scene of the theater. -/
  scene : Scene
  /-- The configuration costs for `scene` over `K`. -/
  C : Config.Costs scene K
  /-- The kit built on the costs `C`. -/
  kit : Kit C
  /-- The chart of `scene` with axes `Housing.Axis d`. -/
  frame : Chart scene (Housing.Axis d)
  /-- The finite set of retained finite places of `K`, with total weight bounded by `I.l`. -/
  retain : Finset (FinPlace K)
  wt_le : retain.card * wt K ≤ I.l

attribute [instance] Theater.field Theater.num Theater.gal

namespace Theater
variable (t : Theater)

/-- The clock on the retained places of the theater, with weights `wt t.K` and ports given by the
scene. -/
abbrev clock : Gems.Clock where
  V := t.retain
  wt _ := wt t.K
  hot v := ports t.scene (some v.val)

/-- The setup underlying the theater's kit. -/
abbrev P := t.kit.setup

/-- The map sending an optional clock place to the underlying optional finite place of `t.K`. -/
abbrev mode : Option t.clock.V → Option (FinPlace t.K)
  | none => none
  | some v => some v.val

/-- The identification of tests on the clock ports at `v` with tests on the scene ports at `t.mode
v`. -/
abbrev toTest {Ω : Type} : (v : Option t.clock.V) → Flow.Test (t.clock.ports v) Ω →
    Flow.Test (ports t.scene (t.mode v)) Ω
  | none => id
  | some _ => id

/-- Passage from normalized to raw depth. -/
abbrev raw (d : ℝ) := d * t.n

end Theater

end OAI.NumberTheory.EllipticRank.Gate
