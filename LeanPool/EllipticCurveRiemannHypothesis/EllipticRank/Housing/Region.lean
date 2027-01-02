/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Sector

/-! # Sectors of cells and bricks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Wind

open scoped Classical in
/-- A sector whose cone is the set defined by `P` if one exists, and an arbitrary sector otherwise.
-/
def zoneOf {ι : Type} [Fintype ι] (P : Mom ι → Prop) : Sector ι :=
  if h : ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔ P p then h.choose
  else Classical.ofNonempty

open scoped Classical in
/-- The sector of the cell cone of `x` at parameter `t`. -/
def cellSector (e : Env) (x : Cell e.d) (t : ℝ := 0) : Sector (Axis e.d) :=
  zoneOf (fun p => CellCone e x p t)

open scoped Classical in
/-- The sector of the brick cone of `b`. -/
def brickSector (e : Env) (b : Brick e.d) : Sector (Axis e.d) :=
  zoneOf (BrickCone e b)

end OAI.NumberTheory.EllipticRank.Housing
