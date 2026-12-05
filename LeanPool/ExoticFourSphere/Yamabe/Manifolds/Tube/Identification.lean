/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Set-theoretic tubes and gluings

Embedding data and exact matching conditions without smoothness.
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
open Set

namespace Yamabe.Manifolds

/-- Which half of the interval? -/
inductive Side where
  | neg | pos | both
deriving DecidableEq

/-- Interval of radius `r`, one- or two-sided. -/
def Side.span : Side → ℝ → Set ℝ
  | neg, r => Ioc (-r) 0
  | pos, r => Ico 0 r
  | both, r => Ioo (-r) r

/-- A one- or two-sided tube in `X` about `Y` at time 0.
Maps are total with laws on `dom` or `range`. -/
structure Tube (X Y : Type*) where
  /-- Side of `Tube`, of type `Side`. -/
  side : Side
  /-- Width of `Tube`, of type `ℝ`. -/
  width : ℝ
  width_pos : 0 < width
  /-- Embedding of `Tube`, of type `ℝ × Y → X`. -/
  embedding : ℝ × Y → X
  /-- Inverse of `Tube`, of type `X → ℝ × Y`. -/
  inv : X → ℝ × Y
  left_inv : LeftInvOn inv embedding (side.span width ×ˢ univ)

namespace Tube

variable {X Y : Type*}

/-- The time interval. -/
def span (t : Tube X Y) := t.side.span t.width

/-- Valid coordinates. -/
def domain (t : Tube X Y) : Set (ℝ × Y) := t.span ×ˢ univ

instance : CoeFun (Tube X Y) (fun _ => ℝ × Y → X) := ⟨embedding⟩

/-- Image of valid coordinates. -/
def range (t : Tube X Y) := t.embedding '' t.domain

/-- Time-zero section. -/
def centralSlice (t : Tube X Y) (y : Y) := t.embedding (0, y)

/-- Seam hypersurface. -/
def seam (t : Tube X Y) := Set.range t.centralSlice

end Tube

/-- Gluing two tubes, left and right. Set-theoretic pushout. -/
structure Glue (A B X Y : Type*) where
  /-- Left tube of `Glue`, of type `Tube A Y`. -/
  leftTube : Tube A Y
  /-- Right tube of `Glue`, of type `Tube B Y`. -/
  rightTube : Tube B Y
  /-- Tube of `Glue`, of type `Tube X Y`. -/
  tube : Tube X Y
  leftTube_side : leftTube.side = .neg
  rightTube_side : rightTube.side = .pos
  tube_side : tube.side = .both
  leftTube_width : leftTube.width = tube.width
  rightTube_width : rightTube.width = tube.width
  /-- Left of `Glue`, of type `A → X`. -/
  left : A → X
  /-- Right of `Glue`, of type `B → X`. -/
  right : B → X
  /-- Left inv of `Glue`, of type `X → A`. -/
  leftInv : X → A
  /-- Right inv of `Glue`, of type `X → B`. -/
  rightInv : X → B
  left_inv : Function.LeftInverse leftInv left
  right_inv : Function.LeftInverse rightInv right
  cover : range left ∪ range right = univ
  inter : range left ∩ range right = tube.seam
  left_eq : EqOn (left ∘ leftTube.embedding) tube.embedding leftTube.domain
  right_eq : EqOn (right ∘ rightTube.embedding) tube.embedding rightTube.domain

end Yamabe.Manifolds

end

end

end ExoticFourSphere
