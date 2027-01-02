/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.LatticeDefs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.CAT.Basic

/-! # Definitions of the metric lattice geometries -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval
export OAI.NumberTheory.Transcendence.Schanuel.CAT (chord)

/-- Norm in a pointed metric space. -/
def size {X : Type*} [Dist X] [Zero X] (x : X) : ℝ := dist x 0

/-- Polarization. -/
def pair {X : Type*} [Dist X] [Zero X] (x y : X) : ℝ :=
  (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2

/-- Complete pointed CAT(0) space. -/
class Cat (X : Type*) extends MetricSpace X, Zero X where
  comparison : Space X
  complete : CompleteSpace X

attribute [instance] Cat.comparison Cat.complete

/-- The midpoint of the chord from `x` to `y`. -/
def halfChord {X : Type*} [MetricSpace X] [Space X] (x y : X) : X :=
  chord x y ⟨1 / 2, by constructor <;> norm_num⟩

/-- A type with a real-parameter family of dilation maps `dil`. -/
class Dil (X : Type*) where
  /-- The dilation of a point of `X` by a real parameter. -/
  dil : ℝ → X → X
export Dil (dil)

/-- CAT(0) cone via dilations; convention always sending negative factors to 0. -/
class Cone (X : Type*) extends Cat X, Dil X where
  dil_nonpos {t} (ht : t ≤ 0) (x : X) : dil t x = 0
  dil_one (x : X) : dil 1 x = x
  dil_mul {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) : dil (t * s) x = dil t (dil s x)
  dist_dil {t} (ht : 0 ≤ t) (x y : X) : dist (dil t x) (dil t y) = t * dist x y
  dist_dil_self {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) :
    dist (dil t x) (dil s x) = |t - s| * size x

namespace Cone
export Dil (dil)
end Cone
export Cone (dil_nonpos dil_one dil_mul dist_dil dist_dil_self)

/-- Cone vector sum. Not generally associative! -/
def cadd {X : Type*} [Cone X] (x y : X) : X := dil 2 (halfChord x y)

/-- With a designated axis, possibly degenerate (zero rate). -/
class Axial (X : Type*) extends Cat X, Axis X where
  dist_sq_shift (x y : X) (s : ℝ) :
    dist (shift x s) y ^ 2 = dist x y ^ 2 + 2 * s * (len x - len y) + rate * s ^ 2
export Axial (dist_sq_shift)

/-- A space that is both a `Cone` and `Axial`. -/
class AxialCone (X : Type*) extends Cone X, Axial X

/-- An axial shift lattice in which replacing two pairs by their inf and sup does not increase the
sum of squared distances. -/
class WBT (X : Type*) extends Axial X, ShiftLat X where
  dist_sq_sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
    dist x z ^ 2 + dist y w ^ 2
export WBT (dist_sq_sort)

/-- Tight part, closure of points lying between anchors. -/
def tightSet (X : Type*) [WBT X] : Set X := closure {x | Capped x}
/-- Membership of `x` in the set `tightSet X`. -/
def Tight {X : Type*} [WBT X] (x : X) : Prop := x ∈ tightSet X

/-- Complete BT lattice. -/
class BT (X : Type*) extends WBT X where
  tight : ∀ x : X, Tight x

/-- Weak BT with cone structure. -/
class WBTCone (X : Type*) extends WBT X, AxialCone X where
  dil_mono (t : ℝ) : Monotone (dil t : X → X)
export WBTCone (dil_mono)

/-- A space carrying both a `BT` structure and a `WBTCone` structure. -/
class BTCone (X : Type*) extends BT X, WBTCone X

end OAI.NumberTheory.HeckeWeil.AR
