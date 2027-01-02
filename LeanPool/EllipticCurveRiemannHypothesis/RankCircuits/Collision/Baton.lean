/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Mark
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Window.Cell.Tests
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Dye.Dye
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Baton permutations and twisted automorphisms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision

namespace Collision

/-- The involution of `Fin N × Bool` that flips the boolean coordinate when `b` is true. -/
def pairPerm {N : ℕ} (b : Bool) : Equiv.Perm (Fin N × Bool) :=
  Function.Involutive.toPerm (fun i => (i.1,b ^^ i.2)) (by intro i; cases b <;> simp)

/-- The internal permutation of the lane given by `pairPerm b`. -/
def baton (b : Bool) : HPerm lane := ★(pairPerm b)

/-- The reindexing of stages that flips the boolean coordinate by `b`. -/
def pass (b : Bool) : Stage.Reindex :=
  ★(fun i => (i.1,b ^^ i.2))

open Classical in
/-- Boolean that the colour `χ` is not the clear colour. -/
def active (χ : Window.Color) : Bool := decide (χ ≠ Window.clear)

/-- Predicate that the colour `χ` is either clear or the flip colour of the archive. -/
def Allowed (z : Archive) (χ : Window.Color) : Prop :=
  χ = Window.clear ∨ χ = z.E.flip

@[simp] theorem active_clear : active Window.clear = false := by simp [active]

end Collision

namespace Assembly.Cab
variable {z : Archive} (F : Cab z)

/-- The element obtained by applying `hpInf` of the mixing matrix to the rotation by the baton `b`.
-/
def batonZ (b : Bool) := hpInf F.air.mix (zRot (baton b))
/-- The hawser matrix mapped through `batonZ b`. -/
def batonMat (b : Bool) := z.hawser.map (F.batonZ b)

/-- The dye of the baton matrix for the activity of colour `χ`. -/
def ink (χ : Window.Color) : z.main.branch :=
  dye z (F.batonMat (active χ))

/-- The automorphism of `z.main.X s` obtained by piloting the ink of `χ`. -/
def twist (χ : Window.Color) (s : Slot) : (z.main.X s).Aut :=
  z.main.pilot s (F.ink χ)

@[legal] theorem legal_twist (χ) : Legal (F.twist χ) := by unfold twist; legal

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
