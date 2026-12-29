/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Mark
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Window.Cell.Tests
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Dye.Dye
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision

namespace Collision

def pairPerm {N : ℕ} (b : Bool) : Equiv.Perm (Fin N × Bool) :=
  Function.Involutive.toPerm (fun i => (i.1,b ^^ i.2)) (by intro i; cases b <;> simp)

def baton (b : Bool) : HPerm lane := ★(pairPerm b)

def pass (b : Bool) : Stage.Reindex :=
  ★(fun i => (i.1,b ^^ i.2))

open Classical in
def active (χ : Window.Color) : Bool := decide (χ ≠ Window.clear)

def Allowed (z : Archive) (χ : Window.Color) : Prop :=
  χ = Window.clear ∨ χ = z.E.flip

@[simp] theorem active_clear : active Window.clear = false := by simp [active]

end Collision

namespace Assembly.Cab
variable {z : Archive} (F : Cab z)

def batonZ (b : Bool) := hpInf F.air.mix (zRot (baton b))
def batonMat (b : Bool) := z.hawser.map (F.batonZ b)

def ink (χ : Window.Color) : z.main.branch :=
  dye z (F.batonMat (active χ))

def twist (χ : Window.Color) (s : Slot) : (z.main.X s).Aut :=
  z.main.pilot s (F.ink χ)

@[legal] theorem legal_twist (χ) : Legal (F.twist χ) := by unfold twist; legal

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
