/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Cab
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Cold
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Stage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Parameters and spots of cab stages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable {z : Archive} (F : Cab z)

namespace Assembly.Cab

/-- Packed stage operators. -/
def board (s : Slot) : Board lane (z.main.X s) := (z.helm s).focus F.air.mix

/-- Packed turn at lane phase. -/
def turn (s : Slot) (w : Paint lane) :=
  F.torch.swing s F.air.home (icomp w (hpGet F.air.mix))

@[legal] theorem legal_board : Legal F.board := by unfold board; legal
@[legal] theorem legal_turn : Legal F.turn := by unfold turn; legal

/-- Rescale by ε⁻¹ (capped for legality). -/
def base (ε : ℝˢ) (p : HParam) (s : Slot) :=
  (F.lamp s p).scale (min (max ε⁻¹ 0) z.main.G.v)

@[legal] theorem legal_base : Legal F.base := by unfold base; legal

/-- `(F.stage ε p s).run` and `(F.stage ε p s).vote d q j ε`. -/
def stage (ε : ℝˢ) (p : HParam) (s : Slot) : Stage (z.main.X s) where
  y := F.base ε p s
  board := F.board s
  P := z.main.rampX s
  turn := F.turn s
  legalTurn := by legal

@[legal] theorem legal_stage : Legal F.stage := by unfold stage; legal

end Assembly.Cab

namespace Collision

/-- Predicate that `ε` is positive, at most one and `ε⁻¹` is a modulus on `gS`. -/
@[trop_unfold] def Eps (ε : ℝˢ) : Prop :=
  0 < ε ∧ ε ≼ 1 ∧ gS.Mod ε⁻¹

/-- Conditions that `ε` satisfies `Eps`, the parameter `p` is nonstandard-small and the slot is good
on `gS`. -/
structure Spot (ε : ℝˢ) (p : HParam) (s : Slot) : Prop where
  eps : Eps ε
  ns : NS p
  good : s.Good gS

end Collision

namespace Assembly.Cab
variable {s : Slot} {ε : ℝˢ}

theorem base_eq (he : Eps ε) (p s) :
    F.base ε p s = (F.lamp s p).scale ε⁻¹ := by
  have h : min (max ε⁻¹ 0) z.main.G.v = ε⁻¹ := by trop
  simp only [base,h]

theorem turn_scalar (s w) : F.turn s (iconst _ w) = F.glide s w := by
  have h : icomp (iconst lane w) (hpGet F.air.mix) = iconst _ w := by standardize; rfl
  rw [turn, h]; rfl

theorem run_scalar (he : Eps ε) (p s w) :
    (F.stage ε p s).run (iconst _ w) = (F.move s w p).scale ε⁻¹ := by
  change F.turn _ _ • F.base _ _ _ = _
  rw [F.turn_scalar, F.base_eq he]
  simp only [move, Flag.smul_eq, Iso.move_scale]

theorem run_zero (hs : z.main.Live s) (ε p) :
    (F.stage ε p s).run (iconst _ 0) = (F.stage ε p s).y := by
  change F.turn _ _ • (F.stage ε p s).y = _
  rw [F.turn_scalar, F.glide_zero hs, one_smul]

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
