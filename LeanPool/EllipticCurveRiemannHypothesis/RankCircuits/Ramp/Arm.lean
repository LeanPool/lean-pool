/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Beacon

/-! # Row coordinates, shadows and listening channels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

/-- The internal product of two copies of the integers modulo `n`. -/
abbrev Pair (n : ℕˢ) := HZMod n ×ᵢ HZMod n

/-- The larger absolute value of the two centered coordinates of a pair. -/
@[internal] def radius {n : ℕˢ} (z : Pair n) : ℝˢ :=
  max |center (ifst z)| |center (isnd z)|

variable (E : EC.Env)

/-- Pairs of residues modulo the side length of level `i`. -/
abbrev Room (i : Level) := Pair (sideN E i)

/-- Choice of coordinates on a row grid. -/
@[internal] def Arm (i : Level) : Obj :=
  ★[A:=Letter E i,P:=Room E i](A ≃+ P)

/-- The room coordinate that the arm `a` assigns to a letter. -/
@[internal] def coord {E} {i : Level} (a : Arm E i) (x : Letter E i) :
    Room E i := ★(a x)

variable (r : Row)

/-- The noise standard deviation `hexp ((5*W + s + noiseCut - hlog (rowPrice E r t)) / 2)`. -/
@[internal] def rowSD (t s : ℝˢ) : ℝˢ :=
  hexp ((5*W+s+noiseCut - hlog (rowPrice E r t)) / 2)

@[trop_trigger rowSD] theorem rowSD_pos (t s : ℝˢ) :
    0 < rowSD E r t s := Log.pos _

theorem log_rowSD (t s : ℝˢ) :
    hlog (rowSD E r t s) =
      (5*W+s+noiseCut - hlog (rowPrice E r t)) / 2 := Log.exp _

theorem rowSD_trial (t s : ℝˢ) :
    hlog (rowSD E r t s) =
      hlog (side E (rowLevel r)) - (trialP E r t - s) / 2 := by
  rw [log_rowSD,price_log,height_cast,bitMass,log_side,trialP]
  ring

theorem rowSD_window {t s : ℝˢ} (tame : |t| ≤ clockCap)
    (lo : -W ≤ s) (hi : s ≤ 2 * W) :
    expJ 5 ≤ rowSD E r t s ∧
    rowSD E r t s * expJ 5 ≤ side E (rowLevel r) := by
  constructor
  · rw [← Log.le (by trop) (by trop),log_expJ,log_rowSD]
    change J^6 ≤ _
    trop [price_small E r tame]
  · rw [← Log.le (by trop) (by trop),Log.mul (by trop) (by trop),
      log_expJ,rowSD_trial,trialP]
    simp only [Nat.reduceAdd]
    trop [visible_log E r tame]

theorem rowSD_buffer (t s : ℝˢ) :
    rowSD E r t s ^ 2 * rowPrice E r t = markSD s ^ 2 * expU 9 := by
  have p := rowPrice_pos E r t
  have a : 0 < rowSD E r t s ^ 2 * rowPrice E r t := by trop
  have b : 0 < markSD s ^ 2 * expU 9 := by trop
  have e : hlog (rowSD E r t s ^ 2 * rowPrice E r t)
      = hlog (markSD s ^ 2 * expU 9) := by
    rw [Log.mul (by trop) p, Log.mul (by trop) (by trop),Log.sq,Log.sq,
      log_expU,log_rowSD,log_markSD]
    change _ = _ + noiseCut
    ring
  exact le_antisymm ((Log.le a b).mp e.le) ((Log.le b a).mp e.ge)

variable (a : Arm E (rowLevel r))

/-- The room coordinate of the row-`r` letter of a packet. -/
@[internal] def glimpse (x : Packet E) : Room E (rowLevel r) :=
  coord a (letter E (letters x) r)

/-- The difference of `y` and the room coordinate of the packet. -/
@[internal] def shadow (x : Packet E) (y : Room E (rowLevel r)) : Room E (rowLevel r) :=
  ★[w:=glimpse E r a x](y - w)

/-- The sum of the squared centered coordinates of a pair, each divided by `σ`. -/
@[internal] def pairCost {n : ℕˢ} (σ : ℝˢ) (z : Pair n) : ℝˢ :=
  (center (ifst z) / σ)^2 + (center (isnd z) / σ)^2

/-- The quadratic cost of the shadow of `y` at standard deviation `rowSD`. -/
@[internal] def rowCost (t s : ℝˢ) (x : Packet E) (y : Room E (rowLevel r)) : ℝˢ :=
  pairCost (rowSD E r t s) (shadow E r a x y)

/-- The Gibbs channel on rooms with costs `rowCost`, indexed by packets. -/
@[internal] def listener (t s : ℝˢ) : HChannel (Packet E) :=
  hot (opack fun x => opack (rowCost E r a t s x))

theorem rowCost_nn (t s : ℝˢ) (x : Packet E) (y : Room E (rowLevel r)) :
    0 ≤ rowCost E r a t s x y := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rowCost_zero (t s : ℝˢ) (x : Packet E) :
    rowCost E r a t s x (glimpse E r a x) = 0 := by
  standardize; simp [torLift,ZMod.valMinAbs_zero]

end OAI.NumberTheory.RankCircuits.Ramp
