/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: sparse legality, new trial order, adopt Armory.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Start
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Clay.Armory
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Hearth.Fuel
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Frames

/-! # Listening and active keys for trial schemas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

open Hearth

variable {E : EC.Env}

/-- The listening channels of the chart arm at each step, precomposed with the read permutation. -/
@[internal] def listenKeys (a : Schema E) (o : ReadPerm E) (r : Row) (t : ℝˢ) :
    Keys E :=
  opack fun n =>
    HChannel.pull (listener E r (chartArm a r) t (stamp n)) (opack fun p => o p)

theorem listenKeys_val (a : Schema E) (o : ReadPerm E) (r : Row) (t) (n) :
    listenKeys a o r t n =
      HChannel.pull (listener E r (chartArm a r) t (stamp n)) (opack fun p => o p) :=
  by standardize; rfl

open Classical in
/-- Letters on the inactive rows (after read permutation). -/
@[internal] def passive (o : ReadPerm E) (f : Fuel) : Packet E ⟶ᵢ Letters E :=
  ★[x:=allLetters o](fun p r => if ∃ t, f.Has r t then 0 else x p r)

open Classical in
theorem passive_val (o : ReadPerm E) (f) (p r) :
    letter E (passive o f p) r = if f.Uses r then 0 else letter E (letters (o p)) r := by
  standardize; rfl

open Classical in
/-- The listening keys of the first row and time of the fuel, joined with the last ones if multiple.
-/
@[internal] def activeKeys (a : Schema E) (o : ReadPerm E) (f : Fuel) : Keys E :=
  let k := listenKeys a o f.firstRow f.firstTime
  if f.Multiple then jointKeys k (listenKeys a o f.lastRow f.lastTime) else k

theorem active_one (a : Schema E) (o : ReadPerm E) (r t) :
    activeKeys a o (.one r t) = listenKeys a o r t := by simp [activeKeys]

theorem active_pair (a : Schema E) (o : ReadPerm E) (r t s u) :
    activeKeys a o (.pair r t s u) =
    jointKeys (listenKeys a o r t) (listenKeys a o s u) := by simp [activeKeys]

/-- Trial keys (used downstream with snapped times). Backdrop on
codon and passive letters paired with listeners on the active rows,
using data after read permutation. -/
@[internal] def trialKeys (a : Schema E) (f : Fuel) (b : Tile) (o : ReadPerm E) : Keys E :=
  jointKeys (jointKeys (beaconKeys (frame b) o) (reads (passive o f))) (activeKeys a o f)

end OAI.NumberTheory.RankCircuits.Ramp
