/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: import Concert.Keys; old geometry API removed

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Concert.Keys
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Beacon

/-! # Keys, disclosures and letters under read permutations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack

/-- Internal permutations of packets. -/
abbrev ReadPerm (E : EC.Env) := HPerm (Packet E)

variable {E : EC.Env}

/-- The intent channels at each step, precomposed with the read permutation. -/
@[internal] def intentKeys (F : Shape) (o : ReadPerm E) : Keys E :=
  opack fun n => HChannel.pull (intent E F (stamp n)) ★(o.toFun)

/-- The bits disclosed at each step for the permuted packet. -/
@[internal] def disclosed (o : ReadPerm E) :
    fixed ℕ ⟶ᵢ Packet E ⟶ᵢ Bits E :=
  opack fun n => opack fun p => glow E (stamp n) (o p)

open Classical in
/-- Zero the bits in the hide set. -/
@[internal] def withheld (o : ReadPerm E) (hide : IPred Bit) :
    fixed ℕ ⟶ᵢ Packet E ⟶ᵢ Bits E :=
  ★[g := disclosed o](fun n p b => if hide b then 0 else g n p b)

/-- The joint channels of the intent keys and the disclosed bits. -/
@[internal] def beaconKeys (F : Shape) (o : ReadPerm E) : Keys E :=
  jointKeys (intentKeys F o) (sees (disclosed o))

/-- All letters of the permuted packet. -/
@[internal] def allLetters (o : ReadPerm E) : Packet E ⟶ᵢ Letters E :=
  opack fun p => letters (o p)

theorem allLetters_apply (o : ReadPerm E) (p) : allLetters o p = letters (o p) := by
  standardize; rfl

theorem disclosed_apply (o : ReadPerm E) (n p) :
    disclosed o n p = glow E (stamp n) (o p) := by standardize; rfl

theorem intentKeys_val (F : Shape) (o : ReadPerm E) (n) :
    intentKeys F o n = HChannel.pull (intent E F (stamp n)) (opack fun p => o p) := by
  standardize; rfl

section pull
open HChannel

variable {P Q B : Obj.{0}}

private theorem pullProd_eq (x y : HChannel Q) (f : P ⟶ᵢ Q) :
    pull (prod x y) f = prod (pull x f) (pull y f) := by standardize; rfl

theorem pull_delta [HFinite B] (x : Q ⟶ᵢ B) (f : P ⟶ᵢ Q) :
    pull (delta x) f = delta (opack fun p => x (f p)) := by standardize; rfl

end pull

theorem beaconKeys_val (F : Shape) (o : ReadPerm E) (n) :
    beaconKeys F o n = HChannel.pull (beacon E F (stamp n)) (opack fun p => o p) := by
  rw [beaconKeys,jointKeys_val,sees_val,intentKeys_val,beacon,pullProd_eq,pull_delta]
  have eq : disclosed o n = opack fun p => opack (glow E (stamp n)) (opack (fun p => o p) p) := by
    standardize; rfl
  rw [eq]

end OAI.NumberTheory.RankCircuits.Ramp
