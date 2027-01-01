/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Activate
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Result
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Coupon
public import LeanPool.EllipticCurveModularity.RankCircuits.Arithmetic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Carrier
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Eng.Contract
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.PassagePlus

import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Sink
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.Existence
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Calibrate
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Ballet.Finale
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Keel.Gauges
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Biscuit.Choreo
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Shield.Main
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Endgame.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Tight.Consequences

/-! # Down tests -/

namespace OAI.NumberTheory.EllipticRank.Down
open OAI.NumberTheory.RankCircuits NSA Growth Square Assembly

public theorem arithmetic
    (hp : PNT.Effective) (setup : Desk.Arranges) (activate : Activate)
    (coupons : ∀ {z : Archive} (F : Cab z), F.Coupons) :
    Arithmetic := by
  apply OAI.NumberTheory.RankCircuits.HW.arithmetic_of_window hp EC.existence
  intro E
  obtain ⟨k,k1,start⟩ := setup
  obtain ⟨p,flare⟩ := activate
  have kl : 1 ≤ std k := by standardize; linarith only [k1]
  obtain ⟨a,rfl,ak,⟨air⟩⟩ := Filing.exists_air E AdFrame.calibrates hp (std k) ⟨kl,by trop⟩
  obtain ⟨d,⟨album⟩,hist⟩ := start a ak (p a)
  let z : Archive := ⟨a,d⟩
  obtain ⟨t⟩ := flare z album air
  have : Keeps z := ⟨Shield.wear hist⟩
  let F : Cab z := ⟨t,air⟩
  have lit : F.Lit := ⟨F.pas,F.lease,Ink.gauges F F.pas F.portEnd,coupons F⟩
  have b := F.airBudget lit (Ink.choreo F F.pas F.portEnd) Ballet.performance
  exact b.tests

end OAI.NumberTheory.EllipticRank.Down
