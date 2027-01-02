/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Trip.Cash
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Trip.Steady
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Readiness of trips -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open scoped Classical in
/-- Kit for IPC. -/
theorem ready (h : t.toTheater.House) (m) : (q.trip m).Ready where
  weights _ := rfl
  works := t.works r
  forward := t.forward r
  active := t.active r (h.atSpace r)
  y_ht := (horn t r).ht.trans (t.pump_height r)
  leak_nn := leak_nn t
  cost s := (packet_ht r (q.cast.packet s)).le
  rate s := packet_rate r (q.cast.packet s)
  issue_typed := q.issue_typed
  issue_perm := q.issue_perm
  issue_raw := q.issue_raw
  issue_live := q.issue_live
  issue_price s x d τ :=
    (q.issue_fee s x d 0 τ).mono (by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (t.leak_small.trans
        (show t.s^5 ≤ t.I.dust from by gpay t)) (abs_nonneg _))
  issue_leak s x τ := (q.issue_fee s x 0 (-1) τ).mono
    (by simp only [sub_neg_eq_add, zero_add, abs_one, one_mul]; exact le_rfl)
  absorb := q.absorb h
  cash l good len _ _ _ _ g := q.pay_lot m h l good len ⟨_,_,g⟩

end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
