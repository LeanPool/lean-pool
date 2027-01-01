/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Virgin
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Thrust
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Move.Free
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Machine

/-! # Correctness of the move machine -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open IPC

variable (t : Theater) (r : Shard)

open scoped Classical in
/-- Translation machine for IPC. -/
def machine : Machine (t.lab r) (t.g r) where
  Typed := t.Tune
  dummy := t.spring
  F := t.Oil r
  fuel := t.refinery r
  delay := t.v⁻¹
  T := t.pass

open scoped Classical in
theorem works : (t.machine r).Works where
  typed_pi := Tune.pi
  typed_map h e := Tune.map h e
  capacity _ _ h _ _ j τ := (Tune.cheap h).climb τ j
  dummy_rate a := (t.spring_open a).rate
  dummy_ht a := by
    change (t.lab r).ht (t.spring a) = 0
    rw [Env.ht,(t.spring_open a).height,zero_div]
  dummy_typed a := t.spring_tune a
  fuel_ht := t.refinery_height r
  translate _ _ _ := Tune.pass _
  symmetry π _ _ _ _ := pass_perm _ π
  known _ _ _ h _ := pass_live _ h (.le Test.fst_le) (.le Test.snd_le)
  linearity w _ _ _ h e d _ := may fun R _ => (Realm.has_tap d).mpr (pass_map w h e R _)

open scoped Classical in
theorem forward (a) (h : a.vol ≤ t.I.H) :
    (t.machine r).Forward a t.I.dust := by
  intro w f tune d b τ
  refine (pass_fee w tune d b τ).mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  gpay t [h]

open scoped Classical in
theorem active (s : Spirit (t.space r)) (a) (h : a.vol ≤ t.I.H) :
    (t.machine r).Active a (t.I.fee a.vol) := by
  intro w z ne
  change t.Motor r at w
  change (t.lab r).Seat (t.spring a) at z
  have small : a.vol ≤ t.I.H ^ 2 := h.trans (by cash [t.H_large])
  have i := pass_high w s small (t.spring_tune a z) (z.good 0) .refl (by simpa)
  rw [H_self,(t.spring_open a).rate,start_enlarge,Finset.union_comm,Finset.singleton_union] at i
  refine i.trans (add_le_add le_rfl ?_)
  gpay t [a.vol_nonneg]

end Theater
end OAI.NumberTheory.EllipticRank.Gate
