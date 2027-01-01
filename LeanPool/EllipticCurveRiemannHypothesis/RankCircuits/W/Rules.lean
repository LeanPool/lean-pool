/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Carry
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Quiet
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Transport
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Tag
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # World rules -/

public section

namespace OAI.NumberTheory.RankCircuits.Spectrum

namespace World

theorem worldRules (S : Scene) (p : Nat.Primes) : Rules S p where
  accepts _ _ _ _ _ := hit_accepts
  hit_mono h := Hit.lower h
  hit_free _ _ _ _ _ := hit_of_deep (W.deep_nonpos le_rfl)
  shift_hit h := Shift.carry_hit h
  shift_carries := Shift.carry
  carries_closed := carries_closure
  digit := digit_readout
  quiet_hit _ _ := QuietThrough.hit
  quiet_residue := quiet_residue_tuple
  quiet_mod := quiet_residue_Cp

end World

instance wapi_of_prism : WAPI where
  rules := World.worldRules
  tagRules _ _ := World.tagRules

end OAI.NumberTheory.RankCircuits.Spectrum
