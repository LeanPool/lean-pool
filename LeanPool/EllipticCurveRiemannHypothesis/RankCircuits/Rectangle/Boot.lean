/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.QBar.Reduction
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Manifest

/-! # Identity and multiplicativity of the motor track -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

/-- Bar length in residue field. -/
abbrev Params.B (z : Params) := z.G.res z.bar

/-- Machine with reduction and pricing, acting on a lane wire.
Tracks integral matrices on that wire, in both cold and hot interpretations. -/
structure Motor (z : Params) where
  /-- Wire signature -/
  sigX : Sig z.G
  /-- Bar, weight, reductions -/
  Q : QGauge z.G hPrimes z.primes (2*z.B) sigX
  /-- Lane wire -/
  w : sigX.Wire
  /-- Integral action -/
  track : z.mat → sigX.Arr w w
  legal_track : Legal track
  track_one : track 1 = Knobs.id w
  track_mul {A A'} : z.OK A → z.OK A' → track (A*A') = (track A).comp (track A')
  track_add {A A'} : z.OK A → z.OK A' → track (A+A') = track A + track A'
  /-- Relative mass unit, to be normalized in a final station. -/
  unit : z.G.R

/-- Parameters plus a motor. -/
structure Chassis extends Params where
  /-- The motor built for the parameters of the chassis. -/
  motor : Motor toParams

namespace Chassis
variable (z : Chassis)

/-- The component `sigX` of the underlying motor. -/
abbrev sigX := z.motor.sigX
/-- The component `Q` of the underlying motor. -/
abbrev Q := z.motor.Q
/-- The component `w` of the underlying motor. -/
abbrev w := z.motor.w
/-- The track map of the underlying motor. -/
abbrev track := z.motor.track
/-- The component `unit` of the underlying motor. -/
abbrev unit := z.motor.unit

theorem track_one : z.track 1 = Knobs.id z.w := z.motor.track_one
theorem track_mul {A A'} : z.OK A → z.OK A' →
    z.track (A*A') = (z.track A).comp (z.track A') := z.motor.track_mul
theorem track_add {A A'} : z.OK A → z.OK A' →
    z.track (A+A') = z.track A + z.track A' := z.motor.track_add

@[legal] theorem legal_track : Legal z.track := z.motor.legal_track

/-- Cold. -/
abbrev C : HX z.G z.sigX := z.Q.C
/-- Hot. -/
abbrev H : HX z.G z.sigX := z.Q.H

/-- Cold weight. -/
abbrev height {A} (U : z.C.Zone A) : z.G.R := z.Q.ht U

/-- Double-bar reduction -/
abbrev red₂ (p : HPrime) {A} (U : z.C.Zone A) : z.H.Zone A :=
  z.Q.red p U

@[legal] theorem legal_height : Legal (@height z) := by unfold height; legal

@[legal] theorem legal_red₂ : Legal (@red₂ z) := by unfold red₂; legal

end Chassis
end OAI.NumberTheory.RankCircuits.Square
