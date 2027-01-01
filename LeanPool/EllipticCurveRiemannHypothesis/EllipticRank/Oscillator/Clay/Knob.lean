/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Clay.Budget
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Cert

/-! # Temperatures, chips and basic constants -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

open Igneous.Radio

/-- The constant `U ^ 512 / sqrt aepBatch`. -/
@[internal, trop_unfold] def alpha : ℝˢ := U ^ 512 / hsqrt (aepBatch : ℝˢ)
@[brief] theorem brief_alpha (b : Budget) : Brief b alpha := by brief

/-- The `XTR` temperature type over the button set. -/
abbrev Temp (E : EC.Env) := XTR.Temp (Button E)

variable {E : EC.Env}

/-- The zero temperature over the button set. -/
abbrev silence (E : EC.Env) := XTR.tempZero (Button E)
/-- Internal finite subsets of buttons. -/
abbrev MaskBits (E : EC.Env) := HFinset (Button E)

/-- The quantity `alpha * XTR.sigma v w` of two temperatures. -/
@[internal] def volume (v w : Temp E) := alpha * XTR.sigma v w
/-- The `volume` of a temperature against the zero temperature. -/
@[internal] def loud (v : Temp E) := volume v (silence E)

/-- The loudness of `v` is at most `Q 1220000`. -/
def Audible (v : Temp E) := loud v ≤ Q 1220000
/-- The loudness of `v` is at most `Q 977`. -/
def Soft (v : Temp E) := loud v ≤ Q 977

/-- The `XTR` indicator of a set of buttons. -/
abbrev red (s : MaskBits E) := XTR.indicator s
/-- The `XTR` indicator of a set of buttons with value `-1`. -/
abbrev blue (s : MaskBits E) := XTR.indicator s (-1)

/-- Pairs of a button set and a boolean. -/
abbrev DialKey (E : EC.Env) := MaskBits E ×ᵢ fixed Bool

/-- True for positive polarity; false for negative. -/
@[internal] def select (k : DialKey E) : Temp E :=
  ★[b:=isnd k, x:=red (ifst k), y:=blue (ifst k)](if b then x else y)

/-- Signed on/off setting at a label. Horn requires its expected air behavior
(for the full table `hit`) when the setting is soft. -/
abbrev Chip (E : EC.Env) := DialKey E ×ᵢ Ear E
/-- Internal functions from ears to `I`. -/
abbrev OnEar (E : EC.Env) (I : Obj.{0}) := Ear E ⟶ᵢ I
/-- Internal functions from ears to chips. -/
abbrev SongChip (E : EC.Env) := OnEar E (Chip E)

/-- One dial setting throughout, with each Ear getting its own label. -/
@[internal] def hit (k : DialKey E) : SongChip E := ★(fun ω => (k,ω))

/-- The default chip: the empty button set, `true`, and an arbitrary ear. -/
@[internal] def blank (E : EC.Env) : Chip E :=
  ★[Ω := Ear E, e := (inferInstance : Nonempty (Ear E))](((∅,true), @Classical.choice Ω e))

/-- The number `QN 991`. -/
abbrev breaths := QN 991
/-- The hyperfinite index type of size `breaths`. -/
abbrev Beat := HFin breaths

/-- Full recipe depth for a beat. -/
abbrev full := Qbits 1200000
/-- The hyperfinite index type of size `2 ^ full`. -/
abbrev Pipe := HFin (2 ^ full)

/-- Base coat: one chip for each pipe at each beat. -/
abbrev Coat (E : EC.Env) := Beat ⟶ᵢ Pipe ⟶ᵢ Chip E

/-- A coat recipe indexed by Ear. -/
abbrev Sheet (E : EC.Env) := OnEar E (Coat E)
/-- Pairs of a coat and a chip. -/
abbrev Ink (E : EC.Env) := Coat E ×ᵢ Chip E

/-- Chip booked at beat i, pipe j. -/
@[internal] def stripe (c : Sheet E) (i j : ℕˢ) : SongChip E :=
  ★[T := breaths,D := (2:ℕˢ) ^ full,g := blank E](fun ω =>
    if hi : i < T then if hj : j < D then c ω ⟨i,hi⟩ ⟨j,hj⟩ else g else g)

/-- The constant coat given by the default chip. -/
@[internal] def wash (E : EC.Env) : Coat E := ★[g := blank E](fun _ _ => g)

/-- The push-forward of an ear-indexed function along a permutation of ears. -/
@[internal] def hpush {I : Obj.{0}} (p : HPerm (Ear E)) (f : OnEar E I) : OnEar E I :=
  ★(fun ω => f (p.symm ω))

end OAI.NumberTheory.RankCircuits.Ramp
