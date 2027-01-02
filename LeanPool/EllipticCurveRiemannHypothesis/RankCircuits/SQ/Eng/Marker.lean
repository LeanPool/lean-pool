/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Eng.Board

/-! # Global and local flags of a marker -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} {I : Type}

open scoped Classical in
/-- Vertical automorphism marking every live slot. -/
structure Marker (z : Station) (m : Scale) where
  /-- The matrix of the vertical automorphism, with modest price. -/
  matrix : z.mat
  cheap : m.Mod (z.price matrix)
  /-- The automorphism of `z.X s` at each slot, agreeing with `z.ver` on live slots. -/
  atSlot (s : Slot) : (z.X s).Aut
  eq_ver {s} : z.Live s → (atSlot s).hom = z.ver s matrix

namespace Marker

variable {m : Scale} (M : Marker z m)

open scoped Classical in
/-- The marker read at the slot `k.B`. -/
abbrev glob (k : Setup z) := M.atSlot k.B

open scoped Classical in
/-- The family of flags moved by the marker at each slot. -/
abbrev localFlags {Q : Board z I} (x : Q.Flags) : Q.Flags :=
  fun i => (M.atSlot (Q.s i)).move (x i)

end Marker

end OAI.NumberTheory.RankCircuits.SQ.Eng
