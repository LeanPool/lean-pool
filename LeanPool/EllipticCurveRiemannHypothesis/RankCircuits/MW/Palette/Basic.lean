/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Rotor.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Tango.Market
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.StdPart
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Palettes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Spectral axes and a set of colors. -/
structure Palette (R : Rotor C S) (ι : Type) [Fintype ι] where
  /-- The family of loops of `C`, indexed by `ι`, giving the first spectral axis. -/
  x : ι → C.Loop
  /-- The family of inks indexed by `ι`, the colors of the palette. -/
  y : ι → Ink
  /-- The nonnegative constant `ρ` relating `R.q` of integer combinations of `y` to squared
  coefficients. -/
  ρ : ℝ
  nonneg : 0 ≤ ρ
  seed (i) : Seed C.E (y i)
  gram (a : ι → ℤ) : HasSt (R.q (∑ i, a i • y i)) (ρ * ∑ i, (a i : ℝ)^2)

namespace Palette
variable (P : Palette R ι)

/-- The commutative monoid structure on the lines `C.Line` under multiplication. -/
scoped instance : CommMonoid C.Line where
  mul_assoc := by standardize; exact mul_assoc
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  mul_comm := by standardize; exact mul_comm

/-- Full mark of the palette. -/
def mark := ∏ i, C.lamp (P.x i) (P.y i)

/-- Simple poles include auxiliaries. -/
def loop : Pole ι → C.Loop
  | .single i => P.x i
  | .plus i j _ => P.x i + P.x j
  | .minus i j _ => P.x i - P.x j

/-- Both pulses are finite for each basic axis. -/
def Mild (F : S.V.Flag) : Prop := ∀ i b, R.pulse (P.x i) b F ≼ 1

/-- Both pulses are finite for each pole. -/
def Smooth (F : S.V.Flag) : Prop := ∀ L b, R.pulse (P.loop L) b F ≼ 1

end Palette
end OAI.NumberTheory.RankCircuits.MW
