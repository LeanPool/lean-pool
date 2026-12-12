/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullComputation

/-! # Executable clipped-hull sign checks on the complete rational grid -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.ClippedHull

open FixedPoint

/-- The squared lower radius threshold of the clipped-hull argument. -/
def radiusSquaredLow : ℚ := (60849 / 100000) ^ 2

/-- A rational endpoint of a uniform subdivision in squared circumscribed radius. -/
def radiusSquaredCut (i nr : ℕ) : ℚ :=
  radiusSquaredLow + (3 / 8 - radiusSquaredLow) * i / nr

/-- Outward fixed-point rounding of a pair of rational endpoints. -/
def rationalInterval (p : ℕ) (a b : ℚ) : Interval :=
  Interval.span (Interval.rational p a.num a.den) (Interval.rational p b.num b.den)

/-- An outward enclosure of the radii in one squared-radius tile. -/
def radiusInterval (p i nr : ℕ) : Interval :=
  Interval.sqrt p (rationalInterval p (radiusSquaredCut i nr) (radiusSquaredCut (i + 1) nr))

/-- The enclosure for a tile of squared edge lengths near one. -/
def edgeSquaredInterval (p j ne : ℕ) : Interval :=
  rationalInterval p (1 - (2 / 25 : ℚ) * (j + 1) / ne) (1 - (2 / 25 : ℚ) * j / ne)

/-- Check the required signs of the combined edge derivative and its two partial derivatives. -/
def edgeSignCheck (p n i j nr ne : ℕ) : Bool :=
  let R := radiusInterval p i nr
  let x := edgeSquaredInterval p j ne
  match dxJet p n (Jet.const p R) (Jet.var p x),
      dxJet p n (Jet.var p R) (Jet.const p x) with
  | some dx, some dr => decide (dx.combined.v.hi < 0 ∧ dx.combined.d.hi < 0 ∧
      0 < dr.combined.d.lo)
  | _, _ => false

/-- Check that the radius derivative of the weighted volume baseline is positive over the tile. -/
def baselineSignCheck (p n i nr : ℕ) : Bool :=
  match volumeJet p n (Jet.var p (radiusInterval p i nr))
      (Jet.const p (Interval.integer p 1)) with
  | some v => decide (0 < v.baseline.d.lo)
  | none => false

end BlaschkeLebesgue.Certificates.ClippedHull
