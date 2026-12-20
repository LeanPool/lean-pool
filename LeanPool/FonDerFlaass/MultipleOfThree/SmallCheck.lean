/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic
public import Mathlib.Tactic.IntervalCases

/-! # Small Check -/

@[expose] public section

namespace Fdf

/-- The uncorrected cubic lower bound for the directed penalty in a small core. -/
def smallBase (r : ℤ) : ℤ := r * (r - 1) * (2 * r - 1) / 3
/-- The integer local error-degree allowance used by the small-core verifier. -/
def smallD (r α e : ℤ) : ℤ := (α * (r - α) - e) / (r - 1)
/-- The allowance on the first side after adding the error-degree term. -/
def smallDA (r α e : ℤ) : ℤ := r - α + smallD r α e
/-- The allowance on the second side after adding the error-degree term. -/
def smallDB (r α e : ℤ) : ℤ := α + smallD r α e
/-- The product of the two side allowances used to clear denominators in the small-core
estimates. -/
def smallDen (r α e : ℤ) : ℤ := smallDA r α e * smallDB r α e
/-- The first side's quadratic correction after clearing denominators. -/
def smallS (r α e z : ℤ) : ℤ :=
  smallDA r α e * smallDen r α e * z + smallDB r α e * z ^ 2
/-- The second side's quadratic correction after clearing denominators. -/
def smallT (r α e z : ℤ) : ℤ :=
  smallDB r α e * smallDen r α e * z + smallDA r α e * z ^ 2
/-- The sum of the small-core corrections across the two sides. -/
def smallPoly (r α e k : ℤ) : ℤ := smallS r α e (e - k) + smallT r α e k
/-- The linear upper cap for the scaled shadow contribution. -/
def smallHCap (r α e : ℤ) : ℤ := smallDen r α e * (r * α * (r - α) - r * e)
/-- The polynomial upper bound for the scaled shadow contribution at a fixed error split. -/
def smallHPoly (r α e k : ℤ) : ℤ :=
  smallDen r α e * (r * α * (r - α) - 2 * r * e) + smallPoly r α e k
/-- The scaled lower bound for the directed contribution at a fixed error split. -/
def smallQMin (r α e k : ℤ) : ℤ :=
  smallDen r α e * (smallBase r - 2 * (r - 1) * e - (2 * r - α - 2) * k) - smallS r α e k

/-- The first split index that needs the small-core comparison. -/
def smallLo (r α e : ℤ) : ℕ :=
  ((smallBase r - r * α * (r - α) + 1 - (r - 2) * e + 3 * r - 3) / (3 * r - 2)).toNat

/-- The first error count that needs the small-core comparison at the given part split. -/
def smallElo (r α : ℤ) : ℕ :=
  ((2 * (smallBase r - r * α * (r - α) + 1) + 5 * r - 7) / (5 * r - 6)).toNat

end Fdf
