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

def smallBase (r : ℤ) : ℤ := r * (r - 1) * (2 * r - 1) / 3
def smallD (r α e : ℤ) : ℤ := (α * (r - α) - e) / (r - 1)
def smallDA (r α e : ℤ) : ℤ := r - α + smallD r α e
def smallDB (r α e : ℤ) : ℤ := α + smallD r α e
def smallDen (r α e : ℤ) : ℤ := smallDA r α e * smallDB r α e
def smallS (r α e z : ℤ) : ℤ :=
  smallDA r α e * smallDen r α e * z + smallDB r α e * z ^ 2
def smallT (r α e z : ℤ) : ℤ :=
  smallDB r α e * smallDen r α e * z + smallDA r α e * z ^ 2
def smallPoly (r α e k : ℤ) : ℤ := smallS r α e (e - k) + smallT r α e k
def smallHCap (r α e : ℤ) : ℤ := smallDen r α e * (r * α * (r - α) - r * e)
def smallHPoly (r α e k : ℤ) : ℤ :=
  smallDen r α e * (r * α * (r - α) - 2 * r * e) + smallPoly r α e k
def smallQMin (r α e k : ℤ) : ℤ :=
  smallDen r α e * (smallBase r - 2 * (r - 1) * e - (2 * r - α - 2) * k) - smallS r α e k

def smallLo (r α e : ℤ) : ℕ :=
  ((smallBase r - r * α * (r - α) + 1 - (r - 2) * e + 3 * r - 3) / (3 * r - 2)).toNat

def smallElo (r α : ℤ) : ℕ :=
  ((2 * (smallBase r - r * α * (r - α) + 1) + 5 * r - 7) / (5 * r - 6)).toNat

end Fdf
