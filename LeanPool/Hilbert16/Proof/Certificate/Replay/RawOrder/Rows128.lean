/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Specification
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-! # Bounded checks of the original bracket table -/

namespace Hilbert16.Certificate

/-- Kernel verification of one consecutive block of the raw integer data. -/
public theorem valid_brackets_128 : CheckedSpan RawBracketValid 128 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index <;> unfold RawBracketValid <;> decide +kernel

/-- Kernel verification of one consecutive block of the raw integer data. -/
public theorem valid_brackets_136 : CheckedSpan RawBracketValid 136 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index <;> unfold RawBracketValid <;> decide +kernel

/-- Kernel verification of one consecutive block of the raw integer data. -/
public theorem valid_brackets_144 : CheckedSpan RawBracketValid 144 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index <;> unfold RawBracketValid <;> decide +kernel

/-- Kernel verification of one consecutive block of the raw integer data. -/
public theorem valid_brackets_152 : CheckedSpan RawBracketValid 152 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index <;> unfold RawBracketValid <;> decide +kernel

end Hilbert16.Certificate
