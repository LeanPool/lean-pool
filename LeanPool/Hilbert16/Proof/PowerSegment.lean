/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positive-power segments

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:word`,
lines 53–58, especially the parameter conditions in line 56.
DAG node: `D01_PowerSegment`.

A segment retains the real parameters of `x ↦ a + c * x ^ ν`, with positive coefficient
and exponent. The translation is unrestricted. Evaluation uses Mathlib's total real power;
the positive input and intermediate output conditions belong to word legality (`D01_PositiveWord`).
In particular, a segment need not take every positive input to a positive output.
-/

@[expose] public section

namespace Hilbert16

/-- Parameter data for one positive-power segment.

Source: Definition `def:word`, line 56 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
Only the coefficient and exponent must be positive; no sign restriction is imposed on `a`.
The exponent remains available as real data for the exponent product of a word.
-/
structure PowerSegment where
  /-- The unrestricted real translation `a` in source line 56. -/
  a : ℝ
  /-- The real coefficient `c` in source line 56. -/
  c : ℝ
  /-- The real exponent `ν` in source line 56. -/
  nu : ℝ
  /-- Strict positivity of the coefficient, required in source line 56. -/
  c_pos : 0 < c
  /-- Strict positivity of the exponent, required in source line 56. -/
  nu_pos : 0 < nu

/-- The segment map `x ↦ a + c * x ^ ν` from Definition `def:word`, line 56 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.

This is an explicit total real function. Word legality will restrict every power input to
be positive and require every intermediate output to be positive, as in source lines 57–58.
-/
noncomputable def PowerSegment.eval (s : PowerSegment) (x : ℝ) : ℝ :=
  s.a + s.c * Real.rpow x s.nu

end Hilbert16
