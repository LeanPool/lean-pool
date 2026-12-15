/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The paired exponential template

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.2,
Theorem `thm:compiler`, equation `eq:template` (lines 90–95). The same template is used
in §3.1 for phase replacement and in §4.1 for the finite root certificate.

This module defines the function directly using `Real.exp` and a finite real sum.
The compiler's assumptions `1 ≤ N`, `0 < a`, and `∀ i, 0 < b i` belong to the
theorems using the template. Its coefficients `γ` and `α i` are arbitrary reals.
-/

@[expose] public section

namespace Hilbert16

/-- The source's `H_N`, with the pairs indexed by `Fin N` instead of `1, …, N`.

Source: `Hilbert16_PowerLowerBound_Proof.tex`, equation `eq:template` (lines 92–95).
Each reflected pair shares the same coefficient `α i` and parameter `b i`.
This raw formula is defined for every real input and all parameters, including `N = 0`;
the compiler retains its separate hypothesis `1 ≤ N`. No root count, simplicity,
or positivity of `γ` or `α i` is built into the definition. -/
noncomputable def template (N : ℕ) (a γ : ℝ) (α b : Fin N → ℝ) (z : ℝ) : ℝ :=
  γ * (Real.exp (a * z) - Real.exp (-a * z)) +
    ∑ i : Fin N, α i *
      (Real.exp (a * z - b i * Real.exp z) - Real.exp (-a * z - b i * Real.exp (-z)))

end Hilbert16
