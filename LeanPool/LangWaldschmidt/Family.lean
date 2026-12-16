/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Lattice.Fold

/-! # The explicit eight-pair family

Lean Pool adapted the upstream family definitions by using descriptive declaration names and
replacing blanket tactic imports with the dependencies used here.
-/

@[expose] public noncomputable section

namespace LangWaldschmidt

/-- The eight integral bases in the manuscript, in table order (Lean indices start at 0). -/
def bases (n : ℕ) : Fin 8 → ℤ :=
  let x : ℤ := n
  ![x + 60, x + 30, x - 30, x - 60, x, x ^ 2 - 540, x ^ 2 - 2250, x ^ 2 - 3300]

/-- The integral exponents in the order of `bases`. The fifth is
`617795640 * (94 / 495)` in rational arithmetic, as derived in Section 3. -/
def exponents (n : ℕ) : Fin 8 → ℤ :=
  let x : ℤ := n
  ![5148297 * x + 308224840, -10296594 * x - 409003595,
    10296594 * x - 409003595, -5148297 * x + 308224840,
    117318768, 144375000, -70467584, -31788045]

/-- The rational product, with negative integer exponents evaluated in `ℚ`. -/
def value (n : ℕ) : ℚ := ∏ i : Fin 8, (bases n i : ℚ) ^ exponents n i

/-- The absolute difference of the rational product from unity. -/
def gap (n : ℕ) : ℚ := |value n - 1|

/-- The product of the eight absolute base-exponent products, in `ℤ`. -/
def height (n : ℕ) : ℤ := ∏ i : Fin 8, |bases n i * exponents n i|

/-- The maximum of the absolute values of the eight integer exponents. -/
def maxExponent (n : ℕ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 8 ↦ |exponents n i|)

/-- All bases and exponents are nonzero, and the rational product differs from one. -/
def Admissible (n : ℕ) : Prop :=
  (∀ i : Fin 8, bases n i ≠ 0 ∧ exponents n i ≠ 0) ∧ value n ≠ 1

/-- The expression `Δ(n) * T(n) ^ (1 + ε) / B(n)`, interpreted in `ℝ`. -/
def normalized (ε : ℝ) (n : ℕ) : ℝ :=
  (gap n : ℝ) * (height n : ℝ) ^ (1 + ε) / (maxExponent n : ℝ)

end LangWaldschmidt
