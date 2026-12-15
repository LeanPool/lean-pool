/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Exact cofactors for a three-factor rotated-gradient field

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–209.
DAG node: `G03_ThreeFactorCofactors`.
-/

@[expose] public section

namespace Hilbert16

/-- Every source factor divides its directional polynomial derivative, for arbitrary weights.

Source: §2.2, line 209. Expand the coordinate dot product with the rotated gradients.
The self-gradient term cancels. Each other term contains the selected factor, leaving
the displayed determinant and complementary third factor. This is an identity in the
polynomial ring, so no division or regularity of any zero set is required. -/
theorem threeFactorCofactors (A B C : MvPolynomial (Fin 2) ℝ)
    (w : Fin 3 → MvPolynomial (Fin 2) ℝ) :
    let X := fun i : Fin 2 ↦
      w 0 * B * C * ![-MvPolynomial.pderiv 1 A, MvPolynomial.pderiv 0 A] i +
      w 1 * A * C * ![-MvPolynomial.pderiv 1 B, MvPolynomial.pderiv 0 B] i +
      w 2 * A * B * ![-MvPolynomial.pderiv 1 C, MvPolynomial.pderiv 0 C] i
    ∃ K : Fin 3 → MvPolynomial (Fin 2) ℝ, ∀ i : Fin 3,
      (MvPolynomial.pderiv 0 (![A, B, C] i)) * X 0 +
        (MvPolynomial.pderiv 1 (![A, B, C] i)) * X 1 = K i * ![A, B, C] i := by
  let D := fun P Q : MvPolynomial (Fin 2) ℝ ↦
    MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q -
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q
  refine ⟨![w 1 * C * D A B + w 2 * B * D A C,
    w 0 * C * D B A + w 2 * A * D B C,
    w 0 * B * D C A + w 1 * A * D C B], ?_⟩
  intro i
  fin_cases i <;> simp [D] <;> ring

end Hilbert16
