/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent
import LeanPool.LiebPermanentalDominance.Lieb.Provider.DominanceLargeOrder

/-!
# Lieb's permanental dominance conjecture for all `n ≥ 10 ^ 132`

Public headline theorem statement. The proof lives in the matching module under `Lieb/Provider/`.

Statement of Theorem 1.2 (explicit large-order dominance, `n ≥ 10 ^ 132`) in `paper/paper.tex`.
-/

public section

namespace Lieb

open scoped ComplexOrder

/-- Explicit large-order Lieb permanental dominance for all complex Hermitian positive semidefinite
matrices of order `n ≥ 10 ^ 132`. -/
theorem normImmanant_le_permanent_of_ge_10_132 :
    ∀ n : ℕ, 10 ^ 132 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  by exact Lieb.Provider.normImmanant_le_permanent_of_ge_10_132

end Lieb
