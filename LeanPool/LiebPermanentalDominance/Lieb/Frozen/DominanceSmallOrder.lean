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
import LeanPool.LiebPermanentalDominance.Lieb.Provider.DominanceSmallOrder

/-!
# Lieb's permanental dominance conjecture for all `n ≤ 63`

Public headline theorem statement. The proof lives in the matching module under `Lieb/Provider/`.

Corollary of `δ(p) ≤ 7` (Theorem 5.3 in `paper/paper.tex`), since `8 ^ 2 = 64`.
-/

public section

namespace Lieb

open scoped ComplexOrder

/-- Small-order Lieb permanental dominance for all complex Hermitian positive semidefinite
matrices of order `n ≤ 63`. -/
theorem normImmanant_le_permanent_of_le_63 :
    ∀ n : ℕ, n ≤ 63 → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  by exact Lieb.Provider.normImmanant_le_permanent_of_le_63

end Lieb
