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
import LeanPool.LiebPermanentalDominance.Lieb.Provider.DominanceEventually

/-!
# Lieb's permanental dominance conjecture at large orders (qualitative root)

Public headline theorem statement. The proof lives in the matching module under `Lieb/Provider/`.

Statement of Theorem 1.3 (qualitative large-order dominance) in `paper/paper.tex`.
-/

public section

namespace Lieb

open scoped ComplexOrder

/-- Qualitative Lieb permanental dominance for complex positive semidefinite matrices of
sufficiently large order (Theorem 1.3 in `paper/paper.tex`). -/
theorem exists_normImmanant_le_permanent :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  by exact Lieb.Provider.exists_normImmanant_le_permanent

end Lieb
