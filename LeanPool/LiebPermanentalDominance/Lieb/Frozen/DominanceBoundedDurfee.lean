/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DurfeeRank
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent
import LeanPool.LiebPermanentalDominance.Lieb.Provider.DominanceBoundedDurfee

/-!
# Lieb's permanental dominance conjecture for Durfee rank at most 7

Public headline theorem statement. The proof lives in the matching module under `Lieb/Provider/`.

Statement of Theorem 5.3 (symbolic closure for `δ(p) ≤ 7`) in `paper/paper.tex`.
-/

public section

namespace Lieb

open scoped ComplexOrder

/-- Ordinary Lieb permanental dominance for all partitions of Durfee rank at most `7` at every
order `n : ℕ`. -/
theorem normImmanant_le_permanent_of_durfeeRank_le_seven :
    ∀ n : ℕ, ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ 7 →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  by exact Lieb.Provider.normImmanant_le_permanent_of_durfeeRank_le_seven

end Lieb
