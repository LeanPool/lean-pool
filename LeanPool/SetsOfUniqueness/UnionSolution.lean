/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Union
public import LeanPool.SetsOfUniqueness.Statement

/-!
# Proof of the statement of `UnionChallenge.lean`

The statement is repeated from `UnionChallenge.lean`, which is not imported. The definitions are
those of `Uniq/Statement.lean`: the same text, compiled with the same import.
The proof is `Uniq.isSetOfUniqueness_iUnion_of_borel` (`Uniq/Union.lean`).
-/

@[expose] public section

namespace SetsOfUniqueness

open Filter Topology MeasureTheory

/-- **The Union Problem has a positive answer.** The union of countably many Borel sets of
uniqueness is a set of uniqueness. -/
theorem isSetOfUniqueness_iUnion_of_borel (E : ℕ → Set 𝕋)
    (hB : ∀ n, MeasurableSet[borel 𝕋] (E n)) (hU : ∀ n, IsSetOfUniqueness (E n)) :
    IsSetOfUniqueness (⋃ n, E n) :=
  Uniq.isSetOfUniqueness_iUnion_of_borel E hB hU

end SetsOfUniqueness
