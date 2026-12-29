/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Interior
public import LeanPool.SetsOfUniqueness.Statement

/-!
# Proof of the statement of `InteriorChallenge.lean`

The statement is repeated from `InteriorChallenge.lean`, which is not imported. The definitions are
those of `Uniq/Statement.lean`: the same text, compiled with the same import.
The proof is `Uniq.isSetOfUniqueness_of_forall_isClosed_subset` (`Uniq/Interior.lean`).
-/

@[expose] public section

namespace SetsOfUniqueness

open Filter Topology

/-- **The Interior Problem has a positive answer.** If every closed subset of `P` is a set of
uniqueness, then `P` is a set of uniqueness. Nothing else is assumed about the set `P`. -/
theorem isSetOfUniqueness_of_forall_isClosed_subset (P : Set 𝕋)
    (hP : ∀ F : Set 𝕋, IsClosed F → F ⊆ P → IsSetOfUniqueness F) : IsSetOfUniqueness P :=
  Uniq.isSetOfUniqueness_of_forall_isClosed_subset P hP

end SetsOfUniqueness
