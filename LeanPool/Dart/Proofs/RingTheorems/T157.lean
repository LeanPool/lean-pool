/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P109.Def
public import LeanPool.Dart.Proofs.RingProperties.P110.Def

/-! # Database of Ring Theory logic entry 000157 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000157`: "ring is quasi-continuous on the right ===> ring is CS on the right".

Both properties are stated left-handedly per this repo's convention. `P109`
("quasi-continuous") is by definition the conjunction of `IsCSRing R` — every left ideal is
essential in a direct summand — with the extra condition on orthogonal idempotents, and `P110`
("CS") is `IsCSRing R` restricted to nonzero left ideals. So the implication is the first
projection, discarding `P110`'s harmless `I ≠ ⊥` hypothesis. -/
@[dart_ring_theorem]
theorem T157 : P109.left R → P110.left R := fun h I _ => h.1 I

end DartLean
