/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingTheorems.T89
public import LeanPool.Dart.Proofs.RingTheorems.T103
public import LeanPool.Dart.Proofs.RingTheorems.T132
public import LeanPool.Dart.Proofs.RingTheorems.T136

/-! # Database of Ring Theory logic entry 000217 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000217`: "ring is self-injective on the right AND ring is semilocal ===> ring is
semiperfect".

**Sidedness.** `PROP_000080` (self-injective) carries DART side code `3` ("on the right"), i.e.
`.right` directly; `PROP_000024` (semilocal) and `PROP_000025` (semiperfect) are both
`symmetric: true` in DART. The rule is `P80.right R ∧ P24 R → P25 R`.

This file composes existing
chain-derived theorems (rather than routing directly through Utumi's theorem `J(R) = Z(R)`,
idempotents lift modulo `J(R)` for a one-sided self-injective ring).

**Chain.**

* `T89` (`LOG_000089`): a *left* self-injective ring is left continuous, `P80.left R → P92.left
  R`. Applied at `Rᵐᵒᵖ`, this reads `P80.left Rᵐᵒᵖ → P92.left Rᵐᵒᵖ`, i.e. (by definition of
  `.right`) `P80.right R → P92.right R`.
* `T136` (`LOG_000136`, Utumi's theorem): continuous on the left or right implies semiregular,
  `P92.left R ∨ P92.right R → P50 R`; feed it the right disjunct just obtained.
* `T132` (`LOG_000132`): semiregular unfolds as lift/rad ∧ top regular, `P50 R ↔ P26 R ∧ P31
  R`; take the lift/rad conjunct `P26 R`.
* `T103` (`LOG_000103`): semiperfect unfolds as lift/rad ∧ semilocal, `P25 R ↔ P26 R ∧ P24 R`;
  combine `P26 R` with the semilocal hypothesis to close. -/
@[dart_ring_theorem]
theorem T217 : P80.right R ∧ P24 R → P25 R := by
  rintro ⟨hinj, hsemilocal⟩
  have hcont : P92.right R := T89 (R := Rᵐᵒᵖ) hinj
  have h50 : P50 R := T136 (Or.inr hcont)
  have h26 : P26 R := (T132.mp h50).1
  exact T103.mpr ⟨h26, hsemilocal⟩

end DartLean
