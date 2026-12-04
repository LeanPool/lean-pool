/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.PFRing
public import LeanPool.Dart.Proofs.RingTheorems.T216
public import LeanPool.Dart.Proofs.RingTheorems.T240

/-! # Database of Ring Theory logic entry 000218 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000218`: "ring is orthogonally finite AND ring is self-injective on the right ===> ring
is semiperfect".

Self-injectivity is read *left*-handedly per this repo's convention; "orthogonally finite"
(`P39`) and "semiperfect" (`P25`) are `SymmetricRingProperty`s, so this is the exact mirror of
DART's statement.

**Chain** reusing `T216`/`T240` instead of redeveloping Utumi's theorem:

* **`P48 R` (semipotent / `I₀`).** A left self-injective ring is semipotent outright —
  `isSemipotentRing_of_injective` in `DartLean/Slop/QuasiFrobenius/PFRing.lean` (Utumi:
    self-injective ⟹
  semiregular ⟹ semipotent), repackaged into DART's ideal-quantified phrasing of `P48` by
  `isSemipotentRing_iff`. Orthogonal finiteness is not needed for this half.
* **`P85.left R` (finite left uniform dimension).** This is exactly `T216` (`LOG_000216`),
  applied to the given `P39 R` and `P80.left R`.

`T240` (`LOG_000240`, Nicholson: semipotent ∧ finite uniform dimension on either side ⟹
semiperfect) then closes the goal directly. -/
@[dart_ring_theorem]
theorem T218 : P39 R ∧ P80.left R → P25 R := by
  rintro ⟨horth, hinj⟩
  have h48 : P48 R := isSemipotentRing_iff.mp (isSemipotentRing_of_injective hinj)
  have h85 : P85.left R := T216 ⟨horth, hinj⟩
  exact T240 ⟨h48, Or.inl h85⟩

end DartLean
