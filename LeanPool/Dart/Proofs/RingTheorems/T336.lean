/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P128.Def
public import LeanPool.Dart.Proofs.RingProperties.P50.Def
public import LeanPool.Dart.RingProperties.P125.Def
public import LeanPool.Dart.Proofs.RingTheorems.T242
public import LeanPool.Dart.Proofs.RingTheorems.T243
public import LeanPool.Dart.Proofs.RingTheorems.T412
public import LeanPool.Dart.Proofs.RingTheorems.T413

/-! # Database of Ring Theory logic entry 000336 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000336`: *"ring is commutative AND ring is rad-nil AND ring is semiregular
`===>` ring is Jacobson."*

All four properties (`P1`, `P128`, `P50`, `P125`) are `SymmetricRingProperty`s carrying DART
side code `0`, so no sidedness is involved.

**Chain.** From `P1` (commutative) and `P128` (rad-nil, `J(R) = Nil(R)`), `T413`
(`LOG_000413`) gives `P22` (nil radical, `J(R) ⊆ Nil(R)`). Feeding `P1`, that `P22`, and the
hypothesis `P50` (semiregular) into the backward direction of `T243` (`LOG_000243`,
`P46 ∧ P1 ↔ P1 ∧ P22 ∧ P50`) yields `P46` (π-regular). `T242` (`LOG_000242`,
`P46 ∧ P1 → P45`) then upgrades this to `P45` (strongly π-regular), and finally `T412`
(`LOG_000412`, `P1 ∧ P45 → P125`) turns commutative + strongly π-regular into `P125`
(Jacobson). -/
@[dart_ring_theorem]
theorem T336 : P1 R ∧ P128 R ∧ P50 R → P125 R := by
  rintro ⟨hcomm, hradnil, hsemireg⟩
  have h22 : P22 R := T413 ⟨hcomm, hradnil⟩
  have h46 : P46 R := (T243.mpr ⟨hcomm, h22, hsemireg⟩).1
  have h45 : P45 R := T242 ⟨h46, hcomm⟩
  exact T412 ⟨hcomm, h45⟩

end DartLean
