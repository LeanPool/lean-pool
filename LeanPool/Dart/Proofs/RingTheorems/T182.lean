/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.RingProperties.P69.Def

/-! # Database of Ring Theory logic entry 000182 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000182`: commutative AND prime ⟹ Ore domain (on the left and right).

`P1 R` is `IsMulCommutative R`, `P9 R` is the elementwise form of primeness
(`∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`), and `P69.left R` is
`IsDomain R ∧ Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`.

The mathematical content is the standard fact that a commutative prime ring is a domain:
if `a * b = 0` then `a * r * b = a * b * r = 0` for every `r`, so primeness forces `a = 0`
or `b = 0`, i.e. `NoZeroDivisors R`. Commutativity then also supplies the Ore condition for
free (`OreLocalization.oreSetComm`), since in a commutative monoid `r * s = s * r` already
witnesses the required common multiple.

**DaRT's nontriviality convention.** Mathlib's `IsDomain` includes `Nontrivial R`.
The zero ring is commutative and satisfies elementwise primeness vacuously. The explicit
hypothesis excludes this counterexample to the extension to all Lean rings.

Sidedness: DART records the conclusion as "on the left and right" (`side = 1`). `P69` is a
plain `RingProperty`, so per this repo's convention the statement is the left-handed reading;
the right-handed one follows for any concrete ring by instantiating this theorem at `Rᵐᵒᵖ`
(`P1` and `P9` are both `SymmetricRingProperty`, so their hypotheses transport). Under
commutativity the two readings coincide anyway. -/
@[dart_ring_theorem]
theorem T182 [Nontrivial R] : P1 R ∧ P9 R → P69.left R ∧ P69.right R := by
  dsimp [P1, P9, P69]
  rintro ⟨hcomm, hprime⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hnzd : NoZeroDivisors R := by
    refine ⟨fun {a b} hab ↦ hprime a b fun r ↦ ?_⟩
    rw [mul_right_comm, hab, zero_mul]
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨NoZeroDivisors.to_isDomain R, ⟨inferInstance⟩⟩

end DartLean
