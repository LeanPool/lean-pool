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

**Extra hypothesis: `[Nontrivial R]`.** DART's rule as stated does not mention nonzeroness,
but it is needed here. `P69` contains `IsDomain R`, which by Mathlib's definition includes
`Nontrivial R`; the elementwise `P9` in this repo, on the other hand, holds vacuously in the
zero ring (every element is `0`, so the disjunction is always satisfiable), and so does `P1`.
So the trivial ring `R = PUnit` satisfies `P1 ∧ P9` but not `P69`, and the implication is
literally false without `Nontrivial R`. This is a mismatch of conventions rather than a real
error in DART: the usual textbook definition (e.g. Lam, *A First Course in Noncommutative
Rings*, §10) says `R` is prime iff the zero ideal is a *prime ideal*, and prime ideals are
required to be proper, which rules the zero ring out. DART's own phrasing of `PROP_000009`
("the product of nonzero right ideals is nonzero") is vacuously true for the zero ring, and
this repo's `P9` follows that phrasing; DART's rule `LOG_000064`
("domain ↔ 2-primal AND prime") likewise only holds under the properness reading. Since
`P9/Def.lean` is a shared, reviewed definition it is left untouched here and the
nontriviality is carried as an explicit hypothesis instead.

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
