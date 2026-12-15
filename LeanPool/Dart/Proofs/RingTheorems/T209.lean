/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P51.Def

/-! # Database of Ring Theory logic entry 000209 -/

@[expose] public section

namespace DartLean

open MonoidAlgebra

variable {R : Type*} [Ring R]

/-- DART `LOG_000209`: *"ring is commutative `===>` ring is polynomial identity."*

Both `PROP_000001` (commutative) and `PROP_000051` (polynomial identity) carry side code `0` and
are `SymmetricRingProperty`s here, so both appear undecorated as `P1 R` / `P51 R`.

The witnessing identity is the standard one: the commutator polynomial
`P = x₀x₁ - x₁x₀ ∈ ℤ⟨x₀, x₁⟩`.  Its coefficient at the word `x₀x₁` is `1`, and that word has
maximal length in its support (both words have length `2`, `P51.commutator_monic`), so `P` is
*monic* as `PROP_000051` requires; and `evalPI r P = r 0 * r 1 - r 1 * r 0 = 0` for every
`r : Fin 2 → R` exactly because `R` is commutative. -/
@[dart_ring_theorem]
theorem T209 : P1 R → P51 R := by
  intro h
  have : IsMulCommutative R := h
  refine ⟨2, single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
      - single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ),
    ⟨FreeMonoid.of 0 * FreeMonoid.of 1, ?_, P51.commutator_monic⟩, fun r => ?_⟩
  · simp [MonoidAlgebra.coeff_single, P51.words_ne]
  · have : P51.evalPI r (single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
        - single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ)) = r 0 * r 1 - r 1 * r 0 := by
      simp [P51.evalPI, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]
    rw [this, mul_comm' (r 0) (r 1), sub_self]

end DartLean
