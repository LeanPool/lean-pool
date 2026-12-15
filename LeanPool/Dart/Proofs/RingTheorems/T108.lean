/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P42.Def
public import LeanPool.Dart.RingProperties.P44.Def

/-! # Database of Ring Theory logic entry 000108 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Stably finite ⟹ IBN: `IsStablyFiniteRing` + `Nontrivial` ⟹ `RankCondition` ⟹
`InvariantBasisNumber`, `Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber` /
`Mathlib.LinearAlgebra.InvariantBasisNumber`. The `[Nontrivial R]` hypothesis is necessary, not
just an artifact of the Mathlib proof: without it the statement is false, witnessed by the zero
ring, which is vacuously stably finite (every `Matrix (Fin n) (Fin n) R` is a subsingleton monoid,
so Dedekind-finiteness holds trivially) yet fails `InvariantBasisNumber` (`Fin n → R` is a
subsingleton for every `n`, so a linear equiv `(Fin 1 → R) ≃ₗ[R] Fin 2 → R` exists despite
`1 ≠ 2`). -/
@[dart_ring_theorem]
theorem T108 [Nontrivial R] : P42 R → P44 R := by
  dsimp [P42, P44]
  intro h
  infer_instance

end DartLean
