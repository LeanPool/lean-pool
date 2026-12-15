/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingProperties.P46.Def
import Mathlib.Tactic.Ring.RingNF

/-! # Database of Ring Theory logic entry 000242 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000242`: *"ring is π-regular AND ring is commutative ===> ring is strongly
π-regular."*

`P46 R` unfolds to `∀ a, ∃ x, ∃ n > 0, aⁿ x aⁿ = aⁿ` (some positive power of `a` is von
Neumann regular), `P1 R` to `IsMulCommutative R`, and `P45 R` to
`∀ a, ∃ n > 0, ∃ y, aⁿ = aⁿ⁺¹ y` (the chain `aR ⊇ a²R ⊇ ⋯` stabilizes). The only
additional input is the `0 < n` that `P46`'s own `Def.lean` already documents as DART-implicit.

**The argument.** Fix `a` and take `x`, `n > 0` with `aⁿ x aⁿ = aⁿ`. Commutativity collapses
the two-sided regularity witness into a one-sided one:

  `aⁿ = aⁿ x aⁿ = a²ⁿ x = aⁿ⁺¹ · (aⁿ⁻¹ x)`,

using `n ≥ 1` for `(n + 1) + (n - 1) = 2n`. So `y := aⁿ⁻¹ x` witnesses `P45` at the *same*
exponent `n`.

This is why the commutative case is genuinely easier than the general noncommutative
converse (`T125`, "strongly π-regular ⟹ π-regular"): there, Azumaya's commuting-witness
lemma / Dischinger's left-right symmetry theorem does the work of moving a factor across a
product, whereas here commutativity makes that step free. -/
@[dart_ring_theorem]
theorem T242 : P46 R ∧ P1 R → P45 R := by
  rintro ⟨hreg, hcomm⟩
  dsimp [P46, P1, P45] at hreg hcomm ⊢
  -- Upgrade `Ring R` + `IsMulCommutative R` to the `CommRing R` structure, so that `ring`
  -- and `mul_comm` are available.  This instance is definitionally the ambient `Ring R`.
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro a
  obtain ⟨x, n, hn, hx⟩ := hreg a
  -- Write `n = k + 1` so that `n - 1` is literally `k`.
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨k + 1, a ^ k * x, hn, ?_⟩
  calc a ^ (k + 1)
      = a ^ (k + 1) * x * a ^ (k + 1) := hx.symm
    _ = a ^ (k + 1 + 1) * (a ^ k * x) := by ring

end DartLean
