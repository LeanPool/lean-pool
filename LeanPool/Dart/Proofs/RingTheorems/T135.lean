/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P27.Def
public import LeanPool.Dart.RingProperties.P42.Def
public import LeanPool.Dart.Proofs.Regular.Vaserstein

/-! # Database of Ring Theory logic entry 000135 -/

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]

/-- Stable range 1 ⟹ Dedekind finite (directly finite).

A thin wrapper around `isDedekindFiniteMonoid_of_isStableRange1`
(`DartLean/Slop/Regular/StableRange.lean`), where the argument lives: if `a * b = 1` then the pair
`(a, 1 - b * a)` is unimodular, so stable range 1 produces a `y` with `u := a + y * (1 - b * a)`
a unit, and `u * b = 1` forces `a = u` and `b * a = 1`. -/
theorem T135_isDedekindFiniteMonoid_of_stableRange_one {S : Type u} [Ring S]
    (h : ∀ a b x : S, x * a + b = 1 → ∃ y : S, IsUnit (a + y * b)) :
    IsDedekindFiniteMonoid S :=
  isDedekindFiniteMonoid_of_isStableRange1 h

/-- Every matrix ring over a ring of stable range 1 is Dedekind finite.

The full Morita invariance of the stable rank (`sr(Mₙ(R)) = 1`, Vaserstein 1971) is strictly more
than stable finiteness needs: Dedekind
finiteness of `Mₙ(R)` follows from `sr(R) = 1` by a direct block induction, carried out in
`DartLean/Slop/Regular/Vaserstein.lean`. -/
theorem T135_isDedekindFiniteMonoid_matrix
    (h : ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)) (n : ℕ) :
    IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) R) :=
  ⟨fun {A B} hAB ↦ Vaserstein.mul_eq_one_comm_fin h n A B hAB⟩

/-- DART `LOG_000135`: a ring with stable range 1 is stably finite.

`Mₙ(R)` is Dedekind finite for every `n` (`Vaserstein.mul_eq_one_comm_fin`), which is exactly
stable finiteness of `R`. -/
@[dart_ring_theorem]
theorem T135 : P27 R → P42 R := by
  dsimp [P27, P42]
  exact fun h ↦ Vaserstein.isStablyFiniteRing_of_isStableRange1 h

end DartLean
