/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import LeanPool.Dart.Proofs.RingProperties.P33.Def
public import LeanPool.Dart.Proofs.Radicals.MSystem

/-! # Database of Ring Theory logic entry 000147 -/

@[expose] public section

namespace DartLean

/-- `LOG_000147`: "ring is 2-primal ===> ring is NI ring".

`P34` (2-primal) says every minimal prime two-sided ideal is completely prime; `P33` (NI)
says the nilpotent elements form a two-sided ideal. Both are `SymmetricRingProperty`s, so no
sidedness question arises.

This is one direction of Shin's theorem (G.Y. Shin, *Prime ideals and sheaf representation of a
pseudo symmetric ring*, Trans. AMS **184** (1973), Prop. 1.11): `R` is 2-primal iff every
minimal prime is completely prime, and 2-primal rings are NI. The argument is:

* a completely prime ideal contains every nilpotent element (`mem_of_isNilpotent`), so
  under the hypothesis every nilpotent lies in **every** minimal prime;
* the minimal primes are two-sided ideals, so their intersection is closed under sums and
  under multiplication by arbitrary ring elements;
* conversely everything in every minimal prime is nilpotent (`isNilpotent_of_mem_minimalPrimes`,
  i.e. the prime radical is nil) — proved in `DartLean.Slop.Radicals.MSystem` by two Zorn
  arguments, developing the noncommutative prime-ideal theory directly: an ideal maximal among
  those missing `{x, x², …}` is prime, and every prime contains a minimal prime.

So the nilpotents are exactly the intersection of the minimal primes, which is an ideal. -/
@[dart_ring_theorem]
theorem T147 {R : Type*} [Ring R] : P34 R → P33 R := by
  dsimp [P34, P33]
  intro h
  have hmem : ∀ a : R, IsNilpotent a → ∀ Q : TwoSidedIdeal R, Minimal IsPrimeIdeal Q → a ∈ Q :=
    fun a ha Q hQ ↦ mem_of_isNilpotent (h Q hQ) ha
  refine ⟨fun a b ha hb ↦ ?_, fun a r ha ↦ ?_, fun a r ha ↦ ?_⟩
  · exact isNilpotent_of_mem_minimalPrimes fun Q hQ ↦ add_mem (hmem a ha Q hQ) (hmem b hb Q hQ)
  · exact isNilpotent_of_mem_minimalPrimes fun Q hQ ↦ Q.mul_mem_left _ _ (hmem a ha Q hQ)
  · exact isNilpotent_of_mem_minimalPrimes fun Q hQ ↦ Q.mul_mem_right _ _ (hmem a ha Q hQ)

end DartLean
