/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import LeanPool.Dart.Proofs.RingTheorems.T195
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # Database of Ring Theory logic entry 000042 -/

@[expose] public section

namespace DartLean

namespace T42

variable {R : Type*} [Ring R]

/-- In a reduced ring every minimal prime ideal is completely prime.

A reduced ring is semicommutative (`DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero`), and
    semicommutative rings are 2-primal
(`T195`, whose proof rests on the noncommutative m-system machinery in `T147`). -/
theorem isCompletelyPrime_of_isReduced [IsReduced R] {P : TwoSidedIdeal R}
    (hP : Minimal IsPrimeIdeal P) : P.asIdeal.IsPrime := by
  refine T195 ?_ P hP
  dsimp [P32]
  exact fun a b hab r ↦ DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero hab r

/-- In a semiprime ring the minimal prime ideals intersect in `0`.

Two nested Zorn arguments, both carried out in `DartLean/Slop/Radicals/MSystem.lean`: (i) an ideal
    maximal
with respect to being disjoint from an m-system is prime, so a nonzero `x` in a semiprime ring is
avoided by some prime `P` (the m-system `x, x r₀ x, …` built by `exists_isMSystem_of_semiprime`
stays away from `0`); (ii) every prime ideal contains a minimal prime
(`exists_isMinimalPrimeIdeal_le`), and that minimal prime `Q ≤ P` also avoids `x`. -/
theorem eq_zero_of_mem_minimalPrimes
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) {x : R}
    (hx : ∀ P : TwoSidedIdeal R, Minimal IsPrimeIdeal P → x ∈ P) : x = 0 :=
  eq_zero_of_semiprime_of_mem_minimalPrimes hsemi hx

end T42

variable {R : Type*} [Ring R]

/-- DART `LOG_000042`: "ring is reduced <==> ring is 2-primal AND ring is semiprime".

`P10` is `IsReduced R`, `P34` is "every minimal prime two-sided ideal is completely prime"
(2-primal) and `P11` is the elementwise form of semiprimeness, `a R a = 0 → a = 0`.

* Reduced ⟹ semiprime is immediate (take `r = 1`).
* Reduced ⟹ 2-primal (`T42.isCompletelyPrime_of_isReduced`) goes through reduced ⟹
  semicommutative ⟹ 2-primal, i.e. `T195`.
* (2-primal ∧ semiprime) ⟹ reduced (`T42.eq_zero_of_mem_minimalPrimes`) is "the prime radical
  of a semiprime ring is `0`". Both rest on the prime-radical machinery for noncommutative
  rings developed in `T147`. -/
@[dart_ring_theorem]
theorem T42 : P10 R ↔ P34 R ∧ P11 R := by
  dsimp [P10, P11, P34]
  constructor
  · intro hred
    refine ⟨fun P hP ↦ T42.isCompletelyPrime_of_isReduced hP, fun a ha ↦ ?_⟩
    -- semiprime: `a * 1 * a = 0` says `a ^ 2 = 0`.
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    simpa [pow_two] using ha 1
  · rintro ⟨h2p, hsemi⟩
    refine ⟨fun x hx ↦ ?_⟩
    exact T42.eq_zero_of_mem_minimalPrimes hsemi
      (fun P hP ↦ DartLean.mem_of_isNilpotent (h2p P hP) hx)

end DartLean
