/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import LeanPool.Dart.Proofs.RingProperties.P9.Def

/-! # Database of Ring Theory logic entry 000064 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000064`: "ring is domain <==> ring is 2-primal AND ring is prime".

All three properties are `SymmetricRingProperty`s, so no `.left` is needed.

**DaRT's nontriviality convention.** The zero ring has no minimal primes and satisfies the
elementwise primeness predicate, so `P34` and `P9` both hold there. `P8` requires
`Nontrivial R`. The explicit hypothesis is needed for the reverse implication, and the forward
implication obtains it from `IsDomain R`.

(The alternative repair is to build nonzero-ness into `PROP_000009` itself — Lam, *A First
Course in Noncommutative Rings*, §10 defines a prime ring to be a nonzero ring in which `(0)`
is a prime ideal — but that would change `P9` for every other theorem and ring fact stated
against it, so the hypothesis is carried here instead.)

Forward: in a domain, `⊥` is a prime two-sided ideal, so any *minimal* prime `P` satisfies
`P ≤ ⊥`, i.e. `P = ⊥`, which is completely prime because `R` has no zero divisors; and primeness
of `R` follows by taking `r = 1` in `∀ r, a * r * b = 0`.

Backward: primeness of `R` says exactly that `⊥` is a prime two-sided ideal (properness is where
`Nontrivial R` is used), and `⊥` is trivially a minimal one, so 2-primality makes `⊥` completely
prime, i.e. `R` has no zero divisors. -/
@[dart_ring_theorem]
theorem T64 [Nontrivial R] : P8 R ↔ P34 R ∧ P9 R := by
  dsimp [P8, P34, P9]
  constructor
  · intro h
    -- `⊥` is a prime two-sided ideal of a domain.
    have hbot_prime : IsPrimeIdeal (⊥ : TwoSidedIdeal R) := by
      refine ⟨fun htop => ?_, fun a b hab => ?_⟩
      · have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := htop ▸ trivial
        rw [TwoSidedIdeal.mem_bot] at h1
        exact one_ne_zero h1
      · have hab1 := hab 1
        rw [TwoSidedIdeal.mem_bot, mul_one] at hab1
        rcases mul_eq_zero.mp hab1 with h1 | h1
        · exact Or.inl (by rw [TwoSidedIdeal.mem_bot]; exact h1)
        · exact Or.inr (by rw [TwoSidedIdeal.mem_bot]; exact h1)
    refine ⟨fun P hP => ⟨fun htop => ?_, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩
    · -- A minimal prime is proper.
      refine hP.1.1 ((TwoSidedIdeal.one_mem_iff P).mp ?_)
      rw [← TwoSidedIdeal.mem_asIdeal, htop]
      trivial
    · -- A minimal prime is below `⊥`, hence equal to it, hence completely prime.
      have hPle : P ≤ ⊥ := hP.2 hbot_prime bot_le
      have h0 : a * b = 0 := by
        have := hPle (TwoSidedIdeal.mem_asIdeal.mp hab)
        rwa [TwoSidedIdeal.mem_bot] at this
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact Or.inl (by rw [h1]; exact TwoSidedIdeal.zero_mem P)
      · exact Or.inr (by rw [h1]; exact TwoSidedIdeal.zero_mem P)
    · have := hab 1
      rw [mul_one] at this
      exact mul_eq_zero.mp this
  · rintro ⟨h34, h9⟩
    -- `Nontrivial R` is exactly the ingredient DART's rule is missing; see the docstring and
    have hbot_prime : IsPrimeIdeal (⊥ : TwoSidedIdeal R) := by
      refine ⟨fun htop => ?_, fun a b hab => ?_⟩
      · have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := htop ▸ trivial
        rw [TwoSidedIdeal.mem_bot] at h1
        exact one_ne_zero h1
      · have := h9 a b fun r => by
          have := hab r
          rwa [TwoSidedIdeal.mem_bot] at this
        rcases this with h1 | h1
        · exact Or.inl (by rw [TwoSidedIdeal.mem_bot]; exact h1)
        · exact Or.inr (by rw [TwoSidedIdeal.mem_bot]; exact h1)
    have hmin : Minimal IsPrimeIdeal (⊥ : TwoSidedIdeal R) :=
      ⟨hbot_prime, fun _ _ _ => bot_le⟩
    have hcp := h34 ⊥ hmin
    have hnzd : NoZeroDivisors R := by
      refine ⟨fun {a b} hab => ?_⟩
      have := hcp.mem_or_mem (show a * b ∈ (⊥ : TwoSidedIdeal R).asIdeal by
        rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_bot]; exact hab)
      rcases this with h1 | h1
      · exact Or.inl (by rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_bot] at h1)
      · exact Or.inr (by rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_bot] at h1)
    exact NoZeroDivisors.to_isDomain R

end DartLean
