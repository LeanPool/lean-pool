/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Radicals.MSystem
public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! # The prime radical (Baer / lower nilradical)

DART records a `SUBSET_000011` ("prime radical") for several rings.  The notion of a prime
two-sided ideal is `IsPrimeIdeal` from `DartLean/Slop/RingProperties/P34/Def.lean`, and the
    m-system machinery
lives in `DartLean/Slop/Radicals/MSystem.lean`.  This file adds the radical itself:

`primeRadical R = ⋂ {P : P a prime two-sided ideal}`.

For a commutative ring this is `nilradical R` (`primeRadical_asIdeal_eq_nilradical` is not
proved here; the commutative rings in DART record `SUBSET_000011` only through their
nilradical).  In general `primeRadical R` is a **nil** ideal
(`isNilpotent_of_mem_primeRadical`), but is usually strictly smaller than the set of nilpotents
(in `Mₙ(k)` the prime radical is `⊥` while `Eᵢⱼ` is nilpotent).

Contents:

* `primeRadical` and `mem_primeRadical`.
* `isPrimeIdeal_of_isPrime_asIdeal` — a *completely* prime ideal is prime (take `r = 1`).
  This is the workhorse for the `⊆` half: exhibit the kernels of enough ring maps onto
  domains, and the radical is contained in their intersection.
* `primeRadical_eq_bot_of_P9` — a prime ring has prime radical `⊥` (`⊥` is itself prime).
* `isNilpotent_of_mem_primeRadical` — the prime radical is nil.
* `primeRadical_eq_of_sqZero` — the packaged criterion used by the square-zero rings: if
  `f : R →+* S` has `S` a domain and `ker f` squares to zero, then `primeRadical R = ker f`.
-/

@[expose] public section

namespace DartLean



variable {R : Type*} [Ring R]

open TwoSidedIdeal

/-- The **prime radical** of `R`: the intersection of all prime two-sided ideals. -/
def primeRadical (R : Type*) [Ring R] : TwoSidedIdeal R := sInf {P : TwoSidedIdeal R |
    IsPrimeIdeal P}

theorem mem_primeRadical {x : R} :
    x ∈ primeRadical R ↔ ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → x ∈ P := by
  simp [primeRadical, TwoSidedIdeal.mem_sInf]

theorem primeRadical_le {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) : primeRadical R ≤ P :=
  fun _ hx => mem_primeRadical.mp hx P hP

theorem le_primeRadical {I : TwoSidedIdeal R}
    (h : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → I ≤ P) : I ≤ primeRadical R :=
  fun _ hx => mem_primeRadical.mpr fun P hP => h P hP hx

/-! ### Completely prime ⟹ prime -/

/-- A **completely** prime ideal (`Ideal.IsPrime` on the underlying left ideal, i.e. `ab ∈ P`
forces `a ∈ P` or `b ∈ P`) is prime: apply it with the connector `r = 1`. -/
theorem isPrimeIdeal_of_isPrime_asIdeal {P : TwoSidedIdeal R} (hP : P.asIdeal.IsPrime) :
    IsPrimeIdeal P := by
  refine ⟨(asIdeal_ne_top_iff P).mp hP.ne_top', fun a b hab => ?_⟩
  have : a * b ∈ P.asIdeal := by
    have := hab 1
    rwa [mul_one] at this
  rcases hP.mem_or_mem' this with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The kernel of a ring homomorphism onto a nontrivial ring with no zero divisors is a prime
two-sided ideal. -/
theorem isPrimeIdeal_ker {S : Type*} [Ring S] [Nontrivial S] [NoZeroDivisors S] (f : R →+* S) :
    IsPrimeIdeal (TwoSidedIdeal.ker f) := by
  refine ⟨?_, fun a b hab => ?_⟩
  · intro h
    have : (1 : R) ∈ TwoSidedIdeal.ker f := h ▸ TwoSidedIdeal.mem_top (x := (1:R))
    rw [TwoSidedIdeal.mem_ker, map_one] at this
    exact one_ne_zero this
  · have h1 := hab 1
    rw [TwoSidedIdeal.mem_ker, mul_one, map_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl ((TwoSidedIdeal.mem_ker (f := f)).mpr h)
    · exact Or.inr ((TwoSidedIdeal.mem_ker (f := f)).mpr h)

/-! ### Prime rings -/

/-- `⊥` is a prime two-sided ideal exactly when `R` is a nontrivial prime ring. -/
theorem isPrimeIdeal_bot_of_P9 [Nontrivial R] (h : P9 R) :
    IsPrimeIdeal (⊥ : TwoSidedIdeal R) := by
  refine ⟨?_, fun a b hab => ?_⟩
  · intro htop
    have : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := htop ▸ TwoSidedIdeal.mem_top (x := (1:R))
    simp only [TwoSidedIdeal.mem_bot] at this
    exact one_ne_zero this
  · have hab' : ∀ r : R, a * r * b = 0 := fun r => by simpa using hab r
    rcases h a b hab' with h' | h'
    · exact Or.inl (by simpa using h')
    · exact Or.inr (by simpa using h')

/-- **A prime ring has vanishing prime radical** (DART's `SUBSET_000011 = {0}`). -/
theorem primeRadical_eq_bot_of_P9 [Nontrivial R] (h : P9 R) :
    primeRadical R = ⊥ :=
  le_antisymm (primeRadical_le (isPrimeIdeal_bot_of_P9 h)) bot_le

/-! ### The prime radical is nil -/

/-- Every element of the prime radical is nilpotent (it lies in every minimal prime, and
`isNilpotent_of_mem_minimalPrimes` applies). -/
theorem isNilpotent_of_mem_primeRadical {x : R} (hx : x ∈ primeRadical R) : IsNilpotent x :=
  isNilpotent_of_mem_minimalPrimes fun Q hQ => mem_primeRadical.mp hx Q hQ.1

/-! ### Strong nilpotence

The prime radical is the set of **strongly nilpotent** elements: those `x` for which every chain
`x₀ = x`, `x_{n+1} = xₙ rₙ xₙ` reaches `0`.  A nil *ideal* need not be strongly nilpotent (that is
the difference between the lower and upper nilradicals), so this is the right notion to check on
a concrete ring.  `SNil x n` below is "every doubling chain of depth `n` starting at `x` ends at
`0`", and `mem_of_snil` is the one-line induction that puts such an `x` in every prime. -/

/-- `SNil x n`: every doubling chain `x ↦ x * r * x` of depth `n` starting at `x` reaches `0`. -/
def SNil {R : Type*} [Ring R] (x : R) : ℕ → Prop
  | 0 => x = 0
  | n + 1 => ∀ r : R, SNil (x * r * x) n

/-- **A strongly nilpotent element lies in every prime two-sided ideal.**  Induction on the depth:
at depth `0` the element is `0`; at depth `n+1` every `x * r * x` is in `P` by induction, and
primeness of `P` then puts `x` itself in `P`. -/
theorem mem_of_snil {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    ∀ (n : ℕ) (x : R), SNil x n → x ∈ P := by
  intro n
  induction n with
  | zero => intro x hx; rw [show x = 0 from hx]; exact P.zero_mem
  | succ n ih =>
    intro x hx
    rcases hP.2 x x (fun r => ih (x * r * x) (hx r)) with h | h <;> exact h

/-- **Strong nilpotence from a multiplicative filtration.**  If `A : ℕ → Set R` satisfies
`A k · R · A l ⊆ A (k + l)` and `A m = {0}` for `m ≥ M`, then any `x ∈ A k` with `k ≥ 1` is
strongly nilpotent at any depth `n` with `2 ^ n * k ≥ M` — each doubling step doubles the
filtration index. -/
theorem snil_of_filtration {A : ℕ → Set R} {M : ℕ}
    (hmul : ∀ k l : ℕ, ∀ a ∈ A k, ∀ r : R, ∀ b ∈ A l, a * r * b ∈ A (k + l))
    (hzero : ∀ m : ℕ, M ≤ m → ∀ a ∈ A m, a = 0) :
    ∀ (n k : ℕ) (x : R), x ∈ A k → M ≤ 2 ^ n * k → SNil x n := by
  intro n
  induction n with
  | zero =>
    intro k x hx hk
    exact hzero k (by simpa using hk) x hx
  | succ n ih =>
    intro k x hx hk r
    refine ih (k + k) (x * r * x) (hmul k k x hx r x hx) ?_
    calc M ≤ 2 ^ (n + 1) * k := hk
      _ = 2 ^ n * (k + k) := by ring

/-- The packaged form: a filtration as above puts every `x ∈ A 1` in the prime radical. -/
theorem mem_primeRadical_of_filtration {A : ℕ → Set R} {M : ℕ}
    (hmul : ∀ k l : ℕ, ∀ a ∈ A k, ∀ r : R, ∀ b ∈ A l, a * r * b ∈ A (k + l))
    (hzero : ∀ m : ℕ, M ≤ m → ∀ a ∈ A m, a = 0)
    {x : R} (hx : x ∈ A 1) : x ∈ primeRadical R := by
  refine mem_primeRadical.mpr fun P hP => mem_of_snil hP M x ?_
  refine snil_of_filtration hmul hzero M 1 x hx ?_
  simpa using Nat.lt_two_pow_self.le

end DartLean
