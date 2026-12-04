/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P114.Def
public import LeanPool.Dart.Proofs.RingProperties.P130.Def
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor

/-! # Database of Ring Theory logic entry 000394 -/

@[expose] public section

namespace DartLean

namespace T394

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- In a domain with well-founded divisibility (in particular a UFD), the prime ideal generated
by a prime element has height exactly one: it is nonzero, and any prime strictly below it is `⊥`
because otherwise a nonzero element of it would be divisible by every power of `p`. -/
theorem height_span_singleton_of_prime {p : R} (hp : Prime p) :
    (Ideal.span {p}).height = 1 := by
  have hPp : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  refine le_antisymm ?_ (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero))
  have hcast : ((1 : ℕ) : ℕ∞) = 1 := Nat.cast_one
  rw [← hcast, Ideal.height_le_iff]
  intro q hq hlt
  have hq' : q = ⊥ := by
    by_contra hqb
    obtain ⟨x, hxq, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hqb
    have hpq : p ∉ q := fun h ↦
      hlt.not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    have H : ∀ n : ℕ, ∀ y ∈ q, p ^ n ∣ y := by
      intro n
      induction n with
      | zero => intro y _; simp
      | succ n ih =>
        intro y hy
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hlt.le hy)
        have hz : z ∈ q := (hq.mem_or_mem hy).resolve_left hpq
        obtain ⟨w, rfl⟩ := ih z hz
        exact ⟨w, by ring⟩
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left hp hx0
    exact hn (H (n + 1) x hxq)
  subst hq'
  simp

/-- Condition (1) of Krull: the localization of a UFD at a height-one prime is a DVR. -/
theorem isDiscreteValuationRing_atPrime (P : Ideal R) (hP : P.IsPrime) (hht : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  have : P.IsPrime := hP
  obtain ⟨p, hpmem, hpp⟩ := hP.exists_mem_prime_of_ne_bot (Ideal.ne_bot_of_height_eq_one hht)
  have hPeq : P = Ideal.span {p} := Ideal.eq_span_singleton_of_height_eq_one hht hpmem hpp
  set S := Localization.AtPrime P with hS
  set q : S := algebraMap R S p with hqdef
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
  have hq0 : q ≠ 0 := fun h ↦ hpp.ne_zero (hinj (by rw [map_zero, ← hqdef]; exact h))
  have hmax : Ideal.span {q} = IsLocalRing.maximalIdeal S := by
    have hcg : Ideal.map (algebraMap R S) P = Ideal.map (algebraMap R S) (Ideal.span {p}) :=
      congrArg _ hPeq
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P S, hcg, Ideal.map_span]
    simp [hqdef]
  have hqprime : Prime q := by
    rw [← Ideal.span_singleton_prime hq0, hmax]
    exact (IsLocalRing.maximalIdeal.isMaximal S).isPrime
  have key : ∀ a : S, Irreducible a → Associated q a := by
    intro a ha
    have hamem : a ∈ Ideal.span {q} := by
      rw [hmax]
      exact (IsLocalRing.mem_maximalIdeal a).mpr ha.not_isUnit
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hamem
    have hcu : IsUnit c := (ha.isUnit_or_isUnit hc).resolve_left hqprime.not_isUnit
    exact ⟨hcu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  exact IsDiscreteValuationRing.of_ufd_of_unique_irreducible ⟨q, hqprime.irreducible⟩
    fun _ _ ha hb ↦ (key _ ha).symm.trans (key _ hb)

/-- Condition (2) of Krull: an element of `Frac R` lying in every localization at a height-one
prime already lies in `R`. -/
theorem exists_algebraMap_eq (x : FractionRing R)
    (hx : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → ∃ a s : R, s ∉ P ∧
      x * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a) :
    ∃ r : R, algebraMap R (FractionRing R) r = x := by
  by_cases hden : IsUnit (IsFractionRing.den R x : R)
  · exact IsFractionRing.isInteger_of_isUnit_den hden
  · exfalso
    set a := IsFractionRing.num R x with ha
    set b := ((IsFractionRing.den R x : R)) with hb
    have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero _
    obtain ⟨u, huirr, hudvd⟩ := WfDvdMonoid.exists_irreducible_factor hden hb0
    have hup : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp huirr
    obtain ⟨c, s, hs, heq⟩ := hx (Ideal.span {u})
      ((Ideal.span_singleton_prime hup.ne_zero).mpr hup) (height_span_singleton_of_prime hup)
    have hxb : x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a :=
      IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
    have hmul : algebraMap R (FractionRing R) (a * s) = algebraMap R (FractionRing R) (c * b) := by
      rw [map_mul, map_mul, ← hxb, ← heq]; ring
    have has : a * s = c * b := (IsFractionRing.injective R (FractionRing R)) hmul
    have hua : u ∣ a := by
      have h1 : u ∣ a * s := has ▸ Dvd.dvd.mul_left hudvd c
      refine (hup.dvd_or_dvd h1).resolve_right fun hus ↦ hs ?_
      exact Ideal.mem_span_singleton.mpr hus
    exact huirr.not_isUnit (IsFractionRing.num_den_reduced R x hua hudvd)

/-- Condition (3) of Krull: a nonzero element of a UFD lies in only finitely many height-one
primes, since each such prime is generated by one of its finitely many prime factors. -/
theorem finite_height_one_primes {r : R} (hr : r ≠ 0) :
    {P : Ideal R | P.IsPrime ∧ P.height = 1 ∧ r ∈ P}.Finite := by
  classical
  refine Set.Finite.subset
    (Set.Finite.image (fun p : R ↦ Ideal.span {p})
      (UniqueFactorizationMonoid.factors r).toFinset.finite_toSet) ?_
  rintro P ⟨hP, hht, hrP⟩
  have : P.IsPrime := hP
  have hprod : (UniqueFactorizationMonoid.factors r).prod ∈ P :=
    P.mem_of_dvd (UniqueFactorizationMonoid.factors_prod hr).symm.dvd hrP
  obtain ⟨p, hpmem, hpP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hprod
  refine ⟨p, by simpa using hpmem, ?_⟩
  exact (Ideal.eq_span_singleton_of_height_eq_one hht hpP
    (UniqueFactorizationMonoid.prime_of_factor p hpmem)).symm

end T394

variable {R : Type*} [Ring R]

/-- DART `LOG_000394`: "ring is unique factorization domain ===> ring is Krull domain".

`P114` is `IsDomain R ∧ UniqueFactorizationMonoid R`; `P130` (see
`DartLean/Slop/RingProperties/P130/Def.lean`) is DART's three Krull conditions: (1) the
localization at every height-one prime is a DVR, (2) `R` is the intersection of those
localizations inside `Frac R`, (3) every nonzero element lies in only finitely many height-one
primes. Both properties are `commutative_only` and symmetric, so no sidedness is involved.

The implication is classical (Bourbaki, *Commutative Algebra* VII §3; Matsumura,
*Commutative Ring Theory* Thm. 20.1: every UFD is a Krull domain). The three conditions are
proved in the `T394` namespace above. -/
@[dart_ring_theorem]
theorem T394 : P114 R → P130 R := by
  dsimp [P114, P130]
  rintro ⟨hcomm, hdom, hufm⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hcomm, hdom, T394.isDiscreteValuationRing_atPrime,
    T394.exists_algebraMap_eq, fun _ hr ↦ T394.finite_height_one_primes hr⟩

end DartLean
