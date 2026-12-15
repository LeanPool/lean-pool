/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P130.Def
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # Database of Ring Theory logic entry 000284 -/

@[expose] public section

namespace DartLean

/-- In a Dedekind domain every nonzero prime has height exactly `1`: it is `> ⊥` (so height `≥ 1`)
and every prime strictly below it is `⊥`, since a nonzero prime is maximal (`DimensionLEOne`). -/
theorem Ideal.height_eq_one_of_ne_bot {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsPrime] (h : P ≠ ⊥) : P.height = 1 := by
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, Ideal.height_le_iff]
    intro q hq hqP
    have hq0 : q = ⊥ := by
      by_contra hq0
      have hqmax := Ring.DimensionLEOne.maximalOfPrime hq0 hq
      exact (ne_of_lt hqP) (hqmax.eq_of_le hP.ne_top hqP.le)
    subst hq0
    simp
  · have hbot : (⊥ : Ideal R) < P := lt_of_le_of_ne bot_le (Ne.symm h)
    have := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    simpa using this

variable {R : Type*} [Ring R]

/-- DART `LOG_000284`: *"ring is Dedekind domain `===>` ring is Krull domain"*.

`P111` is Mathlib's `IsDedekindDomain` (Noetherian, dimension `≤ 1`, integrally closed domain);
`P130` is DART's three Krull conditions spelled out in
`DartLean/Slop/RingProperties/P130/Def.lean`. Both are `commutative_only` and symmetric, so no
sidedness is involved.

**Proof of the three conditions.**

1. A height-one prime `P` is nonzero (`Ideal.ne_bot_of_height_eq_one`), and the localization of a
   Dedekind domain at a nonzero prime is a DVR
   (`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`).
2. `R = ⋂_P R_P` via the *denominator ideal* `D = {d | d * x ∈ R}` of `x ∈ Frac R`: if `x ∉ R`
   then `1 ∉ D`, so `D` sits inside a maximal ideal `m`; `D` contains a nonzero denominator of
   `x`, so `m ≠ ⊥` and hence `m` has height `1` (helper above); but the hypothesis at `m` gives a
   denominator `t ∉ m` of `x`, i.e. `t ∈ D ≤ m` — a contradiction. (Note this handles the field
   case, where there are *no* height-one primes, uniformly: then `D ≠ ⊤` still forces a maximal
   ideal `m ≠ ⊥`, which is impossible in a field, so `x ∈ R`.)
3. Every height-one prime containing `r ≠ 0` is a *minimal* prime over `span {r}` (a prime between
   `span {r}` and it is nonzero, hence maximal, hence equal to it), and a Noetherian ring has only
   finitely many minimal primes over an ideal
   (`Ideal.finite_minimalPrimes_of_isNoetherianRing`). -/
@[dart_ring_theorem]
theorem T284 : P111 R → P130 R := by
  dsimp [P111, P130]
  rintro ⟨hcomm, hded⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsDedekindDomain R := hded
  refine ⟨hcomm, inferInstance, ?_, ?_, ?_⟩
  · -- (1) the localization at a height-one prime is a DVR
    intro P hP hht
    have : P.IsPrime := hP
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R
      (Ideal.ne_bot_of_height_eq_one hht) _
  · -- (2) `R` is the intersection of these localizations inside `Frac R`
    intro x hx
    by_contra hcon
    push Not at hcon
    set f := algebraMap R (FractionRing R) with hf
    set D : Ideal R :=
      { carrier := {d : R | ∃ r : R, x * f d = f r}
        add_mem' := by
          rintro b c ⟨rb, hb⟩ ⟨rc, hc⟩
          exact ⟨rb + rc, by rw [map_add, mul_add, hb, hc, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c b ⟨rb, hb⟩
          refine ⟨c * rb, ?_⟩
          rw [smul_eq_mul, map_mul, ← mul_assoc, mul_comm x (f c), mul_assoc, hb, map_mul] }
      with hD
    have hmemD : ∀ d : R, d ∈ D ↔ ∃ r : R, x * f d = f r := fun d ↦ Iff.rfl
    have hDtop : D ≠ ⊤ := by
      intro htop
      obtain ⟨r, hr⟩ := (hmemD 1).mp (htop ▸ Submodule.mem_top)
      exact hcon r (by simpa using hr.symm)
    obtain ⟨m, hm, hDm⟩ := Ideal.exists_le_maximal D hDtop
    -- `D` contains a nonzero denominator of `x`, so `m ≠ ⊥`.
    set s : nonZeroDivisors R := (IsLocalization.sec (nonZeroDivisors R) x).2 with hs
    have hsD : (s : R) ∈ D := ⟨_, IsLocalization.sec_spec (nonZeroDivisors R) x⟩
    have hm0 : m ≠ ⊥ := by
      intro h0
      exact nonZeroDivisors.coe_ne_zero s (by simpa [h0] using hDm hsD)
    have _ : m.IsPrime := hm.isPrime
    obtain ⟨b, t, htm, hteq⟩ := hx m inferInstance (Ideal.height_eq_one_of_ne_bot hm0)
    exact htm (hDm ⟨b, hteq⟩)
  · -- (3) a nonzero element lies in only finitely many height-one primes
    intro r hr
    refine Set.Finite.subset
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {r})) ?_
    rintro P ⟨hP, hht, hrP⟩
    refine ⟨⟨hP, (Ideal.span_singleton_le_iff_mem _).mpr hrP⟩, ?_⟩
    rintro q ⟨hq, hqr⟩ hqP
    have hrq : r ∈ q := hqr (Ideal.mem_span_singleton_self r)
    have hq0 : q ≠ ⊥ := fun h0 ↦ hr (by simpa [h0] using hrq)
    have hqmax := Ring.DimensionLEOne.maximalOfPrime hq0 hq
    exact le_of_eq (hqmax.eq_of_le hP.ne_top hqP).symm

end DartLean
