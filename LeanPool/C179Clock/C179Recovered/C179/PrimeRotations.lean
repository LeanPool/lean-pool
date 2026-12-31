/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.RateSieve
public import LeanPool.C179Clock.C179Recovered.C179.ClockSieve

/-! # Prime Rotations

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open A62U5.RoundTwo
variable {B K : Type*} [Field B] [Field K] [Algebra B K] [CharZero B]
/-- Acquires the four private rotations used by the overlapping-quartet
sieve from prime power-class tests on the twelve underlying radicands.
The upstream finite Kummer argument handles composite q. -/
theorem pivot_rotations_from_primes {m q : ℕ} (hq : 1 < q) (cop : m.Coprime q)
    (X : Cell → B) (W : Cell → K) (xn : ∀ j, X j ≠ 0)
    (wp : ∀ j, W j ^ q = algebraMap B K (X j)) (z : B) (zp : IsPrimitiveRoot z q)
    (gen : Algebra.adjoin B (Set.range W) = ⊤)
    (test : ∀ p : ℕ, p.Prime → p ∣ q → Detects X p) :
    PivotRotations (fun i => W i^m) ((algebraMap B K z)^m) := by
  let Z := algebraMap B K z
  have pm : Z^m ≠ 1 := by
    intro h
    have d := ((zp.map_of_injective (algebraMap B K).injective).pow_eq_one_iff_dvd m).mp h
    exact hq.ne' (Nat.eq_one_of_dvd_coprimes cop d (dvd_refl q))
  refine ⟨pow_ne_zero _ ((_root_.map_ne_zero (algebraMap B K)).mpr (zp.ne_zero (Nat.ne_zero_of_lt
    hq))),pm,?_⟩
  intro i
  let v (j : Cell) : Fin q := if j=piv i then ⟨1,hq⟩ else ⟨0,Nat.zero_lt_of_lt hq⟩
  obtain ⟨σ,act⟩ := rotations_from_prime_tests (Nat.zero_lt_of_lt hq) X W xn wp z zp gen test v
  refine ⟨σ.toRingEquiv,?_,?_,?_⟩
  · change σ (Z^m)=Z^m;rw [map_pow,show σ Z=Z from σ.commutes z]
  · change σ (W (piv i)^m)=Z^m*W (piv i)^m;simp [map_pow,act,v,Z,mul_pow]
  · intro k hk;change σ (W k^m)=W k^m;simp [map_pow,act,v,hk]
theorem prime_class_no_trace {m q : ℕ} (hq : 1 < q) (hm : 0 < m) (cop : m.Coprime q)
    (X : Cell → B) (W : Cell → K) (xn : ∀ j, X j ≠ 0)
    (wp : ∀ j, W j ^ q = algebraMap B K (X j)) (z : B) (zp : IsPrimitiveRoot z q)
    (gen : Algebra.adjoin B (Set.range W) = ⊤)
    (test : ∀ p : ℕ, p.Prime → p ∣ q → Detects X p)
    (ι : K →+* ℂ) (a : Cell → ℝ) (ha : StrictMono a)
    (ev : ∀ i, ι (W i)=((Real.exp (a i/q) : ℝ) : ℂ)) (h τ : ℝ) :
    ¬ fourRowTrace (fun i => Real.cosh (((m:ℝ)/q)*a i+h)) τ := by
  apply excludes_shifted_trace
  apply exp_pivots_nonsingular (fun i => W i^m) _ (pivot_rotations_from_primes hq cop X W xn wp z
    zp gen test) ι _ (by positivity) a ha
  intro i
  simp only [map_pow,ev,←Complex.ofReal_pow,Complex.ofReal_inj,←Real.exp_natCast_mul]
  congr 1;ring
end C179
