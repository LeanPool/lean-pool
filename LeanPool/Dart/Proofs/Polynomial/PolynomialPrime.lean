/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import Mathlib.Algebra.Polynomial.Degree.Support

/-! # Prime ideals of a noncommutative polynomial ring

This file develops,
for a general (possibly noncommutative) ring `R` and the notion `IsPrimeIdeal` of
`DartLean/Slop/RingProperties/P34/Def.lean`:

* `twoSidedPolynomialIdeal P` — the two-sided ideal `P[X] ⊆ R[X]` of polynomials with all
    coefficients
  in `P`;
* `isPrimeIdeal_twoSidedPolynomialIdeal` — `P` prime `⟹` `P[X]` prime;
* `isPrime_asIdeal_twoSidedPolynomialIdeal` — `P` *completely* prime `⟹` `P[X]` completely prime
  (i.e. `R/P` a domain `⟹` `(R/P)[X]` a domain);
* `isPrimeIdeal_comap_C` — the contraction of a prime of `R[X]` along the constants `C` is prime;
* `minimalPrime_polynomial` — **every minimal prime `Q` of `R[X]` is of the form `P[X]` for
  `P = C⁻¹(Q)` a minimal prime of `R`.**

The last item is the minimal-prime correspondence usually quoted from Shin (1973) / Kwak (2003)
via Amitsur's `P(R[X]) = P(R)[X]`; note that in the direction needed here it requires *no*
Zorn's-lemma argument at all: minimality of `Q` is what forces `Q = P[X]`, and it then also
forces `P` minimal by pulling any smaller prime `P' ≤ P` back up to `P'[X] ≤ Q`.

Used by `DartLean/Slop/RingProperties/P34/Meta.lean` (`MP12_P34`: 2-primal passes to `R[X]`).
-/

@[expose] public section

namespace DartLean

open Polynomial



variable {R : Type*} [Ring R]

/-- `P[X]`: the two-sided ideal of `R[X]` consisting of the polynomials all of whose
coefficients lie in the two-sided ideal `P` of `R`. -/
noncomputable def twoSidedPolynomialIdeal (P : TwoSidedIdeal R) : TwoSidedIdeal R[X] :=
  TwoSidedIdeal.mk' {f : R[X] | ∀ n, f.coeff n ∈ P}
    (fun n => by simp)
    (fun hx hy n => by simpa using P.add_mem (hx n) (hy n))
    (fun hx n => by simpa using P.neg_mem (hx n))
    (fun {x y} hy n => by
      rw [Polynomial.coeff_mul]
      exact sum_mem fun p _ => P.mul_mem_left _ _ (hy p.2))
    (fun {x y} hx n => by
      rw [Polynomial.coeff_mul]
      exact sum_mem fun p _ => P.mul_mem_right _ _ (hx p.1))

@[simp]
theorem mem_twoSidedPolynomialIdeal {P : TwoSidedIdeal R} {f : R[X]} :
    f ∈ twoSidedPolynomialIdeal P ↔ ∀ n, f.coeff n ∈ P := by
  simp [twoSidedPolynomialIdeal]

theorem C_mem_twoSidedPolynomialIdeal {P : TwoSidedIdeal R} {a : R} :
    C a ∈ twoSidedPolynomialIdeal P ↔ a ∈ P := by
  rw [mem_twoSidedPolynomialIdeal]
  refine ⟨fun h => by simpa using h 0, fun h n => ?_⟩
  rcases n with _ | n
  · simpa using h
  · simp

theorem twoSidedPolynomialIdeal_mono {P Q : TwoSidedIdeal R} (h : P ≤ Q) :
    twoSidedPolynomialIdeal P ≤ twoSidedPolynomialIdeal Q :=
  fun _ hf => mem_twoSidedPolynomialIdeal.2 fun n => h (mem_twoSidedPolynomialIdeal.1 hf n)

theorem twoSidedPolynomialIdeal_le_twoSidedPolynomialIdeal {P Q : TwoSidedIdeal R} :
    twoSidedPolynomialIdeal P ≤ twoSidedPolynomialIdeal Q ↔ P ≤ Q := by
  refine ⟨fun h a ha => ?_, twoSidedPolynomialIdeal_mono⟩
  exact C_mem_twoSidedPolynomialIdeal.1 (h (C_mem_twoSidedPolynomialIdeal.2 ha))

theorem twoSidedPolynomialIdeal_ne_top {P : TwoSidedIdeal R} (hP : P ≠ ⊤) :
    twoSidedPolynomialIdeal P ≠ ⊤ := by
  intro h
  refine hP ((TwoSidedIdeal.one_mem_iff P).1 ?_)
  have h1 : (1 : R[X]) ∈ twoSidedPolynomialIdeal P := (TwoSidedIdeal.one_mem_iff _).2 h
  simpa using mem_twoSidedPolynomialIdeal.1 h1 0

/-! ### The top-degree coefficient outside `P` -/

/-- If `f ∉ P[X]` there is a largest index `i` with `f.coeff i ∉ P`: every strictly later
coefficient lies in `P`. -/
theorem exists_top_coeff_notMem {P : TwoSidedIdeal R} {f : R[X]} (hf : f ∉ twoSidedPolynomialIdeal
    P) :
    ∃ i, f.coeff i ∉ P ∧ ∀ k, i < k → f.coeff k ∈ P := by
  classical
  rw [mem_twoSidedPolynomialIdeal] at hf
  push Not at hf
  obtain ⟨n, hn⟩ := hf
  set S : Finset ℕ := f.support.filter (fun m => f.coeff m ∉ P) with hS
  have hmem : ∀ m : ℕ, f.coeff m ∉ P → m ∈ S := by
    intro m hm
    simp only [hS, Finset.mem_filter, Polynomial.mem_support_iff]
    exact ⟨fun h0 => hm (h0 ▸ P.zero_mem), hm⟩
  have hne : S.Nonempty := ⟨n, hmem n hn⟩
  refine ⟨S.max' hne, ?_, fun k hk => ?_⟩
  · have := S.max'_mem hne
    simp only [hS, Finset.mem_filter] at this
    exact this.2
  · by_contra hc
    exact absurd (S.le_max' k (hmem k hc)) (not_le.2 hk)

/-- The `(i + j)`-th coefficient of `f * g` agrees, modulo `P`, with `f.coeff i * g.coeff j`,
provided all later coefficients of `f` and of `g` lie in `P`. -/
theorem coeff_mul_sub_mem {P : TwoSidedIdeal R} {f g : R[X]} {i j : ℕ}
    (hf : ∀ k, i < k → f.coeff k ∈ P) (hg : ∀ l, j < l → g.coeff l ∈ P) :
    (f * g).coeff (i + j) - f.coeff i * g.coeff j ∈ P := by
  classical
  have hij : ((i, j) : ℕ × ℕ) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.2 rfl
  rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hij]
  simp only [add_sub_cancel_left]
  refine sum_mem fun p hp => ?_
  obtain ⟨hpne, hpmem⟩ := Finset.mem_erase.1 hp
  have hsum : p.1 + p.2 = i + j := Finset.mem_antidiagonal.1 hpmem
  rcases lt_trichotomy p.1 i with h | h | h
  · have : j < p.2 := by omega
    exact P.mul_mem_left _ _ (hg _ this)
  · exact absurd (Prod.ext h (by omega)) hpne
  · exact P.mul_mem_right _ _ (hf _ h)

/-! ### `P[X]` is prime / completely prime -/

/-- If `P` is a prime two-sided ideal of `R`, then `P[X]` is a prime two-sided ideal of `R[X]`. -/
theorem isPrimeIdeal_twoSidedPolynomialIdeal {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    IsPrimeIdeal (twoSidedPolynomialIdeal P) := by
  refine ⟨twoSidedPolynomialIdeal_ne_top hP.1, fun f g hfg => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hf, hg⟩ := hcon
  obtain ⟨i, hi, hi'⟩ := exists_top_coeff_notMem hf
  obtain ⟨j, hj, hj'⟩ := exists_top_coeff_notMem hg
  have key : ∀ r : R, f.coeff i * r * g.coeff j ∈ P := by
    intro r
    have hFc : ∀ k, (f * C r).coeff k = f.coeff k * r := fun k => Polynomial.coeff_mul_C f k r
    have hF : ∀ k, i < k → (f * C r).coeff k ∈ P := by
      intro k hk
      rw [hFc]
      exact P.mul_mem_right _ _ (hi' k hk)
    have h1 := coeff_mul_sub_mem hF hj'
    have h2 : ((f * C r) * g).coeff (i + j) ∈ P := mem_twoSidedPolynomialIdeal.1 (hfg (C r)) _
    have h3 := P.sub_mem h2 h1
    rwa [sub_sub_cancel, hFc] at h3
  rcases hP.2 _ _ key with h | h
  · exact hi h
  · exact hj h

/-- If `P` is a *completely* prime two-sided ideal of `R` (i.e. `R/P` is a domain), then `P[X]`
is completely prime in `R[X]` (i.e. `(R/P)[X]` is a domain). -/
theorem isPrime_asIdeal_twoSidedPolynomialIdeal {P : TwoSidedIdeal R} (hP : P.asIdeal.IsPrime) :
    (twoSidedPolynomialIdeal P).asIdeal.IsPrime := by
  have hPtop : P ≠ ⊤ := (asIdeal_ne_top_iff P).1 hP.ne_top
  refine ⟨(asIdeal_ne_top_iff _).2 (twoSidedPolynomialIdeal_ne_top hPtop), fun {f g} hfg => ?_⟩
  rw [TwoSidedIdeal.mem_asIdeal] at hfg
  by_contra hcon
  push Not at hcon
  obtain ⟨hf, hg⟩ := hcon
  rw [TwoSidedIdeal.mem_asIdeal] at hf hg
  obtain ⟨i, hi, hi'⟩ := exists_top_coeff_notMem hf
  obtain ⟨j, hj, hj'⟩ := exists_top_coeff_notMem hg
  have h1 := coeff_mul_sub_mem hi' hj'
  have h2 : (f * g).coeff (i + j) ∈ P := mem_twoSidedPolynomialIdeal.1 hfg _
  have h3 := P.sub_mem h2 h1
  rw [sub_sub_cancel] at h3
  rcases hP.mem_or_mem (TwoSidedIdeal.mem_asIdeal.2 h3) with h | h
  · exact hi (TwoSidedIdeal.mem_asIdeal.1 h)
  · exact hj (TwoSidedIdeal.mem_asIdeal.1 h)

/-! ### Contraction along the constants -/

/-- The contraction of a prime two-sided ideal of `R[X]` along `C : R → R[X]` is prime.

The point is that `X` is central in `R[X]` even when `R` is not commutative, so testing the
prime condition on constants suffices. -/
theorem isPrimeIdeal_comap_C {Q : TwoSidedIdeal R[X]} (hQ : IsPrimeIdeal Q) :
    IsPrimeIdeal (Q.comap (C : R →+* R[X])) := by
  constructor
  · rw [ne_eq, ← TwoSidedIdeal.one_mem_iff, TwoSidedIdeal.mem_comap]
    simpa [TwoSidedIdeal.one_mem_iff] using hQ.1
  · intro a b hab
    simp only [TwoSidedIdeal.mem_comap, map_mul] at hab ⊢
    refine hQ.2 (C a) (C b) fun g => ?_
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simpa [mul_add, add_mul] using Q.add_mem hp hq
    | monomial n c =>
        have hX : (X : R[X]) ^ n * C b = C b * X ^ n := (Polynomial.commute_X_pow (C b) n)
        have : C a * (monomial n c : R[X]) * C b = (C a * C c * C b) * X ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
            mul_assoc (C a * C c) (X ^ n) (C b), hX, ← mul_assoc]
        rw [this]
        exact Q.mul_mem_right _ _ (by simpa [map_mul] using hab c)

/-- `C⁻¹(Q)[X] ≤ Q` for any two-sided ideal `Q` of `R[X]`. -/
theorem twoSidedPolynomialIdeal_comap_C_le (Q : TwoSidedIdeal R[X]) :
    twoSidedPolynomialIdeal (Q.comap (C : R →+* R[X])) ≤ Q := by
  intro f hf
  rw [mem_twoSidedPolynomialIdeal] at hf
  simp only [TwoSidedIdeal.mem_comap] at hf
  rw [Polynomial.as_sum_support_C_mul_X_pow f]
  exact sum_mem fun i _ => Q.mul_mem_right _ _ (hf i)

/-! ### The minimal-prime correspondence -/

/-- **Minimal primes of `R[X]`.** Every minimal prime `Q` of `R[X]` equals `P[X]` where
`P = C⁻¹(Q)`, and that `P` is a minimal prime of `R`.

Compare Shin, *Prime ideals and sheaf representation of a pseudo symmetric ring*,
Trans. Amer. Math. Soc. **184** (1973), and Kwak, *Prime radicals of skew-polynomial rings*,
Int. J. Math. Sci. **2** (2003), where this is deduced from Amitsur's `P(R[X]) = P(R)[X]`
(Canad. J. Math. **8** (1956), 355–361). The direct argument below needs neither. -/
theorem minimalPrime_polynomial {Q : TwoSidedIdeal R[X]} (hQ : Minimal IsPrimeIdeal Q) :
    Minimal IsPrimeIdeal (Q.comap (C : R →+* R[X])) ∧
      Q = twoSidedPolynomialIdeal (Q.comap (C : R →+* R[X])) := by
  set P : TwoSidedIdeal R := Q.comap (C : R →+* R[X]) with hPdef
  have hP : IsPrimeIdeal P := isPrimeIdeal_comap_C hQ.1
  have hPX : IsPrimeIdeal (twoSidedPolynomialIdeal P) := isPrimeIdeal_twoSidedPolynomialIdeal hP
  have hle : twoSidedPolynomialIdeal P ≤ Q := twoSidedPolynomialIdeal_comap_C_le Q
  have heq : Q = twoSidedPolynomialIdeal P := le_antisymm (hQ.2 hPX hle) hle
  refine ⟨⟨hP, fun P' hP' hP'P => ?_⟩, heq⟩
  have h1 : twoSidedPolynomialIdeal P' ≤ Q := heq ▸ twoSidedPolynomialIdeal_mono hP'P
  have h2 : Q ≤ twoSidedPolynomialIdeal P' := hQ.2 (isPrimeIdeal_twoSidedPolynomialIdeal hP') h1
  exact twoSidedPolynomialIdeal_le_twoSidedPolynomialIdeal.1 (heq ▸ h2)

end DartLean
