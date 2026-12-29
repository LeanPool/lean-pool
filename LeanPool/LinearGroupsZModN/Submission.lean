/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LinearGroupsZModN.FiniteRing
public import LeanPool.LinearGroupsZModN.Index
public import LeanPool.LinearGroupsZModN.Unimodular
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.LinearGroupsZModN Matrix

public theorem problem_card_GL_finite :
    ∀ (R : Type*) [CommRing R] [Finite R] [Fintype (MaximalSpectrum R)] (n : ℕ),
      (Nat.card (GL (Fin n) R) : ℚ) = (Nat.card R : ℚ) ^ (n * n) *
        ∏ m : MaximalSpectrum R, ∏ i ∈ Finset.Icc 1 n,
          (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ i)⁻¹) :=
  card_GL_finite

public theorem problem_card_SL_finite :
    ∀ (R : Type*) [CommRing R] [Finite R] [Fintype (MaximalSpectrum R)] (n : ℕ) [NeZero n],
      (Nat.card (SpecialLinearGroup (Fin n) R) : ℚ) = (Nat.card R : ℚ) ^ (n * n - 1) *
        ∏ m : MaximalSpectrum R, ∏ i ∈ Finset.Icc 2 n,
          (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ i)⁻¹) :=
  card_SL_finite

public theorem problem_card_isUnimodular_finite :
    ∀ (R : Type*) [CommRing R] [Finite R] [Fintype (MaximalSpectrum R)] (n : ℕ),
      (Nat.card {v : Fin n → R // Module.IsUnimodular R v} : ℚ) = (Nat.card R : ℚ) ^ n *
        ∏ m : MaximalSpectrum R, (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ n)⁻¹) :=
  card_isUnimodular_finite

public theorem problem_map_surjective_of_surjective :
    ∀ {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B} [Finite (MaximalSpectrum B)],
      Function.Surjective φ → ∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
        Function.Surjective (SpecialLinearGroup.map (n := ι) φ) :=
  map_surjective_of_surjective

public theorem problem_index_ker_map_eq :
    ∀ {A R : Type*} [CommRing A] [CommRing R] {φ : A →+* R} [Finite R]
      [Fintype (MaximalSpectrum R)], Function.Surjective φ → ∀ (n : ℕ) [NeZero n],
      ((SpecialLinearGroup.map (n := Fin n) φ).ker.index : ℚ) = (Nat.card R : ℚ) ^ (n * n - 1) *
        ∏ m : MaximalSpectrum R, ∏ i ∈ Finset.Icc 2 n,
          (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ i)⁻¹) :=
  index_ker_map_eq

public theorem problem_exists_col_eq_of_surjective :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Type*} [CommRing A] [CommRing B]
      [Finite (MaximalSpectrum B)] {φ : A →+* B}, Function.Surjective φ → ∀ {s j : ι}, j ≠ s →
      ∀ {c : ι → B}, Module.IsUnimodular B c →
        ∃ γ : SpecialLinearGroup ι A, ∀ i, φ ((γ : Matrix ι ι A) i s) = c i :=
  exists_col_eq_of_surjective

public theorem problem_card_GL_of_isLocalHom :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S]
      [Finite R] (φ : R →+* S) [IsLocalHom φ], Function.Surjective φ →
      Nat.card (GL n R) =
        Nat.card (RingHom.ker φ) ^ (Fintype.card n * Fintype.card n) * Nat.card (GL n S) :=
  card_GL_of_isLocalHom

public theorem problem_card_SL_mul_of_isLocalHom :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S]
      [Finite R] (φ : R →+* S) [IsLocalHom φ], Function.Surjective φ → ∀ [Nonempty n],
      Nat.card (SpecialLinearGroup n R) * Nat.card (RingHom.ker φ) =
        Nat.card (RingHom.ker φ) ^ (Fintype.card n * Fintype.card n) *
          Nat.card (SpecialLinearGroup n S) :=
  card_SL_mul_of_isLocalHom

public theorem problem_card_GL_zmod_prime_pow :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] {p e : ℕ} [Fact p.Prime], e ≠ 0 →
      Nat.card (GL n (ZMod (p ^ e))) =
        p ^ ((e - 1) * (Fintype.card n * Fintype.card n)) * Nat.card (GL n (ZMod p)) :=
  card_GL_zmod_prime_pow

public theorem problem_card_SL_zmod_prime_pow :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] {p e : ℕ} [Fact p.Prime] [Nonempty n], e ≠ 0 →
      Nat.card (SpecialLinearGroup n (ZMod (p ^ e))) =
        p ^ ((e - 1) * (Fintype.card n * Fintype.card n - 1)) *
          Nat.card (SpecialLinearGroup n (ZMod p)) :=
  card_SL_zmod_prime_pow

public theorem problem_card_GL_zmod :
    ∀ {n N : ℕ}, N ≠ 0 →
      (Nat.card (GL (Fin n) (ZMod N)) : ℚ) =
        (N : ℚ) ^ (n * n) * ∏ p ∈ N.primeFactors, ∏ i ∈ Finset.Icc 1 n, (1 - ((p : ℚ) ^ i)⁻¹) :=
  card_GL_zmod

public theorem problem_card_SL_zmod :
    ∀ {n N : ℕ} [NeZero n], N ≠ 0 →
      (Nat.card (SpecialLinearGroup (Fin n) (ZMod N)) : ℚ) =
        (N : ℚ) ^ (n * n - 1) *
          ∏ p ∈ N.primeFactors, ∏ i ∈ Finset.Icc 2 n, (1 - ((p : ℚ) ^ i)⁻¹) :=
  card_SL_zmod

public theorem problem_card_SL_two_zmod :
    ∀ {N : ℕ}, N ≠ 0 →
      (Nat.card (SpecialLinearGroup (Fin 2) (ZMod N)) : ℚ) =
        (N : ℚ) ^ 3 * ∏ p ∈ N.primeFactors, (1 - ((p : ℚ) ^ 2)⁻¹) :=
  card_SL_two_zmod

public theorem problem_map_intCast_surjective :
    ∀ (N : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι],
      Function.Surjective (SpecialLinearGroup.map (n := ι) (Int.castRingHom (ZMod N))) :=
  map_intCast_surjective

public theorem problem_index_principalCongruenceSubgroup_eq :
    ∀ {n N : ℕ} [NeZero n], N ≠ 0 →
      ((SpecialLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod N))).ker.index : ℚ) =
        (N : ℚ) ^ (n * n - 1) *
          ∏ p ∈ N.primeFactors, ∏ i ∈ Finset.Icc 2 n, (1 - ((p : ℚ) ^ i)⁻¹) :=
  index_principalCongruenceSubgroup_eq

public theorem problem_index_Gamma_eq :
    ∀ {N : ℕ}, N ≠ 0 →
      ((CongruenceSubgroup.Gamma N).index : ℚ) =
        (N : ℚ) ^ 3 * ∏ p ∈ N.primeFactors, (1 - ((p : ℚ) ^ 2)⁻¹) :=
  index_Gamma_eq

public theorem problem_card_isUnimodular_zmod :
    ∀ {n N : ℕ}, N ≠ 0 →
      (Nat.card {v : Fin n → ZMod N // Module.IsUnimodular (ZMod N) v} : ℚ) =
        (N : ℚ) ^ n * ∏ p ∈ N.primeFactors, (1 - ((p : ℚ) ^ n)⁻¹) :=
  card_isUnimodular_zmod

public theorem problem_exists_col_eq_of_isUnimodular :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}, N ≠ 0 → ∀ {s j : ι}, j ≠ s →
      ∀ {c : ι → ZMod N}, Module.IsUnimodular (ZMod N) c →
        ∃ γ : SpecialLinearGroup ι ℤ, ∀ i, (((γ : Matrix ι ι ℤ) i s : ℤ) : ZMod N) = c i :=
  exists_col_eq_of_isUnimodular
