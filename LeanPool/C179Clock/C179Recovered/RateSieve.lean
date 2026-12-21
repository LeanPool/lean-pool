/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.PrimeDescent
public import LeanPool.C179Clock.C179Recovered.PhysicalRate
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Normal.Basic

/-! Joint radical extension and physical sieve with only prime-level class
tests in the *base* field. -/

@[expose] public section

namespace A62U5.RoundTwo
open Polynomial Matrix
variable {J B K I : Type*} [Fintype J] [Field B] [Field K] [Algebra B K]

theorem radical_splitting {q : ℕ} (hq : 0 < q) (X₀ : J → B) (W : J → K)
    (wp : ∀ j, W j ^ q = algebraMap B K (X₀ j)) {z : K} (zp : IsPrimitiveRoot z q)
    (gen : Algebra.adjoin B (Set.range W) = ⊤) :
    IsSplittingField B K (∏ j, (X^q-C (X₀ j))) := by
  classical
  constructor
  · rw [Polynomial.map_prod]
    apply Splits.prod
    intro j _
    simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
    rw [splits_iff_card_roots, ← nthRoots, zp.card_nthRoots, natDegree_X_pow_sub_C]
    simp [show ∃ a, a^q = algebraMap B K (X₀ j) from ⟨W j,wp j⟩]
  · apply top_unique
    rw [← gen]
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    apply mem_rootSet.mpr
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun k _ => X_pow_sub_C_ne_zero hq _),?_⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [wp]

theorem rotations_from_prime_tests [CharZero B] {q : ℕ} (hq : 0 < q)
    (X₀ : J → B) (W : J → K) (xn : ∀ j, X₀ j ≠ 0)
    (wp : ∀ j, (W j) ^ q = algebraMap B K (X₀ j)) (z : B) (zp : IsPrimitiveRoot z q)
    (gen : Algebra.adjoin B (Set.range W) = ⊤)
    (test : ∀ p : ℕ, p.Prime → p ∣ q → Detects X₀ p) (v : J → Fin q) :
    ∃ σ : K ≃ₐ[B] K, ∀ j, σ (W j) = (algebraMap B K z)^(v j : ℕ)* W j := by
  let : NeZero q := ⟨hq.ne'⟩
  have prim := zp.map_of_injective (algebraMap B K).injective
  let : IsSplittingField B K (∏ j, (X^q-C (X₀ j))) := radical_splitting hq X₀ W wp prim gen
  let : FiniteDimensional B K := IsSplittingField.finiteDimensional K (∏ j, (X^q-C (X₀ j)))
  let : Normal B K := Normal.of_isSplittingField (∏ j, (X^q-C (X₀ j)))
  have wn (j) : W j ≠ 0 := by
    intro h
    have hz := wp j
    rw [h,zero_pow hq.ne'] at hz
    exact ( (_root_.map_ne_zero (algebraMap B K)).mpr (xn j)) hz.symm
  exact all_cell_rotations X₀ W wn wp z prim gen
    (classes_of_detects X₀ xn (detect_all_from_primes X₀ xn hq zp test)) v

/-- The actual arbitrary-offset rank exclusion for a rational rate in lowest
terms. No Galois group, Kummer basis, determinant, or rank is assumed. -/
theorem prime_sieve_no_guest [CharZero B] [Fintype I]
    {H : Type*} [Fintype H] (hcard : Fintype.card H < Fintype.card I)
    {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (cop : m.Coprime q)
    (X₀ : ((I ⊕ I) × I) → B) (W : ((I ⊕ I) × I) → K)
    (xn : ∀ j, X₀ j ≠ 0) (wp : ∀ j, (W j) ^ q = algebraMap B K (X₀ j))
    (z : B) (zp : IsPrimitiveRoot z q) (gen : Algebra.adjoin B (Set.range W) = ⊤)
    (test : ∀ p : ℕ, p.Prime → p ∣ q → Detects X₀ p)
    (a : Matrix (I ⊕ I) I ℝ) (ι : K →+* ℂ)
    (hval : ∀ t k, ι (W (t,k)) = ((Real.exp (a t k / q) : ℝ) : ℂ))
    (hd : ∀ k, a (.inl k) k ≠ a (.inr k) k)
    (h : ℝ) (A : Matrix (I ⊕ I) H ℝ) (C₁ : Matrix H I ℝ) :
    A*C₁ ≠ (fun t k => Real.cosh (((m : ℝ)/q)*a t k+h)) := by
  classical
  let Z := algebraMap B K z
  have pm : Z^m ≠ 1 := by
    intro eq
    have dv := ((zp.map_of_injective (algebraMap B K).injective).pow_eq_one_iff_dvd m).mp eq
    exact hq.ne' (Nat.eq_one_of_dvd_coprimes cop dv (dvd_refl q))
  have rot : Rotates (fun t k => W (t,k)^m) (Z^m) := by
    refine ⟨pow_ne_zero _ ((_root_.map_ne_zero (algebraMap B K)).mpr (zp.ne_zero (Nat.ne_zero_of_lt
      hq))), pm, ?_⟩
    intro i
    let v (j : (I ⊕ I) × I) : Fin q := if j = (i,ix i) then ⟨1,hq⟩ else ⟨0,Nat.zero_lt_of_lt hq⟩
    obtain ⟨σ,act⟩ := rotations_from_prime_tests (Nat.zero_lt_of_lt hq) X₀ W xn wp z zp gen test v
    refine ⟨σ.toRingEquiv, ?_, ?_, ?_⟩
    · change σ (Z^m) = Z^m
      rw [map_pow, show σ Z = Z from σ.commutes z]
    · change σ (W (i,ix i)^m) = Z^m * (W (i,ix i))^m
      simp [map_pow,act,v,Z,mul_pow]
    · intro t k hk
      have ne : (t, k) ≠ (i, ix i) := by
        rcases hk with ht | hk
        · exact fun e => ht (congrArg Prod.fst e)
        · exact fun e => hk (congrArg Prod.snd e)
      change σ (W (t,k)^m) = W (t,k)^m
      simp [map_pow,act,v,ne]
  apply rotated_no_cosh_factorization hcard _ a ι rot (by positivity) _ hd h A C₁
  intro t k
  simp only [map_pow, hval, ← Complex.ofReal_pow, Complex.ofReal_inj, ← Real.exp_natCast_mul]
  congr 1
  ring

end A62U5.RoundTwo
