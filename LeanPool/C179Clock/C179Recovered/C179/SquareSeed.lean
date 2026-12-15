/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.PrimeRotations
public import LeanPool.C179Clock.C179Recovered.C179.AnglePropagation

/-! # Square Seed

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open A62U5.RoundTwo
/-- Original sinh sign changes are produced, not assumed, from the base
square-class detection test on sinh² = cosh²−1 over the common base. -/
theorem move_from_square_classes {K : Type*} [Field K] [CharZero K] (S : Subfield K)
    (X : Cell → S) (J : Cell → K) (nz : ∀ k, X k ≠ 0) (sq : ∀ k, J k ^ 2 = (X k : K))
    (gen : Algebra.adjoin S (Set.range J) = ⊤) (sqtest : Detects X 2) (i : Cell) :
    MoveAt S J i := by
  let v (k : Cell) : Fin 2 := if k=i then 1 else 0
  have prime (p : ℕ) (hp : p.Prime) (h : p ∣ 2) : Detects X p := by
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    exact e ▸ sqtest
  obtain ⟨σ,act⟩ := rotations_from_prime_tests (B := S) (K := K) (q := 2) (by decide)
    X J nz sq (-1) (IsPrimitiveRoot.neg_one 0 (by decide)) gen prime v
  have non : J i ≠ 0 := by
    intro z;have eq := sq i;rw [z,zero_pow (by decide : 2≠0)] at eq
    exact nz i (Subtype.ext eq.symm)
  refine ⟨σ.toRingEquiv,(fun x => σ.commutes x),?_,?_⟩
  · change σ (J i) ≠ J i
    have hneg : -J i ≠ J i := by
      intro e
      apply non
      apply (mul_eq_zero.mp ?_).resolve_left (two_ne_zero : (2 : K) ≠ 0)
      linear_combination -e
    simpa [act, v] using hneg
  · intro k hk;change σ (J k)=J k;simp [act,v,hk]
/-- Construct the physical sign seed using only the raw coshes/sinhes, their
physically certified realization, nonzero radicands, generation and square classes.
No separately supplied signed-column rank or independent automorphism hypothesis. -/
noncomputable def signSeedFromSquares {K : Type} [Field K] [CharZero K] (a : Cell → ℝ)
    (S : Subfield K) (c : Cell → S) (j : Cell → K) (ι : K →+* ℂ)
    (ec : ∀ k, ι (c k) = ((Real.cosh (a k) : ℝ) : ℂ)) (ej : ∀ k, ι (j k) = ((Real.sinh (a k) : ℝ) :
      ℂ))
    (nz : ∀ k, c k ^ 2 - 1 ≠ 0) (gen : Algebra.adjoin S (Set.range j) = ⊤)
    (test : Detects (fun k => c k ^ 2 - 1) 2) : SignChart a 1 := by
  have sq (k) : j k ^ 2 = ((c k ^ 2 - 1 : S) : K) := by
    apply ι.injective
    change ι (j k ^ 2) = ι ((c k : K) ^ 2 - 1)
    simp only [map_pow,ej,map_sub,map_one,ec]
    have identity : Real.sinh (a k) ^ 2 = Real.cosh (a k) ^ 2 - 1 := by
      nlinarith only [Real.cosh_sq_sub_sinh_sq (a k)]
    exact_mod_cast identity
  have moves := move_from_square_classes S _ j nz sq gen test
  exact { K := K
          field := inferInstance
          S := S
          C := c
          J := j
          moveO := fun r => moves (outerPiv r)
          moveM := fun r => moves (middlePiv r)
          embed := ι
          evalC := by simpa using ec
          evalJ := by simpa using ej }
end C179
