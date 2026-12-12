/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HersteinJordan.Statements
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_jordan_onto_prime.{u_1, u_2} :
    ∀ {R : Type u_1} {S : Type u_2} [NonUnitalRing R] [NonUnitalRing S]
      (φ : R →+ S),
      (∀ (a b : R),
          (φ : R → S) (a * b + b * a) =
            HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) b : S) +
              HMul.hMul (α := S) (β := S) ((φ : R → S) b : S) ((φ : R → S) a : S)) →
        Function.Surjective.{u_1 + 1, u_2 + 1} (α := R) (β := S) (⇑φ : R → S) →
          (∀ (x y : S), (∀ (z : S), x * z * y = 0) → x = 0 ∨ y = 0) →
            (∀ (x : S), x + x = 0 → x = 0) →
              (∀ (a b : R),
                  (φ : R → S) (a * b) =
                    HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) b : S)) ∨
                ∀ (a b : R),
                  (φ : R → S) (a * b) =
                    HMul.hMul (α := S) (β := S) ((φ : R → S) b : S) ((φ : R → S) a : S) :=
  _root_.JordanPrime.jordan_onto_prime

public theorem problem_twoIdentity_onto_prime.{u_1, u_2} :
    ∀ {R : Type u_1} {S : Type u_2} [NonUnitalRing R] [NonUnitalRing S]
      (φ : R →+ S),
      (∀ (a : R),
          (φ : R → S) (a * a) =
            HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) a : S)) →
        (∀ (a b : R),
            (φ : R → S) (a * b * a) =
              HMul.hMul (β := S)
                (HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) b : S))
                ((φ : R → S) a : S)) →
          Function.Surjective.{u_1 + 1, u_2 + 1} (α := R) (β := S) (⇑φ : R → S) →
            (∀ (x y : S), (∀ (z : S), x * z * y = 0) → x = 0 ∨ y = 0) →
              (∀ (a b : R),
                  (φ : R → S) (a * b) =
                    HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) b : S)) ∨
                ∀ (a b : R),
                  (φ : R → S) (a * b) =
                    HMul.hMul (α := S) (β := S) ((φ : R → S) b : S) ((φ : R → S) a : S) :=
  _root_.JordanPrime.twoIdentity_onto_prime

public theorem problem_twoIdentity_into_domain.{u_1, u_2} :
    ∀ {R : Type u_1} {S : Type u_2} [NonUnitalRing R] [NonUnitalRing S]
      (φ : R →+ S),
      (∀ (a : R),
          (φ : R → S) (a * a) =
            HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) a : S)) →
        (∀ (a b : R),
            (φ : R → S) (a * b * a) =
              HMul.hMul (β := S)
                (HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) b : S))
                ((φ : R → S) a : S)) →
          (∀ (x y : S), x * y = 0 → x = 0 ∨ y = 0) →
            (∀ (a b : R),
                (φ : R → S) (a * b) =
                  HMul.hMul (α := S) (β := S) ((φ : R → S) a : S) ((φ : R → S) b : S)) ∨
              ∀ (a b : R),
                (φ : R → S) (a * b) =
                  HMul.hMul (α := S) (β := S) ((φ : R → S) b : S) ((φ : R → S) a : S) :=
  _root_.JordanPrime.twoIdentity_into_domain
