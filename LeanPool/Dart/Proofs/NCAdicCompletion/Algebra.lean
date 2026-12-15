/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.NCAdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-! # Ring structure on the noncommutative `I`-adic completion

Copy of the ring part of `Mathlib/RingTheory/AdicCompletion/Algebra.lean`, generalized from
`[CommRing R]` to `[Ring R]` (see `DartLean.Slop.NCAdicCompletion.Basic`).

* `NCAdicCompletion I R` is a ring for *any* left ideal `I`: the key input is
  `NCAdicCompletion.isTwoSided_smul`, saying `I • J` is two-sided whenever `J` is. In particular
  every `I ^ n • ⊤` is two-sided, so each `R ⧸ (I ^ n • ⊤)` is a ring.
* `evalOneRingHom : NCAdicCompletion I R →+* R ⧸ I` (for two-sided `I`) is the canonical
  surjection, the ring-hom analogue of Mathlib's `AdicCompletion.evalOneₐ`.
* `equivAdicCompletion`: for commutative `R`, `NCAdicCompletion I R` is Mathlib's
  `AdicCompletion I R` (the same subtype of `∀ n, R ⧸ (I ^ n • ⊤)` with the same operations), so
  all of Mathlib's commutative `AdicCompletion` API applies through this isomorphism.
-/

@[expose] public section

open Submodule

namespace NCAdicCompletion

attribute [-simp] smul_eq_mul

variable {R : Type*} [Ring R] (I : Ideal R)

/-- `I • J` is two-sided whenever `J` is (as `I • J = I * J`). In particular `I • ⊤` is two-sided
for any left ideal `I`, so `R ⧸ (I ^ n • ⊤)` is a ring. -/
instance (priority := low) isTwoSided_smul {I J : Ideal R} [J.IsTwoSided] :
    (I • J).IsTwoSided :=
  inferInstanceAs (I * J).IsTwoSided

@[local simp]
theorem transitionMap_ideal_mk {m n : ℕ} (hmn : m ≤ n) (x : R) :
    transitionMap I R hmn (Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) x) =
      Ideal.Quotient.mk (I ^ m • ⊤ : Ideal R) x :=
  rfl

@[local simp]
theorem transitionMap_map_one {m n : ℕ} (hmn : m ≤ n) : transitionMap I R hmn 1 = 1 :=
  rfl

@[local simp]
theorem transitionMap_map_mul {m n : ℕ} (hmn : m ≤ n) (x y : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    transitionMap I R hmn (x * y) = transitionMap I R hmn x * transitionMap I R hmn y :=
  Quotient.inductionOn₂' x y (fun _ _ ↦ rfl)

@[local simp]
theorem transitionMap_map_pow {m n a : ℕ} (hmn : m ≤ n) (x : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    transitionMap I R hmn (x ^ a) = transitionMap I R hmn x ^ a :=
  Quotient.inductionOn' x (fun _ ↦ rfl)

instance : Mul (NCAdicCompletion I R) where
  mul x y := ⟨x.val * y.val, fun hmn ↦ by
    simp [x.property, y.property, transitionMap_map_mul I hmn]⟩

instance : One (NCAdicCompletion I R) where
  one := ⟨1, by simp [transitionMap_map_one I]⟩

instance : NatCast (NCAdicCompletion I R) where
  natCast n := ⟨n, fun _ ↦ rfl⟩

instance : IntCast (NCAdicCompletion I R) where
  intCast n := ⟨n, fun _ ↦ rfl⟩

instance : Pow (NCAdicCompletion I R) ℕ where
  pow x n := ⟨x.val ^ n, fun hmn ↦ by simp [x.property, transitionMap_map_pow I hmn]⟩

instance : Ring (NCAdicCompletion I R) :=
  let f : NCAdicCompletion I R → ∀ n, R ⧸ (I ^ n • ⊤ : Ideal R) := Subtype.val
  Subtype.val_injective.ring f rfl rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem val_one (n : ℕ) : (1 : NCAdicCompletion I R).val n = 1 :=
  rfl

@[simp]
theorem val_mul (n : ℕ) (x y : NCAdicCompletion I R) : (x * y).val n = x.val n * y.val n :=
  rfl

/-- `NCAdicCompletion.eval` as a ring homomorphism
`NCAdicCompletion I R →+* R ⧸ (I ^ n • ⊤ : Ideal R)`. -/
def evalRingHom (n : ℕ) : NCAdicCompletion I R →+* R ⧸ (I ^ n • ⊤ : Ideal R) where
  toFun x := x.val n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalRingHom_apply (n : ℕ) (x : NCAdicCompletion I R) : evalRingHom I n x = x.val n :=
  rfl

theorem evalRingHom_surjective (n : ℕ) : Function.Surjective (evalRingHom I n) :=
  eval_surjective I R n

/-- The canonical ring homomorphism from the completion to `R ⧸ I`, for a two-sided ideal `I`.
Ring-hom analogue of Mathlib's `AdicCompletion.evalOneₐ`. -/
def evalOneRingHom [I.IsTwoSided] : NCAdicCompletion I R →+* R ⧸ I :=
  (Ideal.Quotient.factor (S := (I ^ 1 • ⊤ : Ideal R)) (T := I) (by
    rw [Submodule.pow_one, Ideal.smul_eq_mul, Ideal.mul_top])).comp (evalRingHom I 1)

@[simp]
lemma evalOneRingHom_of [I.IsTwoSided] (x : R) : evalOneRingHom I (of I R x) = x :=
  rfl

lemma evalOneRingHom_surjective [I.IsTwoSided] : Function.Surjective (evalOneRingHom I) := by
  dsimp [evalOneRingHom]
  exact (Ideal.Quotient.factor_surjective _).comp (evalRingHom_surjective I 1)

/-- For commutative `R`, `NCAdicCompletion I R` is Mathlib's `AdicCompletion I R`. -/
def equivAdicCompletion {R : Type*} [CommRing R] (I : Ideal R) :
    NCAdicCompletion I R ≃+* AdicCompletion I R where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end NCAdicCompletion
