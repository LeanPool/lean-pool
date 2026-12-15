/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! # `I`-adic completion over a noncommutative ring

Mathlib's `AdicCompletion I M` is only defined for a commutative ring `R`. This file copies the
basic (module-level) part of `Mathlib/RingTheory/AdicCompletion/Basic.lean` to an arbitrary
`[Ring R]`, as `NCAdicCompletion I M`: for a left ideal `I` and a left `R`-module `M`, the
compatible families in `∀ n, M ⧸ (I ^ n • ⊤)`, i.e. the inverse limit `lim M ⧸ Iⁿ M`.

For `M = R` and `I` two-sided this is the `I`-adic completion `lim R/Iⁿ` of
[T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, §21, pp. 319–320].
The ring structure is in `DartLean.Slop.NCAdicCompletion.Algebra`.

Only the definitions needed downstream are copied (no `IsHausdorff`/`IsPrecomplete`/
`AdicCauchySequence`/`lift` API). Everything here is a verbatim port of the Mathlib
declaration of the same name, with `[CommRing R]` weakened to `[Ring R]`; none of the proofs
needed changes.
-/

@[expose] public section

open Submodule

variable {R S T : Type*} [Ring R] (I : Ideal R)
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The canonical linear map `M ⧸ (I ^ n • ⊤) →ₗ[R] M ⧸ (I ^ m • ⊤)` for `m ≤ n` used
to define `NCAdicCompletion`. -/
abbrev NCAdicCompletion.transitionMap {m n : ℕ} (hmn : m ≤ n) := factorPow I M hmn

/-- The `I`-adic completion of a left module `M` over a (not necessarily commutative) ring `R`:
compatible families in `∀ n, M ⧸ (I ^ n • ⊤)`. Copy of Mathlib's `AdicCompletion` with
`[CommRing R]` weakened to `[Ring R]`. -/
def NCAdicCompletion : Type _ :=
  { f : ∀ n : ℕ, M ⧸ (I ^ n • ⊤ : Submodule R M) //
    ∀ {m n} (hmn : m ≤ n), NCAdicCompletion.transitionMap I M hmn (f n) = f m }

namespace NCAdicCompletion

/-- `NCAdicCompletion` is the submodule of compatible families in
`∀ n : ℕ, M ⧸ (I ^ n • ⊤)`. -/
def submodule : Submodule R (∀ n : ℕ, M ⧸ (I ^ n • ⊤ : Submodule R M)) where
  carrier := { f | ∀ {m n} (hmn : m ≤ n), NCAdicCompletion.transitionMap I M hmn (f n) = f m }
  zero_mem' hmn := by rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  add_mem' hf hg m n hmn := by
    rw [Pi.add_apply, Pi.add_apply, map_add, hf hmn, hg hmn]
  smul_mem' c f hf m n hmn := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hf hmn]

instance : Zero (NCAdicCompletion I M) where
  zero := ⟨0, by simp⟩

instance : Add (NCAdicCompletion I M) where
  add x y := ⟨x.val + y.val, by simp [x.property, y.property]⟩

instance : Neg (NCAdicCompletion I M) where
  neg x := ⟨- x.val, by simp [x.property]⟩

instance : Sub (NCAdicCompletion I M) where
  sub x y := ⟨x.val - y.val, by simp [x.property, y.property]⟩

instance instSMul [SMul S R] [SMul S M] [IsScalarTower S R M] :
    SMul S (NCAdicCompletion I M) where
  smul r x := ⟨r • x.val, by simp [x.property]⟩

@[simp, norm_cast] lemma val_zero : (0 : NCAdicCompletion I M).val = 0 := rfl

lemma val_zero_apply (n : ℕ) : (0 : NCAdicCompletion I M).val n = 0 := rfl

variable {I M}

@[simp, norm_cast] lemma val_add (f g : NCAdicCompletion I M) : (f + g).val = f.val + g.val :=
  rfl
@[simp, norm_cast] lemma val_sub (f g : NCAdicCompletion I M) : (f - g).val = f.val - g.val :=
  rfl
@[simp, norm_cast] lemma val_neg (f : NCAdicCompletion I M) : (-f).val = -f.val := rfl

lemma val_add_apply (f g : NCAdicCompletion I M) (n : ℕ) : (f + g).val n = f.val n + g.val n :=
  rfl
lemma val_sub_apply (f g : NCAdicCompletion I M) (n : ℕ) : (f - g).val n = f.val n - g.val n :=
  rfl
lemma val_neg_apply (f : NCAdicCompletion I M) (n : ℕ) : (-f).val n = -f.val n := rfl

@[norm_cast]
lemma val_smul [SMul S R] [SMul S M] [IsScalarTower S R M] (s : S) (f : NCAdicCompletion I M) :
    (s • f).val = s • f.val := rfl

lemma val_smul_apply [SMul S R] [SMul S M] [IsScalarTower S R M] (s : S)
    (f : NCAdicCompletion I M) (n : ℕ) : (s • f).val n = s • f.val n := rfl

@[ext]
lemma ext {x y : NCAdicCompletion I M} (h : ∀ n, x.val n = y.val n) : x = y :=
  Subtype.ext <| funext h

variable (I M)

instance : AddCommGroup (NCAdicCompletion I M) :=
  let f : NCAdicCompletion I M → ∀ n, M ⧸ (I ^ n • ⊤ : Submodule R M) := Subtype.val
  Subtype.val_injective.addCommGroup f rfl val_add val_neg val_sub (fun _ _ ↦ val_smul ..)
    (fun _ _ ↦ val_smul ..)

instance [Semiring S] [SMul S R] [Module S M] [IsScalarTower S R M] :
    Module S (NCAdicCompletion I M) :=
  let f : NCAdicCompletion I M →+ ∀ n, M ⧸ (I ^ n • ⊤ : Submodule R M) :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  Subtype.val_injective.module S f val_smul

/-- The canonical linear map to the completion. -/
def of : M →ₗ[R] NCAdicCompletion I M where
  toFun x := ⟨fun n => mkQ (I ^ n • ⊤ : Submodule R M) x, fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem of_apply (x : M) (n : ℕ) : (of I M x).val n = mkQ (I ^ n • ⊤ : Submodule R M) x :=
  rfl

/-- Linearly evaluating a sequence in the completion at a given input. -/
def eval (n : ℕ) : NCAdicCompletion I M →ₗ[R] M ⧸ (I ^ n • ⊤ : Submodule R M) where
  toFun f := f.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_eval (n : ℕ) :
    (eval I M n : NCAdicCompletion I M → M ⧸ (I ^ n • ⊤ : Submodule R M)) = fun f => f.val n :=
  rfl

theorem eval_apply (n : ℕ) (f : NCAdicCompletion I M) : eval I M n f = f.val n :=
  rfl

theorem eval_of (n : ℕ) (x : M) : eval I M n (of I M x) = mkQ (I ^ n • ⊤ : Submodule R M) x :=
  rfl

theorem eval_surjective (n : ℕ) : Function.Surjective (eval I M n) := fun x ↦
  Quotient.inductionOn' x fun x ↦ ⟨of I M x, rfl⟩

@[simp]
theorem transitionMap_comp_eval_apply {m n : ℕ} (hmn : m ≤ n) (x : NCAdicCompletion I M) :
    transitionMap I M hmn (x.val n) = x.val m :=
  x.property hmn

end NCAdicCompletion
