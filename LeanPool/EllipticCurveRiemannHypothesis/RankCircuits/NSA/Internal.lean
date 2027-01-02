/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.SetTheory.Cardinal.Finite
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Transfer

/-! # Some common internal types and operations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-- `ℕˢ` is notation for `fixed Nat`, the internal type of hypernatural numbers. -/
scoped notation "ℕˢ" => fixed Nat
/-- `ℤˢ` is notation for `fixed Int`, the internal type of hyperintegers. -/
scoped notation "ℤˢ" => fixed Int

/-- The internal function object from `A` to `B`. -/
@[internal] def Arr (A : Obj.{u}) (B : Obj.{v}) : Obj := ★(A → B)
/-- `A ⟶ᵢ B` is notation for `Arr A B`, the internal function object from `A` to `B`. -/
scoped infixr:25 " ⟶ᵢ " => Arr

section
variable {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}

/-- The value of the internal function `f` at `x`. -/
@[internal] def ieval (f : A ⟶ᵢ B) (x : A) : B := ★(f x)

instance : CoeFun (A ⟶ᵢ B) (fun _ => A → B) := ⟨ieval⟩

theorem arr_ext {f g : A ⟶ᵢ B} : (∀ x, f x = g x) → f = g := by
  standardize
  exact fun h => funext h

/-- The internal identity function on `A`. -/
@[internal] def iid (A : Obj) : A ⟶ᵢ A := ★(id)

/-- The internal composite `g ∘ f`. -/
@[internal] def icomp (g : B ⟶ᵢ C) (f : A ⟶ᵢ B) : A ⟶ᵢ C := ★(g ∘ f)

/-- The internal constant function from `A` with value `y`. -/
@[internal] def iconst (A : Obj) (y : B) : A ⟶ᵢ B := ★(fun _ => y)

@[simp] theorem iid_apply (x : A) : iid A x = x := by standardize; rfl

@[simp] theorem icomp_apply (g : B ⟶ᵢ C) (f : A ⟶ᵢ B) (x : A) :
    icomp g f x = g (f x) := by standardize; rfl

@[simp] theorem iconst_apply (y : B) (x : A) : iconst A y x = y := by standardize; rfl

end

/-- The internal product object of `A` and `B`. -/
@[internal] def ProdObj (A : Obj.{u}) (B : Obj.{v}) : Obj := ★(A × B)
/-- `A ×ᵢ B` is notation for `ProdObj A B`, the internal product object. -/
scoped infixr:35 " ×ᵢ " => ProdObj

section
variable {A : Obj.{u}} {B : Obj.{v}}

/-- The internal pair of `x` and `y`. -/
@[internal] def ipair (x : A) (y : B) : A ×ᵢ B := ★((x,y))
/-- The first component of an internal pair. -/
@[internal] def ifst (z : A ×ᵢ B) : A := ★(z.1)
/-- The second component of an internal pair. -/
@[internal] def isnd (z : A ×ᵢ B) : B := ★(z.2)

@[simp] theorem ifst_ipair (x : A) (y : B) : ifst (ipair x y) = x := by standardize; rfl
@[simp] theorem isnd_ipair (x : A) (y : B) : isnd (ipair x y) = y := by standardize; rfl

@[simp] theorem ipair_eta (z : A ×ᵢ B) : ipair (ifst z) (isnd z) = z := by standardize; rfl

/-- The equivalence between the ordinary product `A × B` and the internal product `A ×ᵢ B`. -/
def prodEquiv : (A × B) ≃ (A ×ᵢ B) where
  toFun z := ipair z.1 z.2
  invFun z := (ifst z,isnd z)
  left_inv _ := by simp
  right_inv _ := by simp

end

/-- The truth of a hyper proposition as an ordinary proposition. -/
@[internal] def Truth (p : Hy Prop) : Prop := ★(p)

@[simp] theorem truth_std (p : Prop) : Truth (std p) ↔ p := by
  change _ ↔ Transfer.Use p
  standardize
  exact .rfl

theorem truth_ext {p q : Hy Prop} : (Truth p ↔ Truth q) → p=q := by
  standardize
  exact propext

@[simp] theorem std_truth (p : Hy Prop) : std (Truth p) = p :=
  truth_ext (truth_std _)

/-- Internal predicates on `A`: internal maps into `Prop`. -/
abbrev IPred (A : Obj) : Obj := A ⟶ᵢ fixed Prop

instance {A : Obj} : Membership A (IPred A) := ⟨fun p x => Truth (p x)⟩

/-- Membership in an internal predicate transfers to function application. -/
theorem ipred_ext {A : Obj} {p q : IPred A} : (∀ x, x ∈ p ↔ x ∈ q) → p=q := by
  standardize
  intro h
  exact funext fun x => propext (h x)

/-- Internal finiteness; as a class via Fact. -/
@[internal] def IsHFinite (A : Obj) : Prop := ★(Finite A)
/-- The assumption that `A` is hyperfinite. -/
abbrev HFinite (A : Obj) := Fact (IsHFinite A)

instance (α : Type u) [Finite α] : HFinite (fixed α) := by
  standardize
  infer_instance

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (A ×ᵢ B) := by
  standardize with a b
  infer_instance

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (A ⟶ᵢ B) := by
  standardize with a b
  infer_instance

/-- The cardinality of an internal object as a hypernatural number. -/
@[internal] def hcard (A : Obj) : ℕˢ := ★(Nat.card A)

section
variable {A : Obj}

/-- The internal subtype of an internal predicate. -/
@[internal] def ISub (p : IPred A) : Obj := ★(Subtype p)

instance [h : HFinite A] (p : IPred A) : HFinite (ISub p) := by
  standardize with h
  infer_instance

variable {p : IPred A}

/-- The underlying element of an element of an internal subtype. -/
@[internal] def ival (x : ISub p) : A := ★(x.val)

theorem ival_mem (x : ISub p) : ival x ∈ p := by
  standardize
  exact x.property

theorem ival_inj {x y : ISub p} : ival x = ival y → x = y := by
  standardize
  exact fun h => Subtype.ext h

/-- The element of the internal subtype given by `x` and a proof that `x ∈ p`. -/
@[internal] def isub (x : A) (h : x ∈ p) : ISub p := ★(⟨x,h⟩)

@[simp] theorem ival_isub (x : A) (h : x ∈ p) : ival (isub x h) = x := by
  standardize
  rfl

/-- The equivalence between the ordinary subtype of elements of `p` and the internal subtype. -/
def subEquiv (p : IPred A) : {x : A // x ∈ p} ≃ (ISub p) where
  toFun x := isub _ x.property
  invFun y := ⟨_, ival_mem y⟩
  left_inv _ := Subtype.ext (ival_isub ..)
  right_inv _ := ival_inj (ival_isub ..)

end

/-- The internal finite type `Fin n` for a hypernatural `n`. -/
@[internal] def HFin (n : ℕˢ) : Obj := ★(Fin n)
/-- The value of an element of `HFin n` as a hypernatural number. -/
@[internal] def hval {n : ℕˢ} (x : HFin n) : ℕˢ := ★(x.val)

instance (n : ℕˢ) : HFinite (HFin n) := by standardize; infer_instance

@[simp] theorem hcard_hFin (n : ℕˢ) : hcard (HFin n) = n := by
  standardize
  simp

section
variable {A : Obj.{u}}

/-- The internal dependent function object over the family `B`. -/
@[internal] def DArr (B : A ⟶ᵢ fixed (Type v)) : Obj := ★(∀ x, B x)

variable {B : A ⟶ᵢ fixed (Type v)}

/-- The value of an internal dependent function `f` at `x`. -/
@[internal] def deval (f : DArr B) (x : A) : B x := ★(f x)

instance : CoeFun (DArr B) (fun _ => ∀ x, B x) := ⟨deval⟩

theorem darr_ext {f g : DArr B} : (∀ x, f x = g x) → f=g := by
  standardize
  exact fun h => funext h

end

instance (α : Type u) [Nonempty α] : Nonempty (Hy α) := by
  standardize
  infer_instance

/-- The transport of `x` along an equality of internal objects. -/
@[internal] def itransport (A B : Obj) (h : A = B) (x : A) : B := ★(cast h x)

theorem itransport_eq (A B : Obj) (h : A = B) (x : A) :
    itransport A B h x = (h ▸ x : B) := by
  subst B
  change itransport A A rfl x = x
  standardize
  rfl

open Classical in
/-- The internal conditional: `x` if the hyper proposition `p` holds and `y` otherwise. -/
@[internal] def icond {A : Obj} (p : Hy Prop) (x y : A) : A := ★(if p then x else y)

@[internal_eq] theorem ite_internal {A : Obj} (p : Prop) [Decidable p] (x y : A) :
    (if p then x else y) = icond (truthData p) x y := by
  change _ = icond (std p) x y
  split
  · rename_i h
    standardize
    exact (ite_eq_left h).symm
  · rename_i h
    standardize
    exact (ite_eq_right h).symm

end OAI.NumberTheory.RankCircuits.NSA
