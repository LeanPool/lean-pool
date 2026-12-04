/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Ring.Opposite

/-! # The maximal (Utumi) quotient ring, as a direct limit over dense ideals

For a ring `B`, **Utumi's maximal left quotient ring** is
`Qˡ_max(B) = lim→ Hom_B(D, B)`, the direct limit over the **dense** left ideals `D` of `B`
(J. Lambek, *Lectures on Rings and Modules*, 1966, §4.3; Y. Utumi, *On quotient rings*,
Osaka Math. J. **8** (1956) 1–18).  A left ideal `D` is dense when for all `y, x ∈ B` with
`x ≠ 0` there is `r ∈ B` with `r y ∈ D` and `r x ≠ 0` (Lambek's "`D` is rational in `B`";
equivalently, for each `y`, `(D : y) = {r | r y ∈ D}` has zero right annihilator).  Two
homomorphisms are identified when they agree on a dense left ideal; the sum is pointwise on
the intersection of the domains; the product of `f : D → B` and `g : E → B` is
"`f` then `g`" on the dense left ideal `f⁻¹(E)`.  Homomorphisms of left modules are written on
the right in Lambek, so `x (f g) = (x f) g` and `B ↪ Qˡ_max(B)` sends `b` to right
multiplication `x ↦ x b`.

## Encoding

An element of `Hom_B(D, B)` is stored as a `DenseHom B`: the dense left ideal `dom = D` and a
total function `toFun : B → B` that is additive and left `B`-linear **on `D`**; its values off
`D` are junk and are never looked at, because the relation only compares functions on dense
subideals.  `DenseHom.toLinearMap` / `DenseHom.ofLinearMap` translate to and from genuine
`D →ₗ[B] B`, and `toLinearMap_ofLinearMap` / the definition of the relation show the quotient is
exactly the direct limit above.  No choice is made inside the ring.

## Sides: `Qʳ_max` is built on the opposite ring

The repo's module theory is left-handed, while DaRT's rings (e.g. `RING_000162`) use the
**maximal right quotient ring** `Qʳ_max(A) = lim→ Hom_A(D, A)` over dense *right* ideals `D`,
maps written on the left and multiplied by composition.  A right ideal of `A` is a left ideal
of `Aᵐᵒᵖ` and a right `A`-linear map is a left `Aᵐᵒᵖ`-linear map, so the direct systems are
literally the same; only the multiplication is reversed (`f ∘ g` in `Qʳ_max(A)` is "`g` then
`f`", i.e. `g * f`, in `Qˡ_max(Aᵐᵒᵖ)`).  Hence
`MaxRightQuotientRing A := (MaxLeftQuotientRing Aᵐᵒᵖ)ᵐᵒᵖ`, with `A ↪ Qʳ_max(A)` sending `a` to
left multiplication `x ↦ a x` (`MaxRightQuotientRing.ofRing`).  `isDenseLeftIdeal_op_iff`
unfolds density of a left ideal of `Aᵐᵒᵖ` into the right-handed wording for `A`.
Consequently: a *right*-handed statement about `Qʳ_max(A)` (e.g. "right self-injective", i.e.
`P.right (MaxRightQuotientRing A)`, about `(MaxRightQuotientRing A)ᵐᵒᵖ =
(MaxLeftQuotientRing Aᵐᵒᵖ)ᵐᵒᵖᵐᵒᵖ`) is a *left*-handed statement about `MaxLeftQuotientRing Aᵐᵒᵖ`.
-/

@[expose] public section



namespace DartLean

universe u

open MulOpposite

section Dense

variable {B : Type u} [Ring B]

/-- A left ideal `D` of `B` is **dense** (Lambek §4.3, "rational"): for all `y, x ∈ B` with
`x ≠ 0` there is `r` with `r y ∈ D` and `r x ≠ 0`. -/
def IsDenseLeftIdeal (D : Submodule B B) : Prop :=
  ∀ y x : B, x ≠ 0 → ∃ r : B, r * y ∈ D ∧ r * x ≠ 0

namespace IsDenseLeftIdeal

theorem top : IsDenseLeftIdeal (⊤ : Submodule B B) :=
  fun _ x hx => ⟨1, trivial, by simpa using hx⟩

theorem mono {D E : Submodule B B} (hD : IsDenseLeftIdeal D) (h : D ≤ E) :
    IsDenseLeftIdeal E := fun y x hx =>
  let ⟨r, hr, hrx⟩ := hD y x hx
  ⟨r, h hr, hrx⟩

theorem inf {D E : Submodule B B} (hD : IsDenseLeftIdeal D) (hE : IsDenseLeftIdeal E) :
    IsDenseLeftIdeal (D ⊓ E) := by
  intro y x hx
  obtain ⟨r, hry, hrx⟩ := hD y x hx
  obtain ⟨s, hsy, hsx⟩ := hE (r * y) (r * x) hrx
  refine ⟨s * r, ⟨?_, by rwa [mul_assoc]⟩, by rwa [mul_assoc]⟩
  rw [mul_assoc]
  exact D.smul_mem s hry

/-- A dense left ideal has zero right annihilator. -/
theorem eq_zero_of_forall_mul_eq_zero {D : Submodule B B} (hD : IsDenseLeftIdeal D) {b : B}
    (h : ∀ d ∈ D, d * b = 0) : b = 0 := by
  by_contra hb
  obtain ⟨r, hr, hrb⟩ := hD 1 b hb
  exact hrb (h r (by simpa using hr))

end IsDenseLeftIdeal

/-- Density of a left ideal of `Aᵐᵒᵖ` (= a right ideal of `A`), in right-handed wording: for
`y, x ∈ A` with `x ≠ 0` there is `r` with `y r ∈ D` and `x r ≠ 0`. -/
theorem isDenseLeftIdeal_op_iff {A : Type u} [Ring A] (D : Submodule Aᵐᵒᵖ Aᵐᵒᵖ) :
    IsDenseLeftIdeal D ↔ ∀ y x : A, x ≠ 0 → ∃ r : A, op (y * r) ∈ D ∧ x * r ≠ 0 := by
  constructor
  · intro hD y x hx
    obtain ⟨r, hr, hrx⟩ := hD (op y) (op x) (by simpa using hx)
    refine ⟨r.unop, by simpa using hr, fun h => hrx ?_⟩
    apply unop_injective
    simpa using h
  · intro hD y x hx
    obtain ⟨r, hr, hrx⟩ := hD y.unop x.unop (by simpa using hx)
    refine ⟨op r, by simpa using hr, fun h => hrx ?_⟩
    apply op_injective
    simpa using h

end Dense

/-- An element of `Hom_B(D, B)` for a dense left ideal `D`, encoded as a total function that is
additive and left `B`-linear on `D` (values off `D` are irrelevant; see the module docstring). -/
structure DenseHom (B : Type u) [Ring B] where
  /-- The dense left ideal on which the homomorphism is defined. -/
  dom : Submodule B B
  dense : IsDenseLeftIdeal dom
  /-- The homomorphism (junk off `dom`). -/
  toFun : B → B
  map_add' : ∀ x ∈ dom, ∀ y ∈ dom, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ r : B, ∀ x ∈ dom, toFun (r * x) = r * toFun x

namespace DenseHom

variable {B : Type u} [Ring B]

theorem map_zero (f : DenseHom B) : f.toFun 0 = 0 := by
  simpa using f.map_mul' 0 0 f.dom.zero_mem

/-- The genuine homomorphism `dom →ₗ[B] B`. -/
def toLinearMap (f : DenseHom B) : f.dom →ₗ[B] B where
  toFun x := f.toFun x
  map_add' x y := f.map_add' x x.property y y.property
  map_smul' r x := f.map_mul' r x x.property

/-- A homomorphism `D →ₗ[B] B` on a dense left ideal, extended by `0` off `D`. -/
noncomputable def ofLinearMap (D : Submodule B B) (hD : IsDenseLeftIdeal D) (φ : D →ₗ[B] B) :
    DenseHom B := by
  classical
  exact
  { dom := D
    dense := hD
    toFun := fun x => if h : x ∈ D then φ ⟨x, h⟩ else 0
    map_add' := fun x hx y hy => by
      simp only [hx, hy, D.add_mem hx hy, dite_true]
      exact φ.map_add ⟨x, hx⟩ ⟨y, hy⟩
    map_mul' := fun r x hx => by
      have hrx : r * x ∈ D := D.smul_mem r hx
      simp only [hx, hrx, dite_true]
      exact φ.map_smul r ⟨x, hx⟩ }

theorem toLinearMap_ofLinearMap (D : Submodule B B) (hD : IsDenseLeftIdeal D)
    (φ : D →ₗ[B] B) : (ofLinearMap D hD φ).toLinearMap = φ := by
  ext x
  exact dite_eq_left x.property

/-- The zero homomorphism on `B`. -/
def zero : DenseHom B := ⟨⊤, .top, 0, fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- The identity of `B`. -/
def one : DenseHom B := ⟨⊤, .top, id, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Right multiplication `x ↦ x b` (the image of `b` in `Qˡ_max(B)`). -/
def ofElem (b : B) : DenseHom B :=
  ⟨⊤, .top, fun x => x * b, fun x _ y _ => add_mul x y b, fun r x _ => mul_assoc r x b⟩

/-- Pointwise sum on the intersection of the domains. -/
def add (f g : DenseHom B) : DenseHom B where
  dom := f.dom ⊓ g.dom
  dense := f.dense.inf g.dense
  toFun := f.toFun + g.toFun
  map_add' x hx y hy := by
    simp only [Pi.add_apply, f.map_add' x hx.1 y hy.1, g.map_add' x hx.2 y hy.2, add_add_add_comm]
  map_mul' r x hx := by
    simp only [Pi.add_apply, f.map_mul' r x hx.1, g.map_mul' r x hx.2, mul_add]

/-- Pointwise negation. -/
def neg (f : DenseHom B) : DenseHom B where
  dom := f.dom
  dense := f.dense
  toFun := -f.toFun
  map_add' x hx y hy := by simp only [Pi.neg_apply, f.map_add' x hx y hy, neg_add]
  map_mul' r x hx := by simp only [Pi.neg_apply, f.map_mul' r x hx, mul_neg]

/-- The preimage `{x ∈ dom f | f x ∈ E}`, a left ideal. -/
def comapDom (f : DenseHom B) (E : Submodule B B) : Submodule B B where
  carrier := {x | x ∈ f.dom ∧ f.toFun x ∈ E}
  zero_mem' := ⟨f.dom.zero_mem, by
    change f.toFun 0 ∈ E
    rw [f.map_zero]; exact E.zero_mem⟩
  add_mem' := fun {a b} ha hb =>
    ⟨f.dom.add_mem ha.1 hb.1, by
      change f.toFun (a + b) ∈ E
      rw [f.map_add' a ha.1 b hb.1]; exact E.add_mem ha.2 hb.2⟩
  smul_mem' := fun r x hx =>
    ⟨f.dom.smul_mem r hx.1, by
      change f.toFun (r * x) ∈ E
      rw [f.map_mul' r x hx.1]; exact E.smul_mem r hx.2⟩

theorem mem_comapDom {f : DenseHom B} {E : Submodule B B} {x : B} :
    x ∈ f.comapDom E ↔ x ∈ f.dom ∧ f.toFun x ∈ E := Iff.rfl

/-- The preimage of a dense left ideal under a homomorphism on a dense left ideal is dense. -/
theorem dense_comapDom (f : DenseHom B) {E : Submodule B B} (hE : IsDenseLeftIdeal E) :
    IsDenseLeftIdeal (f.comapDom E) := by
  intro y x hx
  obtain ⟨r, hry, hrx⟩ := f.dense y x hx
  obtain ⟨s, hs, hsx⟩ := hE (f.toFun (r * y)) (r * x) hrx
  refine ⟨s * r, ⟨?_, ?_⟩, by rwa [mul_assoc]⟩
  · rw [mul_assoc]; exact f.dom.smul_mem s hry
  · rw [mul_assoc, f.map_mul' s _ hry]; exact hs

/-- Composition "`f` then `g`" on `f⁻¹(dom g)` (Lambek's product `f g`). -/
def comp (f g : DenseHom B) : DenseHom B where
  dom := f.comapDom g.dom
  dense := f.dense_comapDom g.dense
  toFun := g.toFun ∘ f.toFun
  map_add' x hx y hy := by
    simp only [Function.comp_apply, f.map_add' x hx.1 y hy.1, g.map_add' _ hx.2 _ hy.2]
  map_mul' r x hx := by
    simp only [Function.comp_apply, f.map_mul' r x hx.1, g.map_mul' r _ hx.2]

/-- Restriction to `dom f ⊓ E`. -/
def restrict (f : DenseHom B) (E : Submodule B B) (hE : IsDenseLeftIdeal E) : DenseHom B where
  dom := f.dom ⊓ E
  dense := f.dense.inf hE
  toFun := f.toFun
  map_add' x hx y hy := f.map_add' x hx.1 y hy.1
  map_mul' r x hx := f.map_mul' r x hx.1

/-- Agreement on some dense left ideal. -/
def Equiv (f g : DenseHom B) : Prop :=
  ∃ E : Submodule B B, IsDenseLeftIdeal E ∧ ∀ x ∈ E, f.toFun x = g.toFun x

theorem equiv_of_toFun_eq {f g : DenseHom B} (h : f.toFun = g.toFun) : Equiv f g :=
  ⟨⊤, .top, fun x _ => congrFun h x⟩

instance setoid (B : Type u) [Ring B] : Setoid (DenseHom B) where
  r := Equiv
  iseqv :=
    { refl := fun _ => equiv_of_toFun_eq rfl
      symm := fun ⟨E, hE, h⟩ => ⟨E, hE, fun x hx => (h x hx).symm⟩
      trans := fun ⟨E, hE, h⟩ ⟨E', hE', h'⟩ =>
        ⟨E ⊓ E', hE.inf hE', fun x hx => (h x hx.1).trans (h' x hx.2)⟩ }

theorem add_equiv {f f' g g' : DenseHom B} (hf : Equiv f f') (hg : Equiv g g') :
    Equiv (f.add g) (f'.add g') := by
  obtain ⟨E, hE, h⟩ := hf
  obtain ⟨E', hE', h'⟩ := hg
  exact ⟨E ⊓ E', hE.inf hE', fun x hx => by
    simp only [add, Pi.add_apply, h x hx.1, h' x hx.2]⟩

theorem neg_equiv {f f' : DenseHom B} (hf : Equiv f f') : Equiv f.neg f'.neg := by
  obtain ⟨E, hE, h⟩ := hf
  exact ⟨E, hE, fun x hx => by simp only [neg, Pi.neg_apply, h x hx]⟩

theorem comp_equiv {f f' g g' : DenseHom B} (hf : Equiv f f') (hg : Equiv g g') :
    Equiv (f.comp g) (f'.comp g') := by
  obtain ⟨E, hE, h⟩ := hf
  obtain ⟨E', hE', h'⟩ := hg
  refine ⟨(f.restrict E hE).comapDom E', (f.restrict E hE).dense_comapDom hE', fun x hx => ?_⟩
  obtain ⟨⟨-, hxE⟩, hfx⟩ := hx
  change g.toFun (f.toFun x) = g'.toFun (f'.toFun x)
  rw [← h x hxE]
  exact h' _ hfx

end DenseHom

/-- **Utumi's maximal left quotient ring** `Qˡ_max(B) = lim→ Hom_B(D, B)` over dense left
ideals `D` (Lambek §4.3). -/
def MaxLeftQuotientRing (B : Type u) [Ring B] : Type u :=
  Quotient (DenseHom.setoid B)

namespace MaxLeftQuotientRing

variable {B : Type u} [Ring B]

/-- The class of a homomorphism on a dense left ideal. -/
def mk (f : DenseHom B) : MaxLeftQuotientRing B := Quotient.mk _ f

theorem mk_surjective : Function.Surjective (mk : DenseHom B → MaxLeftQuotientRing B) :=
  Quotient.mk_surjective

theorem mk_eq_mk {f g : DenseHom B} : mk f = mk g ↔ DenseHom.Equiv f g := Quotient.eq

theorem mk_eq_mk_of_toFun_eq {f g : DenseHom B} (h : f.toFun = g.toFun) : mk f = mk g :=
  Quotient.sound (DenseHom.equiv_of_toFun_eq h)

instance : Zero (MaxLeftQuotientRing B) := ⟨mk DenseHom.zero⟩
instance : One (MaxLeftQuotientRing B) := ⟨mk DenseHom.one⟩
instance : Add (MaxLeftQuotientRing B) :=
  ⟨Quotient.map₂ DenseHom.add fun _ _ hf _ _ hg => DenseHom.add_equiv hf hg⟩
instance : Neg (MaxLeftQuotientRing B) :=
  ⟨Quotient.map DenseHom.neg fun _ _ hf => DenseHom.neg_equiv hf⟩
/-- Product: `mk f * mk g = mk (f then g)`. -/
instance : Mul (MaxLeftQuotientRing B) :=
  ⟨Quotient.map₂ DenseHom.comp fun _ _ hf _ _ hg => DenseHom.comp_equiv hf hg⟩

theorem zero_def : (0 : MaxLeftQuotientRing B) = mk DenseHom.zero := rfl
theorem one_def : (1 : MaxLeftQuotientRing B) = mk DenseHom.one := rfl
theorem mk_add (f g : DenseHom B) : mk f + mk g = mk (f.add g) := rfl
theorem mk_neg (f : DenseHom B) : -mk f = mk f.neg := rfl
theorem mk_mul (f g : DenseHom B) : mk f * mk g = mk (f.comp g) := rfl

instance : Ring (MaxLeftQuotientRing B) where
  add_assoc a b c := by
    induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq (add_assoc _ _ _)
  zero_add a := by
    induction a using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq (zero_add _)
  add_zero a := by
    induction a using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq (add_zero _)
  add_comm a b := by
    induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq (neg_add_cancel _)
  mul_assoc a b c := by
    induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq rfl
  one_mul a := by
    induction a using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq rfl
  mul_one a := by
    induction a using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq rfl
  zero_mul a := by
    induction a using Quotient.inductionOn with | h f =>
    exact mk_eq_mk_of_toFun_eq (funext fun _ => f.map_zero)
  mul_zero a := by
    induction a using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq rfl
  left_distrib a b c := by
    induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact mk_eq_mk_of_toFun_eq rfl
  right_distrib a b c := by
    induction a using Quotient.inductionOn with | h f =>
    induction b using Quotient.inductionOn with | h g =>
    induction c using Quotient.inductionOn with | h h =>
    refine Quotient.sound ⟨((f.comp h).add (g.comp h)).dom,
      ((f.comp h).add (g.comp h)).dense, fun x hx => ?_⟩
    obtain ⟨⟨hxf, hfx⟩, ⟨hxg, hgx⟩⟩ := hx
    exact h.map_add' _ hfx _ hgx

/-- The canonical embedding `B → Qˡ_max(B)`, `b ↦ (x ↦ x b)`. -/
def ofRing : B →+* MaxLeftQuotientRing B where
  toFun b := mk (DenseHom.ofElem b)
  map_one' := mk_eq_mk_of_toFun_eq (funext fun x => mul_one x)
  map_mul' a b := mk_eq_mk_of_toFun_eq (funext fun x => (mul_assoc x a b).symm)
  map_zero' := mk_eq_mk_of_toFun_eq (funext fun x => mul_zero x)
  map_add' a b := mk_eq_mk_of_toFun_eq (funext fun x => mul_add x a b)

theorem ofRing_apply (b : B) : ofRing b = mk (DenseHom.ofElem b) := rfl

theorem ofRing_injective : Function.Injective (ofRing : B →+* MaxLeftQuotientRing B) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  obtain ⟨E, hE, h⟩ := mk_eq_mk.1 hb
  exact hE.eq_zero_of_forall_mul_eq_zero fun d hd => by
    simpa [DenseHom.ofElem, DenseHom.zero] using h d hd

instance [Nontrivial B] : Nontrivial (MaxLeftQuotientRing B) :=
  ofRing_injective.nontrivial

/-- For `d` in the domain of `f`, `d · [f] = f(d)` in `Qˡ_max(B)`: every element of
`Qˡ_max(B)` is brought back into `B` by a dense left ideal. -/
theorem ofRing_mul_mk (f : DenseHom B) {d : B} (hd : d ∈ f.dom) :
    ofRing d * mk f = ofRing (f.toFun d) :=
  mk_eq_mk_of_toFun_eq (funext fun x => f.map_mul' x d hd)

end MaxLeftQuotientRing

/-- **Utumi's maximal right quotient ring** `Qʳ_max(A) = lim→ Hom_A(D, A)` over dense right
ideals `D`, realised as `(Qˡ_max(Aᵐᵒᵖ))ᵐᵒᵖ` (see the module docstring for the bookkeeping). -/
def MaxRightQuotientRing (A : Type u) [Ring A] : Type u :=
  (MaxLeftQuotientRing Aᵐᵒᵖ)ᵐᵒᵖ

namespace MaxRightQuotientRing

variable {A : Type u} [Ring A]

instance : Ring (MaxRightQuotientRing A) :=
  inferInstanceAs (Ring (MaxLeftQuotientRing Aᵐᵒᵖ)ᵐᵒᵖ)

/-- The canonical embedding `A → Qʳ_max(A)`, `a ↦ (x ↦ a x)`. -/
def ofRing : A →+* MaxRightQuotientRing A where
  toFun a := op (MaxLeftQuotientRing.ofRing (op a))
  map_one' := by simp only [op_one, map_one]; rfl
  map_mul' a b := by
    simp only [op_mul, map_mul]; rfl
  map_zero' := by simp only [op_zero, map_zero]; rfl
  map_add' a b := by simp only [op_add, map_add]; rfl

theorem ofRing_injective : Function.Injective (ofRing : A →+* MaxRightQuotientRing A) :=
  fun _ _ h => op_injective (MaxLeftQuotientRing.ofRing_injective (op_injective h))

instance [Nontrivial A] : Nontrivial (MaxRightQuotientRing A) :=
  ofRing_injective.nontrivial

end MaxRightQuotientRing

end DartLean
