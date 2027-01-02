/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # The back sheet and its dictionary -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

/-- Data of the strict mirror. Laws separate (for unconditional
choice of data). `perp`, `orth` should automatically clip to their
host. -/
structure Mirror (C : Sheet) where
  /-- The sheet serving as the back side. -/
  cat : Sheet
  /-- The equivalence between objects of `C` and of the back sheet. -/
  ob : C.Ob ≃ cat.Ob
  /-- The equivalence between arrows of `C` and of the back sheet. -/
  arr : C.Arr ≃ cat.Arr
  /-- The map sending a cut of an object to a cut of the back sheet. -/
  perp : C.Ob → C.Cut → cat.Cut
  /-- The map sending a back cut over an object to a cut of `C`. -/
  orth : C.Ob → cat.Cut → C.Cut

variable {C : Sheet}

/-- Core laws of the strict mirror. -/
structure Mirror.Laws (m : C.Mirror) : Prop where
  arr_on (f) : m.arr f :ₒ m.ob f.tgt ⟶ m.ob f.src
  ob_zero : m.ob 0 = 0
  ob_plus (X Y) : m.ob (X ⊞ Y) = m.ob X ⊞ m.ob Y
  arr_id (X) : m.arr X.id = (m.ob X).id
  arr_comp {f g : C.Arr} : f.tgt = g.src → m.arr (g ⊚ f) = m.arr f ⊚ m.arr g
  arr_add {f g : C.Arr} : f.Par g → m.arr (f + g) = m.arr f + m.arr g
  arr_fst (X Y) : m.arr (X.fst Y) = (m.ob X).inl (m.ob Y)
  arr_snd (X Y) : m.arr (X.snd Y) = (m.ob X).inr (m.ob Y)
  perp_le (X U) : m.perp X U ≤ (m.ob X).full
  orth_le (X V) : m.orth X V ≤ X.full
  perp_orth (X V) : m.perp X (m.orth X V) = V ⊓ (m.ob X).full
  orth_perp (X U) : m.orth X (m.perp X U) = U ⊓ X.full
  perp_anti (X) : Antitone (m.perp X)
  orth_anti (X) : Antitone (m.orth X)
  perp_comap (f : C.Arr) {U} : U ≤ f.tgt.full →
    m.perp f.src (f.comap U) = (m.arr f).map (m.perp f.tgt U)

/-- Existence (via a seed). -/
class MirrorExists : Prop where
  mirror (C : Sheet) : ∃ m : C.Mirror, m.Laws

/-- Package including instances. -/
structure BackKit (C : Sheet) extends C.Mirror where
  /-- The abelian structure on the back sheet when `C` is abelian. -/
  ab [C.Ab] : cat.Ab
  /-- The tensor structure on the back sheet when `C` has one. -/
  tens [C.Tensor] : cat.Tensor
  /-- The rectangle structure on the back sheet when `C` satisfies the hypotheses. -/
  rect [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] :
    letI := tens; cat.Rectangle
  bi [C.Tensor] [C.Biexact] : let := tens; cat.Biexact
  /-- The charge on the back sheet corresponding to a charge on `C`. -/
  charge : C.Charge → cat.Charge
  /-- The length structure on the back sheet when `C` has one. -/
  length [C.Length] : cat.Length
  ranked [C.Length] [C.Ranked] : let := length; cat.Ranked
  complete [C.Length] [C.Complete] : let := length; cat.Complete
  prod [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    let := tens; let := rect; let := length; cat.ProductLength

namespace BackKit

attribute [local instance] ab tens rect length

/-- Compatibility laws. -/
structure Laws (k : C.BackKit) : Prop extends k.toMirror.Laws where
  arr_incl [C.Ab] (X U) : k.arr (X.incl U) = (k.ob X).proj (k.perp X U)
  arr_proj [C.Ab] (X U) : k.arr (X.proj U) = (k.ob X).incl (k.perp X U)
  ob_one [C.Tensor] : k.ob 1 = 1
  ob_mul [C.Tensor] (X Y) : k.ob (X*Y) = k.ob X * k.ob Y
  arr_mul [C.Tensor] (f g) : k.arr (f*g) = k.arr f * k.arr g
  arr_swap [C.Tensor] (X Y) : k.arr (X.swap Y) = (k.ob Y).swap (k.ob X)
  charge_perp (q : C.Charge) {X U} : U ≤ X.full →
    k.charge q (k.perp X U) = q.obj X - q U
  len_perp [C.Length] {X U} : U ≤ X.full → len (k.perp X U) = X.rk - len U

/-- Opaque boundary for package data. -/
@[no_expose] noncomputable def pick (C : Sheet) :
    {k : C.BackKit // (∃ k' : C.BackKit, k'.Laws) → k.Laws} :=
  Classical.choice ⟨by
  classical
  by_cases h : ∃ k : C.BackKit, k.Laws
  · exact ⟨h.choose, fun _ => h.choose_spec⟩
  exact ⟨{
    cat := C
    ob := Equiv.refl _
    arr := Equiv.refl _
    perp := fun _ => id
    orth := fun _ => id
    ab := inferInstance
    tens := inferInstance
    rect := inferInstance
    bi := inferInstance
    charge := id
    length := inferInstance
    ranked := inferInstance
    complete := inferInstance
    prod := inferInstance
  }, fun e => (h e).elim⟩⟩
end BackKit

/-- A chosen back kit for the sheet `C`. -/
def backKit (C : Sheet) : C.BackKit := (BackKit.pick C).val

/-- Service asserting the laws. -/
class BackAPI : Prop where
  laws (C : Sheet) : C.backKit.Laws

/-- The back sheet of `C`, the category of its back kit. -/
def Back (C : Sheet) : Sheet := C.backKit.cat

instance [C.Ab] : C.Back.Ab := C.backKit.ab
instance [C.Tensor] : C.Back.Tensor := C.backKit.tens
instance [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] : C.Back.Rectangle := C.backKit.rect
instance [C.Tensor] [C.Biexact] : C.Back.Biexact := C.backKit.bi
instance [C.Length] : C.Back.Length := C.backKit.length
instance [C.Length] [C.Ranked] : C.Back.Ranked := C.backKit.ranked
instance [C.Length] [C.Complete] : C.Back.Complete := C.backKit.complete
instance [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    C.Back.ProductLength := C.backKit.prod

/-- The object of the back sheet corresponding to an object of `C`. -/
def Ob.back : C.Ob → C.Back.Ob := C.backKit.ob
/-- The object of `C` corresponding to a back-sheet object. -/
def Ob.front : C.Back.Ob → C.Ob := C.backKit.ob.symm
/-- The arrow of the back sheet corresponding to an arrow of `C`. -/
def Arr.back : C.Arr → C.Back.Arr := C.backKit.arr
/-- The arrow of `C` corresponding to a back-sheet arrow. -/
def Arr.front : C.Back.Arr → C.Arr := C.backKit.arr.symm

/-- From the primal cut to a cut on `X.back`. First clip to `X`. -/
def Ob.perp : C.Ob → C.Cut → C.Back.Cut := C.backKit.perp

/-- From a cut on `X.back` (else first clip) to a primal cut. -/
def Ob.orth : C.Ob → C.Back.Cut → C.Cut := C.backKit.orth

/-- The charge of `C` transferred to the back sheet. -/
def Charge.back : C.Charge → C.Back.Charge := C.backKit.charge

namespace Ob

@[simp] theorem front_back (X : C.Ob) : X.back.front = X :=
  C.backKit.ob.symm_apply_apply X

@[simp] theorem back_front (Y : C.Back.Ob) : Y.front.back = Y :=
  C.backKit.ob.apply_symm_apply Y

variable [C.Tensor]

end Ob

namespace Arr

@[simp] theorem front_back (f : C.Arr) : f.back.front = f :=
  C.backKit.arr.symm_apply_apply f

@[simp] theorem back_front (g : C.Back.Arr) : g.front.back = g :=
  C.backKit.arr.apply_symm_apply g

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
