/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Expr.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Plus

/-!
# The universal Studio on letters

Wires modulo equality in all Sheet models. We need the universal property
only with respect to Sheets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Log
open Sheet
variable {I : Type 1} {C : Sheet} [C.Tensor] {x y z u : Expr I}

lemma Wire.src_eval (a : I → C.Ob) (w : Wire I) : (w.eval a).src = w.src.eval a := by
  induction w <;> simp [src, eval, *]
lemma Wire.tgt_eval (a : I → C.Ob) (w : Wire I) : (w.eval a).tgt = w.tgt.eval a := by
  induction w <;> simp [tgt, eval, *]

/-- A valid wire `w` with source `x` and target `y`. -/
structure Wire.On (w : Wire I) (x y : Expr I) : Prop where
  valid : w.Valid
  src : w.src = x
  tgt : w.tgt = y

/-- The relation identifying wires from `x` to `y` that evaluate equally in every tensor sheet. -/
def Wire.eqv (x y : Expr I) : Setoid {w : Wire I // w.On x y} where
  r f g := ∀ {D : Sheet} [D.Tensor] (a : I → D.Ob), f.val.eval a = g.val.eval a
  iseqv := by
    constructor
    · intros; rfl
    · intro _ _ h _ _ a; exact (h a).symm
    · intro _ _ _ h k _ _ a; exact (h a).trans (k a)

/-- Formal morphisms from `x` to `y`: wires modulo equality in all sheet models. -/
def Hom (x y : Expr I) := Quotient (Wire.eqv x y)

/-- The formal morphism represented by a wire from `x` to `y`. -/
def Wire.hom (w : Wire I) (hw : w.On x y) : Hom x y :=
  Quotient.mk _ ⟨w,hw⟩

namespace Hom

/-- A chosen wire representing the formal morphism `f`. -/
def rep (f : Hom x y) : Wire I := (Quotient.out f).val
lemma rep_on (f : Hom x y) : f.rep.On x y := (Quotient.out f).property
lemma rep_eq (f : Hom x y) : f.rep.hom f.rep_on = f := Quotient.out_eq _

/-- Evaluation of a formal morphism as an arrow in `C`, via its representative wire. -/
def eval (a : I → C.Ob) (f : Hom x y) := f.rep.eval a

lemma eval_hom (a : I → C.Ob) (w : Wire I) (hw : w.On x y) :
    (w.hom hw).eval a = w.eval a :=
  Quotient.exact (rep_eq (w.hom hw)) a

lemma ext {f g : Hom x y}
    (h : ∀ {D : Sheet} [D.Tensor] (a : I → D.Ob), f.eval a = g.eval a) :
    f = g := by
  rw [← f.rep_eq, ← g.rep_eq]
  exact Quotient.sound h

@[simp] lemma src_eval (a : I → C.Ob) (f : Hom x y) :
    (f.eval a).src = x.eval a := by rw [eval, Wire.src_eval, f.rep_on.src]
@[simp] lemma tgt_eval (a : I → C.Ob) (f : Hom x y) :
    (f.eval a).tgt = y.eval a := by rw [eval, Wire.tgt_eval, f.rep_on.tgt]

instance : Add (Hom x y) :=
  ⟨fun f g => (f.rep.add g.rep).hom
    ⟨by rw [Wire.Valid]; exact ⟨f.rep_on.valid, g.rep_on.valid,
        f.rep_on.src.trans g.rep_on.src.symm, f.rep_on.tgt.trans g.rep_on.tgt.symm⟩,
     by rw [Wire.src]; exact f.rep_on.src,
     by rw [Wire.tgt]; exact f.rep_on.tgt⟩⟩

@[simp] lemma eval_add (a : I → C.Ob) (f g : Hom x y) :
    eval a (f+g) = eval a f + eval a g := by
  change eval a ((f.rep.add g.rep).hom _) = _
  rw [eval_hom, Wire.eval]; rfl

instance : Neg (Hom x y) :=
  ⟨fun f => f.rep.neg.hom
    ⟨by rw [Wire.Valid]; exact f.rep_on.valid,
     by rw [Wire.src]; exact f.rep_on.src,
     by rw [Wire.tgt]; exact f.rep_on.tgt⟩⟩

@[simp] lemma eval_neg (a : I → C.Ob) (f : Hom x y) : eval a (-f) = -(eval a f) := by
  change eval a (f.rep.neg.hom _) = _
  rw [eval_hom, Wire.eval]; rfl

/-- Composition of formal morphisms. -/
def comp (g : Hom y z) (f : Hom x y) : Hom x z :=
  (g.rep.comp f.rep).hom
    ⟨by rw [Wire.Valid]; exact ⟨g.rep_on.valid, f.rep_on.valid,
        f.rep_on.tgt.trans g.rep_on.src.symm⟩,
     by rw [Wire.src]; exact f.rep_on.src,
     by rw [Wire.tgt]; exact g.rep_on.tgt⟩

/-- Tensor product of formal morphisms. -/
def mul (f : Hom x y) (g : Hom z u) : Hom (x*z) (y*u) :=
  (f.rep.mul g.rep).hom
    ⟨by rw [Wire.Valid]; exact ⟨f.rep_on.valid,g.rep_on.valid⟩,
     by rw [Wire.src, f.rep_on.src, g.rep_on.src],
     by rw [Wire.tgt, f.rep_on.tgt, g.rep_on.tgt]⟩

/-- The identity formal morphism of `x`. -/
def id (x : Expr I) : Hom x x :=
  (Wire.id x).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩
@[simp] lemma eval_id (a : I → C.Ob) (x : Expr I) :
    eval a (id x) = (x.eval a).id := by rw [id, eval_hom, Wire.eval]

/-- The zero formal morphism from `x` to `y`. -/
def zero (x y : Expr I) : Hom x y :=
  (Wire.zero x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩
@[simp] lemma eval_zero (a : I → C.Ob) (x y : Expr I) :
    eval a (zero x y) = (x.eval a).zero (y.eval a) := by rw [zero, eval_hom, Wire.eval]

/-- The formal first projection from `x ⊞ y`. -/
def fst (x y : Expr I) : Hom (x ⊞ y) x :=
  (Wire.fst x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩
@[simp] lemma eval_fst (a : I → C.Ob) (x y : Expr I) :
    eval a (fst x y) = (x.eval a).fst (y.eval a) := by rw [fst, eval_hom, Wire.eval]

/-- The formal second projection from `x ⊞ y`. -/
def snd (x y : Expr I) : Hom (x ⊞ y) y :=
  (Wire.snd x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩
@[simp] lemma eval_snd (a : I → C.Ob) (x y : Expr I) :
    eval a (snd x y) = (x.eval a).snd (y.eval a) := by rw [snd, eval_hom, Wire.eval]

/-- The formal first inclusion into `x ⊞ y`. -/
def inl (x y : Expr I) : Hom x (x ⊞ y) :=
  (Wire.inl x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩
@[simp] lemma eval_inl (a : I → C.Ob) (x y : Expr I) :
    eval a (inl x y) = (x.eval a).inl (y.eval a) := by rw [inl, eval_hom, Wire.eval]

/-- The formal second inclusion into `x ⊞ y`. -/
def inr (x y : Expr I) : Hom y (x ⊞ y) :=
  (Wire.inr x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩
@[simp] lemma eval_inr (a : I → C.Ob) (x y : Expr I) :
    eval a (inr x y) = (x.eval a).inr (y.eval a) := by rw [inr, eval_hom, Wire.eval]

/-- The formal symmetry `x * y ⟶ y * x`. -/
def swap (x y : Expr I) : Hom (x * y) (y * x) :=
  (Wire.swap x y).hom ⟨by simp [Wire.Valid], by rw [Wire.src], by rw [Wire.tgt]⟩
@[simp] lemma eval_swap (a : I → C.Ob) (x y : Expr I) :
    eval a (swap x y) = (x.eval a).swap (y.eval a) := by rw [swap, eval_hom, Wire.eval]

instance : Zero (Hom x y) := ⟨zero x y⟩

@[simp] lemma eval_zero' (a : I → C.Ob) : eval a (0 : Hom x y) = (x.eval a).zero (y.eval a) :=
  eval_zero a x y
@[simp] lemma eval_comp (a : I → C.Ob) (g : Hom y z) (f : Hom x y) :
    eval a (g.comp f) = eval a g ⊚ eval a f := by rw [comp, eval_hom, Wire.eval]; rfl
@[simp] lemma eval_mul (a : I → C.Ob) (f : Hom x y) (g : Hom z u) :
    eval a (f.mul g) = eval a f * eval a g := by rw [mul, eval_hom, Wire.eval]; rfl

instance : AddCommGroup (Hom x y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := by apply ext; intros; simp only [eval_add]; apply Arr.add_assoc_of <;> simp
  add_zero f := by apply ext; intros; simp [Arr.add_zero_arr]
  zero_add f := by
    apply ext; intros; simp only [eval_add, eval_zero']; rw [Arr.add_comm_of,
      Arr.add_zero_arr]; simp
  add_comm f g := by apply ext; intros; simp only [eval_add]; apply Arr.add_comm_of; simp
  neg_add_cancel f := by
    apply ext; intros; simp only [eval_add, eval_neg, eval_zero']; rw [Arr.add_comm_of,
      Arr.add_neg_arr] <;> simp

/-- The preadditive structure with biproducts on expressions and formal morphisms. -/
@[reducible] def pad (I : Type 1) : Builder.Preadd (Expr I) Hom where
  id := id
  comp := comp
  plus := (· ⊞ ·)
  inl := inl
  inr := inr
  fst := fst
  snd := snd
  id_comp f := by apply ext; intros; simp
  comp_id f := by apply ext; intros; simp
  comp_assoc f g h := by apply ext; intros; simp; rfl
  comp_add h f g := by apply ext; intros; simp only [eval_comp, eval_add]; apply Arr.comp_add; simp
  add_comp f g h := by apply ext; intros; simp only [eval_comp, eval_add]; apply Arr.add_comp; simp
  fst_inl x y := by apply ext; intros; simp
  fst_inr x y := by apply ext; intros; simp
  snd_inl x y := by apply ext; intros; simp
  snd_inr x y := by apply ext; intros; simp
  biprod x y := by
    apply ext; intros
    simp only [eval_add, eval_comp, eval_inl, eval_fst, eval_inr, eval_snd, eval_id,
        Expr.eval_plus]
    apply Arr.ext
    · rfl
    · rfl
    · intro z
      rw [Arr.add_apply]
      · exact Ob.zip_fst_snd _ _ _
      · exact ⟨rfl,rfl⟩

@[simp] lemma eval_transport (a : I → C.Ob) (h : x = y) :
    eval a ((pad I).transport h) = (x.eval a).id := by
  cases h
  exact eval_id ..

lemma eval_pad_comp (a : I → C.Ob) (g : Hom y z) (f : Hom x y) :
    eval a ((pad I).comp g f) = eval a g ⊚ eval a f := eval_comp ..
lemma eval_pad_id (a : I → C.Ob) (x : Expr I) :
    eval a ((pad I).id x) = (x.eval a).id := eval_id ..

end Hom

/-- The universal `Studio` on letters `I`: expressions as objects and formal wires as morphisms. -/
@[reducible] def studio (I : Type 1) : Studio where
  Obj := Expr I
  Hom := Hom
  toPreadd := Hom.pad I
  zero := 0
  tensor := Hom.mul
  braid := Hom.swap
  id_zero := by
    apply Hom.ext; intros; simp only [Hom.eval_id, Expr.eval_zero, Hom.eval_zero']
    refine Arr.ext rfl rfl fun z => ?_
    simpa using (Ob.id 0).apply_mem z
  tensor_id x y := by apply Hom.ext; intros; simp [Ob.id_mul]
  tensor_comp f g h k := by
    apply Hom.ext; intros; simp only [Hom.eval_mul, Hom.eval_comp]; rw [Arr.comp_mul_comp] <;> simp
  tensor_add f g h := by
    apply Hom.ext; intros; simp only [Hom.eval_mul, Hom.eval_add]; rw [Arr.mul_add_arr]; simp
  tensor_one f := by apply Hom.ext; intros; simp [Ob.id_one]
  one_tensor f := by apply Hom.ext; intros; simp [Ob.id_one]
  tensor_assoc f g h := by apply Hom.ext; intros; simp [mul_assoc]
  braid_braid x y := by apply Hom.ext; intros; simp
  braid_nat f g := by
    apply Hom.ext; intros; simp only [Hom.eval_comp, Hom.eval_swap, Hom.eval_mul]; apply
        Ob.swap_nat_on <;> simp
  braid_mul x y z := by
    apply Hom.ext; intros
    simp only [Hom.eval_swap, Expr.eval_mul, Hom.eval_comp, Hom.eval_transport, mul_assoc,
        Hom.eval_mul, Hom.eval_id, Arr.src_mul, Ob.src_id, Ob.src_swap, Arr.comp_id, Arr.tgt_mul,
        Ob.tgt_id, Ob.tgt_swap, Arr.id_comp, Arr.tgt_comp]
    exact Tensor.braid_mul ..

end OAI.NumberTheory.BSD.RADCOM.Log
