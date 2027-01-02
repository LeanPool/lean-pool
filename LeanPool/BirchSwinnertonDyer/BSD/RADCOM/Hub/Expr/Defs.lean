/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-! # Formal expressions and wires over letters -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Log
open Sheet

variable {I J : Type 1}

/-- Syntax trees built from letters, zero and one by formal sum and product. -/
inductive Term (I : Type 1)
  | atom (i : I)
  | zero
  | one
  | plus (x y : Term I)
  | mul (x y : Term I)

variable {α : Type 1} [Zero α] [HasPlus α] [Monoid α]

/-- Evaluation of a term in an algebra with zero, `⊞` and multiplication. -/
def Term.eval (g : I → α) : Term I → α
  | .atom i => g i
  | .zero => 0
  | .one => 1
  | .plus x y => x.eval g ⊞ y.eval g
  | .mul x y => x.eval g * y.eval g

/-- The relation identifying terms that evaluate equally in every monoid with zero and `⊞`. -/
def Term.eqv (I : Type 1) : Setoid (Term I) where
  r x y := ∀ {D : Type 1} [Zero D] [HasPlus D] [Monoid D] (g : I → D), x.eval g = y.eval g
  iseqv := by
    constructor
    · intros; rfl
    · intro x y h _ _ _ _ g; exact (h g).symm
    · intro x y z h k _ _ _ _ g; exact (h g).trans (k g)

/-- Formal expressions: terms modulo equality in all evaluations. -/
def Expr (I : Type 1) := Quotient (Term.eqv I)

/-- The expression represented by a term. -/
def Term.code : Term I → Expr I := Quotient.mk _

namespace Expr

/-- Evaluation of an expression under an assignment of the letters. -/
def eval (g : I → α) : Expr I → α :=
  Quotient.lift (Term.eval g) (fun _ _ h => h g)

lemma ext {x y : Expr I}
    (h : ∀ {D : Type 1} [Zero D] [HasPlus D] [Monoid D] (g : I → D), x.eval g = y.eval g) :
    x = y := by
  induction x, y using Quotient.inductionOn₂
  exact Quotient.sound h

/-- The expression consisting of the single letter `i`. -/
def atom (i : I) : Expr I := (Term.atom i).code
instance : Zero (Expr I) := ⟨Term.zero.code⟩
instance : One (Expr I) := ⟨Term.one.code⟩
instance : HasPlus (Expr I) :=
  ⟨Quotient.map₂ Term.plus (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩
instance : Mul (Expr I) :=
  ⟨Quotient.map₂ Term.mul (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩

@[simp] lemma eval_atom (g : I → α) (i : I) : (atom i).eval g = g i := rfl
@[simp] lemma eval_zero (g : I → α) : eval g 0 = 0 := rfl
@[simp] lemma eval_one (g : I → α) : eval g 1 = 1 := rfl
@[simp] lemma eval_plus (g : I → α) (x y : Expr I) :
    eval g (x ⊞ y) = eval g x ⊞ eval g y := by
  induction x, y using Quotient.inductionOn₂; rfl
@[simp] lemma eval_mul (g : I → α) (x y : Expr I) :
    eval g (x * y) = eval g x * eval g y := by
  induction x, y using Quotient.inductionOn₂; rfl

instance : Monoid (Expr I) where
  one_mul x := by apply ext; intros; simp
  mul_one x := by apply ext; intros; simp
  mul_assoc x y z := by apply ext; intros; simp [mul_assoc]

@[elab_as_elim, induction_eliminator] lemma induction
    {motive : Expr I → Prop}
    (atom : ∀ i, motive (.atom i))
    (zero : motive 0)
    (one : motive 1)
    (plus : ∀ x y, motive x → motive y → motive (x ⊞ y))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (x : Expr I) : motive x := by
  induction x using Quotient.inductionOn with | _ x =>
  induction x with
  | atom i => exact atom i
  | zero => exact zero
  | one => exact one
  | plus x y h k => exact plus _ _ h k
  | mul x y h k => exact mul _ _ h k

@[simp] lemma eval_eval (f : I → Expr J) (g : J → α) (x : Expr I) :
    eval g (eval f x) = eval (fun i => eval g (f i)) x := by
  induction x <;> simp [*]

@[simp] lemma eval_self (x : Expr I) : eval atom x = x := by
  induction x <;> simp [*]

end Expr

/-- Raw arrow syntax. `Valid` for well-wired expressions. -/
inductive Wire (I : Type 1)
  | id (x : Expr I)
  | zero (x y : Expr I)
  | fst (x y : Expr I)
  | snd (x y : Expr I)
  | inl (x y : Expr I)
  | inr (x y : Expr I)
  | add (f g : Wire I)
  | neg (f : Wire I)
  | comp (g f : Wire I)
  | mul (f g : Wire I)
  | swap (x y : Expr I)

namespace Wire

/-- The source expression of a wire. -/
def src : Wire I → Expr I
  | .id x => x
  | .zero x _ => x
  | .fst x y => x ⊞ y
  | .snd x y => x ⊞ y
  | .inl x _ => x
  | .inr _ y => y
  | .add f _ => f.src
  | .neg f => f.src
  | .comp _ g => g.src
  | .mul f g => f.src * g.src
  | .swap x y => x * y
/-- The target expression of a wire. -/
def tgt : Wire I → Expr I
  | .id x => x
  | .zero _ y => y
  | .fst x _ => x
  | .snd _ y => y
  | .inl x y => x ⊞ y
  | .inr x y => x ⊞ y
  | .add f _ => f.tgt
  | .neg f => f.tgt
  | .comp f _ => f.tgt
  | .mul f g => f.tgt * g.tgt
  | .swap x y => y * x

/-- A wire is valid when sources and targets match in every sum and composition it contains. -/
def Valid : Wire I → Prop
  | .add f g => f.Valid ∧ g.Valid ∧ f.src = g.src ∧ f.tgt = g.tgt
  | .neg f => f.Valid
  | .comp f g => f.Valid ∧ g.Valid ∧ g.tgt = f.src
  | .mul f g => f.Valid ∧ g.Valid
  | .id _ | .zero .. | .fst .. | .snd .. | .inl .. | .inr .. | .swap .. => True

/-- Interpretation of a wire as an arrow of a tensor sheet `C`, given objects for the letters. -/
noncomputable def eval {C : Sheet} [C.Tensor] (a : I → C.Ob) : Wire I → C.Arr
  | .id x => (x.eval a).id
  | .zero x y => (x.eval a).zero (y.eval a)
  | .fst x y => (x.eval a).fst (y.eval a)
  | .snd x y => (x.eval a).snd (y.eval a)
  | .inl x y => (x.eval a).inl (y.eval a)
  | .inr x y => (x.eval a).inr (y.eval a)
  | .add f g => f.eval a + g.eval a
  | .neg f => -f.eval a
  | .comp f g => f.eval a ⊚ g.eval a
  | .mul f g => f.eval a * g.eval a
  | .swap x y => (x.eval a).swap (y.eval a)

end Wire
end OAI.NumberTheory.BSD.RADCOM.Log
