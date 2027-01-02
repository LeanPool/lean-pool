/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.DFinsupp.BigOperators

/-! # Syntax of guards, boards and operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine

open scoped Classical in
/-- Base grammar. -/
structure Alphabet where
  /-- The type of source tags. -/
  Tag : Type 1
  /-- The type of targets. -/
  Target : Type 1
  /-- The additive group of coefficients for each tag and target. -/
  Coef : Tag → Target → Type
  [group (k : Tag) (a : Target) : AddCommGroup (Coef k a)]
  /-- The type of sensors on each target. -/
  Sensor : Target → Type 1

open scoped Classical in
attribute [instance] Alphabet.group

namespace Alphabet

variable (s : Alphabet)

open scoped Classical in
/-- A type large enough to index many things. -/
def Fund : Type 1 :=
  ℕ ⊕ ℝ ⊕ s.Tag ⊕ s.Target ⊕ (Σ k a, s.Coef k a) ⊕ (Σ a, s.Sensor a)

open scoped Classical in
/-- Owns a block of memory. See `Decode`. -/
structure Owner where
  /-- The real time of the owner. -/
  time : ℝ
  /-- The natural number level of the owner. -/
  level : ℕ
  /-- The natural number nonce of the owner. -/
  nonce : ℕ
  /-- The handle of the owner, an element of `s.Fund`. -/
  handle : s.Fund

open scoped Classical in
/-- Address partitioned by owner. -/
structure Store where
  /-- The owner of the block in which the address lies. -/
  owner : s.Owner
  /-- The identifier of the address within the owner's block. -/
  localId : s.Fund

open scoped Classical in
/-- A self-embedding of memory. -/
abbrev Socket := s.Store ↪ s.Store

open scoped Classical in
/-- Name of a source. -/
structure Key where
  /-- The tag of the named source. -/
  tag : s.Tag
  /-- The real time of the named source. -/
  time : ℝ
  /-- The store address of the named source. -/
  store : s.Store

open scoped Classical in
/-- Expressions. -/
abbrev Expr (a : s.Target) :=
  Π₀ k : s.Key, s.Coef k.tag a

open scoped Classical in
/-- One test. -/
structure Claim where
  /-- The target of the test. -/
  target : s.Target
  /-- The sensor on `target` used by the test. -/
  sensor : s.Sensor target
  /-- The real offset of the test. -/
  offset : ℝ
  /-- The expression on `target` that is tested. -/
  expr : s.Expr target

open scoped Classical in
/-- Finite sets of claims of `s`. -/
abbrev Guard := Finset s.Claim
open scoped Classical in
/-- Finite sets of owners of `s`. -/
abbrev Board := Finset s.Owner

open scoped Classical in
/-- Action by wiring. -/
abbrev WireMap (a b : s.Target) :=
  ∀ k, s.Coef k a →+ s.Coef k b

variable {s} {a b : s.Target}

open scoped Classical in
/-- The key with the same tag, time increased by `d` and store mapped through the socket `f`. -/
@[implicit_reducible] def Key.rename (f : s.Socket) (d : ℝ) (k : s.Key) : s.Key :=
  ⟨k.tag,k.time+d,f k.store⟩

open scoped Classical in
theorem Key.rename_inj (f : s.Socket) (d : ℝ) : Function.Injective (rename f d) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp [rename]

open scoped Classical in
theorem Key.mem_range (f : s.Socket) (d : ℝ) (k : s.Key)
    (h : k.store ∈ Set.range f) : ∃ j, Key.rename f d j = k := by
  obtain ⟨j,e⟩ := h
  exact ⟨⟨k.tag,k.time-d,j⟩,by simp [Key.rename,e]⟩

namespace Expr

open scoped Classical in
/-- The additive map on expressions applying the wire map `f` to the coefficient of each key. -/
def map (f : s.WireMap a b) : s.Expr a →+ s.Expr b :=
  DFinsupp.mapRange.addMonoidHom fun k => f k.tag

open scoped Classical in
@[simp] theorem map_apply (f : s.WireMap a b) (x) (k) :
    map f x k = f k.tag (x k) := rfl

open scoped Classical in
/-- The additive map on expressions keeping only the keys whose store lies in `U`. -/
def cut (U : Set s.Store) : s.Expr a →+ s.Expr a :=
  DFinsupp.filterAddMonoidHom _ fun k => k.store ∈ U

open scoped Classical in
@[simp] theorem cut_apply (U : Set s.Store) (x : s.Expr a) (k) :
    cut U x k = if k.store ∈ U then x k else 0 := rfl

open scoped Classical in
/-- Look inside a socket (no time shift). -/
def peek (f : s.Socket) : s.Expr a →+ s.Expr a where
  toFun x := DFinsupp.comapDomain _ (Key.rename_inj f 0) x
  map_zero' := DFinsupp.ext fun _ => rfl
  map_add' _ _ := DFinsupp.ext fun _ => rfl

open scoped Classical in
@[simp] theorem peek_apply (f : s.Socket) (x : s.Expr a) (k) :
    peek f x k = x (Key.rename f 0 k) := rfl

open scoped Classical in
/-- Rename by plugging into a socket, with time shift. -/
def post (f : s.Socket) (d : ℝ) : s.Expr a →+ s.Expr a :=
  DFinsupp.sumAddHom fun k => DFinsupp.singleAddHom (fun i : s.Key => s.Coef i.tag a)
      (Key.rename f d k)

open scoped Classical in
@[simp] theorem post_single (f : s.Socket) (d : ℝ) (k) (x) :
    post f d (DFinsupp.single k x : s.Expr a) = DFinsupp.single (Key.rename f d k) x :=
  by unfold post; rw [DFinsupp.sumAddHom_single]; rfl

open scoped Classical in
@[simp] theorem post_apply (f : s.Socket) (d : ℝ) (x : s.Expr a) (k) :
    post f d x (Key.rename f d k) = x k := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i b x _ _ ih =>
    by_cases h : k = i
    · subst i; simp [ih]
    · simp [ih,DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne ((Key.rename_inj f d).ne h)]

open scoped Classical in
theorem post_off (f : s.Socket) (d : ℝ) (x : s.Expr a) (k)
    (h : k.store ∉ Set.range f) : post f d x k = 0 := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i b x _ _ ih =>
    have : k ≠ Key.rename f d i := fun e => h ⟨i.store, by rw [e]; rfl⟩
    simp [ih,DFinsupp.single_eq_of_ne this]

end Expr

open scoped Classical in
/-- An operation uniformly rewriting expressions. -/
abbrev Op (s : Alphabet) := ∀ a, s.Expr a →+ s.Expr a

open scoped Classical in
/-- The operation given by the constant expression `Expr.post f d` for the socket `f`. -/
def post (f : s.Socket) (d : ℝ) : s.Op := fun _ => Expr.post f d
open scoped Classical in
/-- The operation given by the constant expression `Expr.peek f` for the socket `f`. -/
def peek (f : s.Socket) : s.Op := fun _ => Expr.peek f
open scoped Classical in
/-- The operation applying `Expr.cut U` at every target. -/
def cut (U : Set s.Store) : s.Op := fun _ => Expr.cut U

open scoped Classical in
/-- The claim `c` with its expression replaced by the image under `u`. -/
def Op.claim (u : s.Op) (c : s.Claim) : s.Claim := { c with expr := u _ c.expr }
open scoped Classical in
/-- The guard `g` with `u` applied to the expression of every claim. -/
def Op.load (u : s.Op) (g : s.Guard) : s.Guard := g.image (Op.claim u)

open scoped Classical in
/-- The claim `c` with its offset increased by `d`. -/
def Claim.shift (d : ℝ) (c : s.Claim) : s.Claim := { c with offset := c.offset + d }
open scoped Classical in
/-- The guard `g` with every claim's offset increased by `d`. -/
def Guard.shift (d : ℝ) (g : s.Guard) : s.Guard := g.image (Claim.shift d)

open scoped Classical in
/-- Post with delay d, also moving observations. -/
def Guard.move (f : s.Socket) (d : ℝ) (g : s.Guard) : s.Guard :=
  Guard.shift d (Op.load (post f d) g)

open scoped Classical in
/-- Instruction for one block of memory. -/
structure Message (s : Alphabet) where
  /-- The board of parents of the instruction. -/
  parents : s.Board
  /-- The guard of the instruction. -/
  guard : s.Guard
  /-- An optional tie consisting of a target, a sensor on it and two expressions. -/
  tie : Option (Σ (a : s.Target), s.Sensor a × s.Expr a × s.Expr a) := none

open scoped Classical in
/-- The guard on the indicated socket, optionally augmented by an equation
locking a private output to a parent expression. -/
def Message.job (m : Message s) (f : s.Socket) : s.Guard :=
  let g := Op.load (post f 0) m.guard
  match m.tie with
  | none => g
  | some ⟨a,sen,x,y⟩ =>
    g ∪ {⟨a,sen,0,post f 0 a x - y⟩}

open scoped Classical in
instance : Inhabited (Message s) := ⟨⟨∅,∅,none⟩⟩

end Alphabet
end OAI.NumberTheory.EllipticRank.Engine
