/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.DFinsupp.BigOperators

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine

open scoped Classical in
/-- Base grammar. -/
structure Alphabet where
  Tag : Type 1
  Target : Type 1
  Coef : Tag → Target → Type
  [group (k : Tag) (a : Target) : AddCommGroup (Coef k a)]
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
  time : ℝ
  level : ℕ
  nonce : ℕ
  handle : s.Fund

open scoped Classical in
/-- Address partitioned by owner. -/
structure Store where
  owner : s.Owner
  localId : s.Fund

open scoped Classical in
/-- A self-embedding of memory. -/
abbrev Socket := s.Store ↪ s.Store

open scoped Classical in
/-- Name of a source. -/
structure Key where
  tag : s.Tag
  time : ℝ
  store : s.Store

open scoped Classical in
/-- Expressions. -/
abbrev Expr (a : s.Target) :=
  Π₀ k : s.Key, s.Coef k.tag a

open scoped Classical in
/-- One test. -/
structure Claim where
  target : s.Target
  sensor : s.Sensor target
  offset : ℝ
  expr : s.Expr target

open scoped Classical in
abbrev Guard := Finset s.Claim
open scoped Classical in
abbrev Board := Finset s.Owner

open scoped Classical in
/-- Action by wiring. -/
abbrev WireMap (a b : s.Target) :=
  ∀ k, s.Coef k a →+ s.Coef k b

variable {s} {a b : s.Target}

open scoped Classical in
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
def map (f : s.WireMap a b) : s.Expr a →+ s.Expr b :=
  DFinsupp.mapRange.addMonoidHom fun k => f k.tag

open scoped Classical in
@[simp] theorem map_apply (f : s.WireMap a b) (x) (k) :
    map f x k = f k.tag (x k) := rfl

open scoped Classical in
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
  DFinsupp.sumAddHom fun k => DFinsupp.singleAddHom (fun i : s.Key => s.Coef i.tag a) (Key.rename f d k)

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
def post (f : s.Socket) (d : ℝ) : s.Op := fun _ => Expr.post f d
open scoped Classical in
def peek (f : s.Socket) : s.Op := fun _ => Expr.peek f
open scoped Classical in
def cut (U : Set s.Store) : s.Op := fun _ => Expr.cut U

open scoped Classical in
def Op.claim (u : s.Op) (c : s.Claim) : s.Claim := { c with expr := u _ c.expr }
open scoped Classical in
def Op.load (u : s.Op) (g : s.Guard) : s.Guard := g.image (Op.claim u)

open scoped Classical in
def Claim.shift (d : ℝ) (c : s.Claim) : s.Claim := { c with offset := c.offset + d }
open scoped Classical in
def Guard.shift (d : ℝ) (g : s.Guard) : s.Guard := g.image (Claim.shift d)

open scoped Classical in
/-- Post with delay d, also moving observations. -/
def Guard.move (f : s.Socket) (d : ℝ) (g : s.Guard) : s.Guard :=
  Guard.shift d (Op.load (post f d) g)

open scoped Classical in
/-- Instruction for one block of memory. -/
structure Message (s : Alphabet) where
  parents : s.Board
  guard : s.Guard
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
