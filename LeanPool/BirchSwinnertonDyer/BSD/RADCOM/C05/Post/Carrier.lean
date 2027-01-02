/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Face
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Kinds
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Shape

/-! # Lanes, carriers and their freezing and shifting -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open Sheet

open scoped Classical in
/-- A lane. -/
@[ext] structure Lane (C : Sheet) where
  /-- The coefficient object of the lane. -/
  coeff : C.Ob
  /-- The face of the lane. -/
  face : Face
  /-- The width offset of the lane. -/
  offset : HMat ℕ

open scoped Classical in
/-- A carrier. -/
structure Carrier (C : Sheet) where
  /-- The finite type indexing the lanes of the carrier. -/
  idx : Type
  [fintype : Fintype idx]
  /-- The lane at each index of the carrier. -/
  lane : idx → Lane C
  /-- The stack shape on the carrier's index type. -/
  shape : C.StackShape idx

open scoped Classical in
attribute [instance] Carrier.fintype

variable {C : Sheet}

namespace Lane

open scoped Classical in
/-- The lane face is a face on `s` and its offset is a valid width. -/
structure Support (l : Lane C) (k : Kinds) (s : Finset ℕ) : Prop where
  face : (k.dom s true).IsFace l.face
  offset : k.Valid s true l.offset

open scoped Classical in
/-- The lane with face enlarged by `F` and offset increased by `H`. -/
def freeze (l : Lane C) (F : Face) (H : HMat ℕ) : Lane C :=
  ⟨l.coeff, l.face ∪ F, l.offset + H⟩

open scoped Classical in
/-- The lane with offset increased by `H`. -/
def shift (l : Lane C) (H : HMat ℕ) : Lane C :=
  ⟨l.coeff, l.face, l.offset + H⟩

variable (l : Lane C) (F G : Face) (H K : HMat ℕ)

open scoped Classical in
@[simp] theorem freeze_coeff : (l.freeze F H).coeff = l.coeff := rfl
open scoped Classical in
@[simp] theorem freeze_face : (l.freeze F H).face = l.face ∪ F := rfl
open scoped Classical in
@[simp] theorem freeze_offset : (l.freeze F H).offset = l.offset + H := rfl
open scoped Classical in
@[simp] theorem shift_coeff : (l.shift H).coeff = l.coeff := rfl
open scoped Classical in
@[simp] theorem shift_face : (l.shift H).face = l.face := rfl
open scoped Classical in
@[simp] theorem shift_offset : (l.shift H).offset = l.offset + H := rfl

open scoped Classical in
@[simp] theorem freeze_empty : l.freeze ∅ H = l.shift H := by simp [freeze, shift]

open scoped Classical in
@[simp] theorem shift_zero : l.shift 0 = l := by simp [shift]

open scoped Classical in
theorem freeze_freeze :
    (l.freeze F H).freeze G K = l.freeze (F ∪ G) (H + K) := by
  simp [freeze, Finset.union_assoc, add_assoc]

open scoped Classical in
theorem shift_shift : (l.shift H).shift K = l.shift (H + K) := by
  simp [shift, add_assoc]

open scoped Classical in
/-- One-lane carrier. -/
def single : Carrier C where
  idx := Unit
  lane _ := l
  shape := .single

end Lane

namespace Carrier

variable {ι : Type} [Fintype ι]

open scoped Classical in
/-- Family of lanes, stacked canonically. -/
def family (f : ι → Lane C) : Carrier C where
  idx := ι
  lane := f
  shape := .canon

open scoped Classical in
/-- The empty carrier. -/
def zero : Carrier C where
  idx := Empty
  lane := Empty.elim
  shape := .zero

open scoped Classical in
instance : Zero (Carrier C) := ⟨zero⟩

open scoped Classical in
/-- The disjoint union of two carriers. -/
def plus (c d : Carrier C) : Carrier C where
  idx := c.idx ⊕ d.idx
  lane := Sum.elim c.lane d.lane
  shape := c.shape.plus d.shape

open scoped Classical in
instance : HasPlus (Carrier C) := ⟨plus⟩

open scoped Classical in
/-- The carrier with every lane mapped by `f`. -/
def relane (c : Carrier C) (f : Lane C → Lane C) : Carrier C :=
  { c with lane := fun i => f (c.lane i) }

open scoped Classical in
/-- The carrier with every lane frozen by `F` and `H`. -/
def freeze (c : Carrier C) (F : Face) (H : HMat ℕ) :=
  c.relane (fun l => l.freeze F H)

open scoped Classical in
/-- The carrier with every lane shifted by `H`. -/
def shift (c : Carrier C) (H : HMat ℕ) :=
  c.relane (fun l => l.shift H)

open scoped Classical in
/-- Every lane of the carrier is supported on `s`. -/
def Support (c : Carrier C) (k : Kinds) (s : Finset ℕ) : Prop :=
  ∀ i, (c.lane i).Support k s

variable (c d : Carrier C) (l : Lane C) (f : ι → Lane C)
variable (F G : Face) (H K : HMat ℕ) (k : Kinds) (s : Finset ℕ)

open scoped Classical in
@[simp] theorem lane_single : l.single.lane = fun _ => l := rfl
open scoped Classical in
@[simp] theorem lane_family : (family f).lane = f := rfl
open scoped Classical in
@[simp] theorem lane_plus : (c ⊞ d).lane = Sum.elim c.lane d.lane := rfl
open scoped Classical in
@[simp] theorem lane_freeze : (c.freeze F H).lane = fun i => (c.lane i).freeze F H := rfl
open scoped Classical in
@[simp] theorem lane_shift : (c.shift H).lane = fun i => (c.lane i).shift H := rfl

open scoped Classical in
@[simp] theorem support_zero : (0 : Carrier C).Support k s :=
  fun i => Empty.elim i

open scoped Classical in
@[simp] theorem support_single : l.single.Support k s ↔ l.Support k s :=
  ⟨(· ()), fun h _ => h⟩

open scoped Classical in
@[simp] theorem support_family :
    (family f).Support k s ↔ ∀ i, (f i).Support k s := Iff.rfl

open scoped Classical in
@[simp] theorem support_plus :
    (c ⊞ d).Support k s ↔ c.Support k s ∧ d.Support k s :=
  Sum.forall

open scoped Classical in
theorem relane_relane (g h : Lane C → Lane C) :
    (c.relane g).relane h = c.relane (fun x => h (g x)) := rfl

open scoped Classical in
theorem relane_id : c.relane (fun x => x) = c := rfl

open scoped Classical in
theorem plus_relane (g : Lane C → Lane C) :
    (c ⊞ d).relane g = c.relane g ⊞ d.relane g := by
  change (plus c d).relane g = plus _ _
  unfold relane plus
  congr 1
  funext i
  cases i <;> rfl

open scoped Classical in
@[simp] theorem freeze_empty : c.freeze ∅ H = c.shift H := by simp [freeze, shift]

open scoped Classical in
@[simp] theorem shift_zero : c.shift 0 = c := by simp [shift, relane_id]

open scoped Classical in
theorem freeze_freeze :
    (c.freeze F H).freeze G K = c.freeze (F ∪ G) (H + K) := by
  simp [freeze, relane_relane, Lane.freeze_freeze]

open scoped Classical in
theorem shift_shift : (c.shift H).shift K = c.shift (H + K) := by
  simp [shift, relane_relane, Lane.shift_shift]

open scoped Classical in
theorem plus_freeze :
    (c ⊞ d).freeze F H = c.freeze F H ⊞ d.freeze F H :=
  plus_relane ..

open scoped Classical in
theorem plus_shift : (c ⊞ d).shift H = c.shift H ⊞ d.shift H :=
  plus_relane ..

open scoped Classical in
theorem single_freeze : l.single.freeze F H = (l.freeze F H).single := rfl

open scoped Classical in
theorem single_shift : l.single.shift H = (l.shift H).single := rfl

end Carrier

open scoped Classical in
/-- Family of values indexed by axes, face, width. -/
abbrev Ev (α : Type*) := Finset ℕ → Face → HMat ℕ → α

namespace Ev

variable {α : Type*}

open scoped Classical in
/-- The family evaluated with the face enlarged by `F` and the width shifted by `H`. -/
def freeze (u : Ev α) (F : Face) (H : HMat ℕ) : Ev α :=
  fun s G A => u s (F ∪ G) (H + A)

open scoped Classical in
/-- The family evaluated with the width shifted by `H`. -/
def shift (u : Ev α) (H : HMat ℕ) : Ev α :=
  fun s G A => u s G (H + A)

variable (u : Ev α) (F G : Face) (H K : HMat ℕ) (s : Finset ℕ) (A : HMat ℕ)

open scoped Classical in
@[simp] theorem freeze_apply :
    u.freeze F H s G A = u s (F ∪ G) (H + A) := rfl

open scoped Classical in
@[simp] theorem shift_apply :
    u.shift H s G A = u s G (H + A) := rfl

open scoped Classical in
@[simp] theorem freeze_empty : u.freeze ∅ H = u.shift H := by funext _ _ _; simp

open scoped Classical in
@[simp] theorem shift_zero : u.shift 0 = u := by funext _ _ _; simp

open scoped Classical in
theorem freeze_freeze :
    (u.freeze F H).freeze G K = u.freeze (F ∪ G) (H + K) := by
  funext _ _ _; simp [Finset.union_assoc, add_assoc]

open scoped Classical in
theorem shift_shift : (u.shift H).shift K = u.shift (H + K) := by
  funext _ _ _; simp [add_assoc]

end Ev

end OAI.NumberTheory.BSD.RADCOM.C05.Post
