/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Defs

/-! # Slices: subquotient presentations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Data for a slice (subquotient presentation):
`host ↩ mid ↠ obj`, via `i` and `p`. Does not include validity. -/
@[ext] structure Slice (C : Sheet) where
  /-- The ambient object containing the subquotient. -/
  host : C.Ob
  /-- The intermediate object, included in the host and projecting to `obj`. -/
  mid : C.Ob
  /-- The object presented as a subquotient of the host. -/
  obj : C.Ob
  /-- The inclusion arrow from `mid` into `host`. -/
  i : C.Arr
  /-- The projection arrow from `mid` onto `obj`. -/
  p : C.Arr

variable {C : Sheet}

namespace Slice

/-- A slice is valid when its arrows go from the middle object to host and object, with `i` mono and
`p` epi. -/
structure Valid (s : C.Slice) : Prop where
  i : s.i :ₒ s.mid ⟶ s.host
  p : s.p :ₒ s.mid ⟶ s.obj
  mono : s.i.Mono
  epi : s.p.Epi

/-- Preimage of a cut of `obj` in `host`. -/
def pull (s : C.Slice) (V : C.Cut) : C.Cut := s.i.map (s.p.comap V)

/-- Image in `obj` of the part of a cut of `host` in the upper endpoint. -/
def push (s : C.Slice) (U : C.Cut) : C.Cut := s.p.map (s.i.comap U)

/-- The lower cut of a slice in its host: the pullback `s.pull ⊥` of the zero cut. -/
def lo (s : C.Slice) : C.Cut := s.pull ⊥
/-- The upper cut of a slice in its host: the image of its inclusion. -/
def hi (s : C.Slice) : C.Cut := s.i.im

/-- Element of host represents element of obj. -/
def Rel (s : C.Slice) (x y : C.El) : Prop :=
  ∃ z ∈ s.mid.full, s.i z = x ∧ s.p z = y

/-- `f` carries the interval of `s` to that of `t`. -/
structure Span (s t : C.Slice) (f : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : f :ₒ s.host ⟶ t.host
  lo : f.map s.lo ≤ t.lo
  hi : f.map s.hi ≤ t.hi

/-- Action of a host arrow on intervals agrees with the given object arrow. -/
structure Over (s t : C.Slice) (f g : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : f :ₒ s.host ⟶ t.host
  obj : g :ₒ s.obj ⟶ t.obj
  sq : ∃ h : C.Arr, (h :ₒ s.mid ⟶ t.mid) ∧
    f ⊚ s.i = t.i ⊚ h ∧ g ⊚ s.p = t.p ⊚ h

/-- A choice of arrow `g` with `Over s t f g` whenever one exists, and the zero arrow otherwise. -/
@[no_expose] noncomputable def actChoice (s t : C.Slice) (f : C.Arr) :
    {g // (∃ g, Over s t f g) → Over s t f g} :=
  Classical.choice ⟨by
  classical
  exact if h : ∃ g, Over s t f g then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s.obj.zero t.obj, fun hyp => (h hyp).elim⟩⟩
/-- Induced arrow on the intervals (when Span). -/
def act (s t : C.Slice) (f : C.Arr) : C.Arr := (actChoice s t f).val

/-- Same interval and same identification with obj, possibly
different mid presentations. -/
structure Same (s t : C.Slice) : Prop where
  src : s.Valid
  tgt : t.Valid
  host : s.host = t.host
  obj : s.obj = t.obj
  rel : s.Rel = t.Rel

/-- Flattening `u` presents first slicing by `s`, then by `t`. -/
structure Flatten (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel (x z) : u.Rel x z ↔ ∃ y, s.Rel x y ∧ t.Rel y z

/-- A choice of slice `u` with `Flatten s t u` whenever one exists, and `s` otherwise. -/
@[no_expose] noncomputable def compositeChoice (s t : C.Slice) :
    {u // (∃ u, Flatten s t u) → Flatten s t u} :=
  Classical.choice ⟨by
  classical
  exact if h : ∃ u, Flatten s t u then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s, fun hyp => (h hyp).elim⟩⟩
/-- The chosen flattening of the slices `s` and `t`, without the proof component. -/
def compositeCore (s t : C.Slice) : C.Slice := (compositeChoice s t).val

/-- Chosen flattening; valid when input composable valid slices and `C.Reg`. -/
def thenDo (s t : C.Slice) : C.Slice :=
  { compositeCore s t with host := s.host, obj := t.obj }

theorem flatten_thenDo_of_exists {s t : C.Slice} (h : ∃ u, Flatten s t u) :
    Flatten s t (s.thenDo t) := by
  have hc : Flatten s t (compositeCore s t) := by
    exact (compositeChoice s t).property h
  have e : s.thenDo t = compositeCore s t := by
    unfold thenDo
    generalize compositeCore s t = c at *
    rw [←hc.host, ←hc.obj]
  exact e.symm ▸ hc

instance : HasPlus C.Slice where
  plus s t := ⟨s.host ⊞ t.host, s.mid ⊞ t.mid, s.obj ⊞ t.obj, s.i ⊞ t.i, s.p ⊞ t.p⟩

end Slice

/-- The slice presenting all of `X`, with identity inclusion and projection. -/
def Ob.whole (X : C.Ob) : C.Slice := ⟨X, X, X, X.id, X.id⟩

/-- The slice of `X` presenting the subquotient cell between the cuts `lo` and `hi`. -/
def Ob.slice [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Slice :=
  ⟨X, X.sub hi, X.cell lo hi, X.incl hi, X.cls lo hi⟩

/-- The slice presenting the subobject of `X` cut out by `U`. -/
def Ob.subSlice [C.Reg] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X.sub U, X.sub U, X.incl U, (X.sub U).id⟩

/-- The slice presenting the quotient of `X` by the cut `U`. -/
def Ob.quotSlice [C.Coker] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X, X.quot U, X.id, X.proj U⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
