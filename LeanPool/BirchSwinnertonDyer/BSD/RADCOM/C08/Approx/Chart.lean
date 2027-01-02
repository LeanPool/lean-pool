/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Lab
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.CutFacts

/-!
# Charts: modeling an object on a word by a retract
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Length]

variable {X Y Z : C.Ob}

open scoped Classical in
/-- A model of `X` as a retract of the object of a word: inclusion and projection with `pr ⊚ inc =
id`. -/
structure Chart (X : C.Ob) where
  /-- The word whose object has `X` as a retract. -/
  word : Word C
  /-- The inclusion arrow from `X` into the word object. -/
  inc : C.Arr
  /-- The projection arrow from the word object onto `X`. -/
  pr : C.Arr
  i : inc :ₒ X ⟶ word.ob
  p : pr :ₒ word.ob ⟶ X
  pi : pr ⊚ inc = X.id

namespace Chart
variable (x : Chart X)

open scoped Classical in
@[wt] lemma src_inc : x.inc.src = X := x.i.src
open scoped Classical in
@[wt] lemma tgt_inc : x.inc.tgt = x.word.ob := x.i.tgt
open scoped Classical in
@[wt] lemma src_pr : x.pr.src = x.word.ob := x.p.src
open scoped Classical in
@[wt] lemma tgt_pr : x.pr.tgt = X := x.p.tgt

open scoped Classical in
/-- The chart with its word permuted by `σ`. -/
def move (σ : Equiv.Perm ℕ) : Chart X :=
  ⟨x.word.move σ, x.inc, x.pr, x.i, x.p, x.pi⟩

open scoped Classical in
/-- The identity chart of a word object on itself. -/
def full (w : Word C) : Chart w.ob :=
  ⟨w, w.ob.id, w.ob.id, by wt, by wt, id_comp rfl⟩

open scoped Classical in
/-- The color sets of the two chart words are disjoint. -/
def Apart (y : Chart Y) := Disjoint x.word.set y.word.set

open scoped Classical in
/-- Notation for `Apart`. -/
scoped infix:50 " #⊥ " => Apart

open scoped Classical in
/-- The chart of `X * Y` obtained by joining two charts with disjoint colors. -/
def join (y : Chart Y) (d : x #⊥ y) : Chart (X * Y) :=
  ⟨x.word.join y.word d, x.inc * y.inc, x.pr * y.pr,
    x.i.mul y.i, x.p.mul y.p, by rwₒ [← comp_mul_comp, pi, pi, Ob.id_mul]⟩

open scoped Classical in
/-- Notation for the `join` of two words, with disjointness proved by `wt`. -/
scoped notation:70 x:70 " ⋈ₒ " y:71 => join x y (by wt)

section
variable {x} {y : Chart Y} {z : Chart Z}

open scoped Classical in
@[wt 1, symm] lemma Apart.symm (d : x #⊥ y) : y #⊥ x := Disjoint.symm d

open scoped Classical in
@[wt] lemma apart_join_l (d : x #⊥ y) :
    x ⋈ₒ y #⊥ z ↔ x #⊥ z ∧ y #⊥ z := by
  change Disjoint (x.word.join _ d).set _ ↔ _
  refine (iff_of_eq (congrArg (Disjoint · _) (Word.set_join ..))).trans ?_
  rw [Set.disjoint_union_left]; rfl

open scoped Classical in
@[wt] lemma apart_join_r (d : x #⊥ y) :
    z #⊥ x ⋈ₒ y ↔ z #⊥ x ∧ z #⊥ y := by
  change Disjoint _ (x.word.join _ d).set ↔ _
  refine (iff_of_eq (congrArg (Disjoint _ ·) (Word.set_join ..))).trans ?_
  rw [Set.disjoint_union_right]; rfl

open scoped Classical in
lemma ext (y : Chart X) (l : x.word.ls = y.word.ls) (i : x.inc = y.inc) (p : x.pr = y.pr) :
    x = y := by
  obtain ⟨⟨_,_,_,a⟩, _⟩ := x
  obtain ⟨⟨_,_,_,b⟩, _⟩ := y
  cases l; cases i; cases p; cases a; cases b; rfl

open scoped Classical in
lemma move_join (σ) (d : x #⊥ y) (e : x.move σ #⊥ y.move σ) :
    (x ⋈ₒ y).move σ = x.move σ ⋈ₒ y.move σ :=
  ext _ List.map_append rfl rfl

end

open scoped Classical in
lemma move_eq {σ τ : Equiv.Perm ℕ} (h : Set.EqOn σ τ x.word.colors) :
    x.move σ = x.move τ :=
  ext _ (List.map_congr_left (fun _ hi => Letter.ext (h ⟨_,hi,rfl⟩) rfl rfl)) rfl rfl

open scoped Classical in
lemma join_full {v w : Word C} (d : full v #⊥ full w) :
    full v ⋈ₒ full w = full (v.join w d) :=
  ext _ rfl (Ob.id_mul ..).symm (Ob.id_mul ..).symm

open scoped Classical in
/-- Embedding into the chart projector. -/
def lift : X.End →ₙ+* x.word.ob.End where
  toFun f := ⟨x.inc ⊚ f.arr ⊚ x.pr, by wt⟩
  map_zero' := Hom.ext (show x.inc ⊚ X.zero X ⊚ x.pr = _ by simp [src_pr, tgt_inc])
  map_add' f g := Hom.ext (show x.inc ⊚ (f.arr + g.arr) ⊚ x.pr = _ by rwₒ [add_comp, comp_add]; rfl)
  map_mul' f g := Hom.ext (show x.inc ⊚ (f.arr ⊚ g.arr) ⊚ x.pr =
    (x.inc ⊚ f.arr ⊚ x.pr) ⊚ x.inc ⊚ g.arr ⊚ x.pr by
      rwₒ [comp_assoc, comp_assoc x.inc, comp_assoc, ← comp_assoc x.pr, pi, id_comp])

open scoped Classical in
lemma lift_arr (f) : (x.lift f).arr = x.inc ⊚ f.arr ⊚ x.pr := rfl

open scoped Classical in
lemma lift_one : (x.lift 1).arr = x.inc ⊚ x.pr := by rwₒ [lift_arr, Hom.arr_one, id_comp]

variable [C.Rectangle]

open scoped Classical in
/-- The non-unital ring map from endomorphisms of `X` into the cylinder ring through the chart. -/
def op : X.End →ₙ+* Cyl C := x.word.cyl.toNonUnitalRingHom.comp x.lift

open scoped Classical in
/-- The image of the identity of `X` in the cylinder ring. -/
def e := x.op 1

open scoped Classical in
lemma op_eq (f) : x.op f = x.word.cyl (x.lift f) := rfl

open scoped Classical in
lemma e_op (f) : x.e * x.op f = x.op f := by rw [e, ← map_mul, one_mul]
open scoped Classical in
lemma op_e (f) : x.op f * x.e = x.op f := by rw [e, ← map_mul, mul_one]

open scoped Classical in
lemma full_op (v : Word C) (f) : (full v).op f = v.cyl f := by
  suffices h : (full v).lift f = f by exact congrArg v.cyl h
  exact Hom.ext (show v.ob.id ⊚ f.arr ⊚ v.ob.id = _ by rwₒ [comp_id,id_comp])

open scoped Classical in
lemma full_e (v : Word C) : (full v).e = 1 := by rw [e,full_op,map_one]

open scoped Classical in
lemma join_op_right {y : Chart Y} (d : x #⊥ y) (f) :
    (x ⋈ₒ y).op ((Slot.right _ _).op f) = x.op f * y.e := by
  rw [e, op_eq, op_eq, op_eq, Word.cyl_mul d]
  apply congrArg (x.word.join y.word d).cyl
  apply Hom.ext
  change x.inc * y.inc ⊚ f.arr * Y.id ⊚ x.pr * y.pr = (x.lift f).arr * (y.lift 1).arr
  rwₒ [← comp_mul_comp, id_comp, ← comp_mul_comp, lift_arr, lift_one]

open scoped Classical in
lemma join_e {y : Chart Y} (d : x #⊥ y) :
    (x ⋈ₒ y).e = x.e * y.e := by
  simpa [e] using x.join_op_right d 1

open scoped Classical in
/-- The image cut of the chart idempotent `e`. -/
def cut : Cut (Cyl C) := im x.e

open scoped Classical in
lemma idem : IsIdempotentElem x.e := x.e_op 1

open scoped Classical in
lemma mem_cut {w} : w ∈ x.cut ↔ x.e * w = w := mem_im_idem x.idem

open scoped Classical in
/-- `f` represented by a cylinder on the chart corner. -/
def Plays (f : X.End) (a : Cyl C) := x.op f = a * x.e

open scoped Classical in
lemma plays_one : x.Plays 1 1 := (one_mul _).symm

open scoped Classical in
lemma plays_zero : x.Plays 0 0 := by simp [Plays]

open scoped Classical in
lemma full_plays (v : Word C) (f) : (full v).Plays f (v.cyl f) := by
  rw [Plays, full_op, full_e, mul_one]

variable {x} {y : Chart Y} {f g : X.End} {a b : Cyl C}

open scoped Classical in
lemma Plays.add (h : x.Plays f a) (k : x.Plays g b) : x.Plays (f+g) (a+b) := by
  rw [Plays, map_add, h, k, add_mul]

open scoped Classical in
lemma Plays.sub (h : x.Plays f a) (k : x.Plays g b) : x.Plays (f-g) (a-b) := by
  rw [Plays, map_sub, h, k, sub_mul]

open scoped Classical in
lemma Plays.mul (h : x.Plays f a) (k : x.Plays g b) : x.Plays (f*g) (a*b) := by
  rw [Plays, map_mul, h, mul_assoc, e_op, k, mul_assoc]

open scoped Classical in
lemma plays_natCast (x : Chart X) (n : ℕ) : x.Plays n n := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero]; exact plays_zero _
  | succ _ ih => rw [Nat.cast_succ,Nat.cast_succ]; exact ih.add x.plays_one

open scoped Classical in
lemma plays_sum {J : Type} {s : Finset J} {f : J → X.End} {a : J → Cyl C}
    (h : ∀ i ∈ s, x.Plays (f i) (a i)) :
    x.Plays (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  rw [Plays,map_sum,Finset.sum_mul]; exact Finset.sum_congr rfl h

open scoped Classical in
lemma realize (ha : a ∈ x.word.has) (h : x.cut.map a ≤ x.cut) :
    ∃ f, x.Plays f a := by
  have k := x.mem_cut.mp (h (Cut.mem_map_of_mem a (show x.e ∈ x.cut from mem_im_self _)))
  obtain ⟨z,rfl⟩ := ha
  refine ⟨⟨x.pr ⊚ z.arr ⊚ x.inc, by wt⟩, Eq.trans ?_ k⟩
  rw [op_eq, e, op_eq, ← map_mul, ← map_mul]
  apply congrArg x.word.cyl
  apply Hom.ext
  rw [Hom.arr_mul, Hom.arr_mul, lift_one]
  change x.inc ⊚ (x.pr ⊚ z.arr ⊚ x.inc) ⊚ x.pr = _
  simp only [comp_assoc]

variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

open scoped Classical in
lemma join_cut (d : x #⊥ y) : (x ⋈ₒ y).cut = x.cut ⊓ y.cut := by
  have e : Commute x.e y.e := Word.commute_cyl d _ _
  rw [cut, join_e]
  refine le_antisymm (im_le.mpr (Cut.mem_inf.mpr
    ⟨mul_mem_im .., by rw [e.eq]; exact mul_mem_im ..⟩)) ?_
  intro z hz
  obtain ⟨hx,hy⟩ := Cut.mem_inf.mp hz
  exact mem_im.mpr ⟨z, by rw [mul_assoc,y.mem_cut.mp hy,x.mem_cut.mp hx]⟩

open scoped Classical in
lemma move_op (σ) (x : Chart X) (f) : (x.move σ).op f = ren σ (x.op f) :=
  (x.word.ren_cyl ..).symm

open scoped Classical in
lemma move_e (σ) (x : Chart X) : (x.move σ).e = ren σ x.e := move_op ..

open scoped Classical in
lemma Plays.move (σ) (h : x.Plays f a) : (x.move σ).Plays f (ren σ a) := by
  rw [Plays, move_op, h, map_mul, move_e]

open scoped Classical in
lemma Plays.rank (h : x.Plays f a) : out a x.cut = len f.arr / x.word.ob.rk := by
  have i : x.inc.Mono := Mono.of_comp (g := x.pr) (by rw [x.pi]; wt)
  have p : x.pr.Epi := Epi.of_comp (f := x.inc) (by rw [x.pi]; wt)
  rwₒ [cut, out, Cut.map_im, mass_im, ← h, op_eq, Word.rk_cyl, lift_arr,
    i.len_comp, p.len_comp]

open scoped Classical in
lemma mass_cut (x : Chart X) : mass x.cut = X.rk / x.word.ob.rk := by
  have h := x.plays_one.rank
  rwa [cut, out, Cut.map_im, one_mul, Hom.arr_one, len_id] at h

end Chart
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
