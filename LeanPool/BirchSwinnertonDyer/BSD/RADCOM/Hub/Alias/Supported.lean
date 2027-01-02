/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Alias.Edge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Exact

/-! # Objects supported by a basis of links -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias

open Ob Arr Filter

-- Keep uniform hypotheses.

variable {C D : Sheet} [C.Ab] [C.Tensor] [C.Tag] [D.Ab] [D.Tensor] [D.Tag]
  [C.StrictZero] [D.StrictZero] [C.Biexact]
variable {I : Type 1} (l : Filter I) (F : I → C.Map D) (H : C.Map D)
  [∀ i, (F i).Total] [∀ i, (F i).PP] [∀ i, (F i).Sym]
  [H.Total] [H.PP] [H.Sym] [H.Strict]

/-- A family of pairs of objects and links that pass, closed under `⊞` and `*`, containing `1`, and
presenting every object as a subquotient. -/
structure Basis where
  /-- The predicate selecting which object and link pairs belong to the basis. -/
  Base : C.Ob → Links F → Prop
  pass {X x} : Base X x → Pass l H X x
  one : Base 1 (fun _ => 1)
  plus {X Y x y} : Base X x → Base Y y → Base (X ⊞ Y) (fun i => x i ⊞ y i)
  mul {X Y x y} : Base X x → Base Y y → Base (X * Y) (fun i => x i * y i)
  spans (X) : ∃ Y y K j p, Base Y y ∧ (j :ₒ K ⟶ Y) ∧ j.Mono ∧ (p :ₒ K ⟶ X) ∧ p.Epi

namespace Basis
variable {l F H} (B : Basis l F H)

/-- `X` with links `x` is a subquotient, through edges, of some member of the basis `B`. -/
def Supported (X : C.Ob) (x : Links F) : Prop :=
  ∃ Y y K k j p, B.Base Y y ∧ Edge l H K k Y y j ∧ j.Mono ∧ Edge l H K k X x p ∧ p.Epi

omit [C.Tag] [D.Ab] [D.Tag] [H.Sym] [H.Strict] [D.StrictZero] [C.Biexact] in
theorem exists_supported (X : C.Ob) : ∃ x, B.Supported X x := by
  obtain ⟨_, _, _, _, _, y, j, m, p, e⟩ := B.spans X
  obtain ⟨_, k⟩ := (B.pass y).exists_left j m
  obtain ⟨_, h⟩ := (k.pass_left m (B.pass y)).exists_right p e
  exact ⟨_, _, _, _, _, _, _, y, k, m, h, e⟩

variable {X Y : C.Ob} {x y : Links F}

omit [C.Tag] [D.Ab] [D.Tag] [∀ (i : I), (F i).Total] [H.Sym] [H.Strict] [D.StrictZero] [C.Biexact]
  in
theorem supported (a : B.Base X x) : B.Supported X x := by
  have j := Edge.refl (B.pass a).toRow
  exact ⟨_, _, _, _, _, _, a, j, by wt, j, by wt⟩

namespace Supported
variable {B}

omit [C.Tag] [D.Ab] [D.Tag] [∀ (i : I), (F i).Total] [H.Total] [H.Sym] [H.Strict] [D.StrictZero]
  [C.Biexact] in
theorem congr (a : B.Supported X x) (s : ∀ i, (y i).src = X)
    (e : ∀ᶠ i in l, x i = y i) : B.Supported X y := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, k⟩ := a
  exact ⟨_, _, _, _, _, _, h, j, m, p.congr_right s e, k⟩

omit [C.Tag] [D.Ab] [D.Tag] [∀ (i : I), (F i).Total] [H.Sym] [H.Strict] [D.StrictZero] [C.Biexact]
  in
theorem pass (a : B.Supported X x) : Pass l H X x := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, k⟩ := a
  exact p.pass_right k (j.pass_left m (B.pass h))

omit [∀ (i : I), (F i).Total] [D.StrictZero] [C.Biexact] in
theorem plus (a : B.Supported X x) (b : B.Supported Y y) :
    B.Supported (X ⊞ Y) (fun i => x i ⊞ y i) := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, e⟩ := a
  obtain ⟨_, _, _, _, _, _, h', j', m', p', e'⟩ := b
  exact ⟨_, _, _, _, _, _, B.plus h h', j.plus j', m.plus m', p.plus p', e.plus e'⟩

omit [∀ (i : I), (F i).Total] [D.StrictZero] in
theorem mul (a : B.Supported X x) (b : B.Supported Y y) :
    B.Supported (X * Y) (fun i => x i * y i) := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, e⟩ := a
  obtain ⟨_, _, _, _, _, _, h', j', m', p', e'⟩ := b
  exact ⟨_, _, _, _, _, _, B.mul h h', j.mul j', m.mul m', p.mul p', e.mul e'⟩

omit [∀ (i : I), (F i).Total] [D.StrictZero] [C.Biexact] in
theorem arr (a : B.Supported X x) (b : B.Supported Y y) {f : C.Arr}
    (h : f :ₒ X ⟶ Y) : ∀ᶠ i in l, (x i).arr (y i) f = H.arr f :=
  (edge_of_pass_plus a.pass.toRow b.pass.toRow (a.plus b).pass h).arr

omit [∀ (i : I), (F i).Total] [D.StrictZero] [C.Biexact] in
theorem unique (a : B.Supported X x) (b : B.Supported X y) :
    ∀ᶠ i in l, x i = y i := by
  filter_upwards [a.arr b (f := X.id) (by wt), a.pass.tgt] with i h t
  have := a.pass.src i; have := b.pass.src i
  apply Link.eq_of_cmp (by wt)
  rwₒ [Link.arr_id_cmp, Map.arr_id] at h
  rwa [t]

omit [C.Tag] [D.Tag] [H.Sym] [H.Strict] [C.Biexact] in
theorem zero (B : Basis l F H) : B.Supported 0 (fun _ => 0) := by
  obtain ⟨x,a⟩ := B.exists_supported 0
  exact a.congr (fun i => by wt)
    (Eventually.of_forall fun i => Link.eq_zero_of_src (a.pass.src i))

omit [D.StrictZero] [C.Biexact] in
theorem sub_of (a : B.Supported X x) {U : C.Cut} (u : U ≤ X.full) :
    B.Supported (X.sub U) (fun i => (x i).sub U) := by
  obtain ⟨y,b⟩ := B.exists_supported (X.sub U)
  apply b.congr
  · intro i; rwₒ [Link.src_sub, a.pass.src]
  filter_upwards [b.arr a (f := X.incl U) (by wt), a.pass.tgt, a.pass.cut u] with i h t c
  have s := a.pass.src i; have := b.pass.src i
  apply Link.eq_sub (by wt)
  rwₒ [s, h, t, c, Map.arr_incl]

omit [D.StrictZero] [C.Biexact] in
theorem sub (a : B.Supported X x) (U : C.Cut) :
    B.Supported (X.sub U) (fun i => (x i).sub U) := by
  have e : (fun i => (x i).sub (U ⊓ X.full)) = fun i => (x i).sub U := by
    funext i
    rw [← a.pass.src i, Link.sub_inf]
  rw [← e, ← X.sub_inf U]
  exact a.sub_of inf_le_right

omit [D.StrictZero] [C.Biexact] in
theorem quot_of (a : B.Supported X x) {U : C.Cut} (u : U ≤ X.full) :
    B.Supported (X.quot U) (fun i => (x i).quot U) := by
  obtain ⟨y,b⟩ := B.exists_supported (X.quot U)
  apply b.congr
  · intro i; rwₒ [Link.src_quot, a.pass.src]
  filter_upwards [a.arr b (f := X.proj U) (by wt), a.pass.tgt, a.pass.cut u] with i h t c
  have s := a.pass.src i; have := b.pass.src i
  apply Link.eq_quot (by wt)
  rwₒ [s, h, t, c, Map.arr_proj]

omit [D.StrictZero] [C.Biexact] in
theorem quot (a : B.Supported X x) (U : C.Cut) :
    B.Supported (X.quot U) (fun i => (x i).quot U) := by
  have e : (fun i => (x i).quot (U ⊓ X.full)) = fun i => (x i).quot U := by
    funext i
    rw [← a.pass.src i, Link.quot_inf]
  rw [← e, ← X.quot_inf U]
  exact a.quot_of inf_le_right

omit [D.StrictZero] [C.Biexact] in
theorem tag (a : B.Supported X x) (r : ℝ) :
    B.Supported (X.tag r) (fun i => (x i).tag r) := by
  obtain ⟨y,b⟩ := B.exists_supported (X.tag r)
  apply b.congr
  · intro i; rwₒ [Link.src_tag, a.pass.src]
  filter_upwards [a.arr b (f := X.enter r) (by wt), a.pass.tgt] with i h t
  have s := a.pass.src i; have := b.pass.src i
  apply Link.eq_tag (by wt)
  rwₒ [s, h, t, Map.arr_enter]

end Supported

theorem closed :
    Shape.FamilyClosed (fun i => (F i).linkShape) B.Supported where
  obj a := a.pass.src
  zero := Supported.zero B
  one := B.supported B.one
  plus := Supported.plus
  mul := Supported.mul
  tag := Supported.tag
  sub := Supported.sub
  quot := Supported.quot

variable [C.FreeShape]
theorem exists_section :
    ∃ s : ∀ i, (F i).Section, (∀ i, (s i).IsStrict) ∧
      ∀ X, B.Supported X (fun i => (s i).l X) := by
  obtain ⟨t, h, p⟩ := B.closed.exists_sections B.exists_supported
  exact ⟨_, fun i => (F i).isStrict_of_shape (h i), p⟩

end Basis

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias
