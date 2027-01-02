/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Paths
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Product
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.Arrows
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Construction
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.SectionsHom.Consequences

/-!
# Multiplication for padded empty sections: binary setup

Consider split with left-running grid X, right all-face grid Y,
total-running grid W, and multiplication for point-split grids.
Assume second pairing zero. We will get a multiplication
on empty sections (left), empty-face grid (right), to empty
sections of total grid.

Here: specification of multiplication; naturality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Couple

variable {k : Kinds} {L R : Slot k} {s t : Shape k}
  {T : Tower} {C : Sheet} {W X Y : Grid T C} {m : ℝ}
  {μ : Face → Face → HMat ℕ → HMat ℕ → C.Arr}
  {A B H : HMat ℕ} {P Q : Face}

namespace Couple

open scoped Classical in
/-- With verticals v,w, a lift of F to f upstairs. -/
structure Sq (v w f F : C.Arr) : Prop where
  top : f :ₒ v.src ⟶ w.src
  bot : F :ₒ v.tgt ⟶ w.tgt
  comm : w ⊚ f = F ⊚ v

namespace Sq

variable {v w x y f g F G : C.Arr} {I J I' J' : C.Ob}

open scoped Classical in
theorem of_on (a : v :ₒ I ⟶ I') (b : w :ₒ J ⟶ J')
    (hf : f :ₒ I ⟶ J) (hF : F :ₒ I' ⟶ J') (e : w ⊚ f = F ⊚ v) :
    Sq v w f F :=
  ⟨by rwa [a.src,b.src], by rwa [a.tgt,b.tgt], e⟩

open scoped Classical in
theorem id (a : v :ₒ I ⟶ I') : Sq v v I.id I'.id :=
  .of_on a a ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by rw [Arr.comp_id a.src, Arr.id_comp a.tgt])

open scoped Classical in
theorem comp (j : Sq w x g G) (i : Sq v w f F) :
    Sq v x (g ⊚ f) (G ⊚ F) :=
  ⟨j.top.comp i.top, j.bot.comp i.bot, by
    rw [← Arr.comp_assoc,j.comm,Arr.comp_assoc,i.comm,Arr.comp_assoc]⟩

open scoped Classical in
theorem mul [C.Tensor] (i : Sq v w f F) (j : Sq x y g G) :
    Sq (v*x) (w*y) (f*g) (F*G) :=
  ⟨by simpa using i.top.mul j.top, by simpa using i.bot.mul j.bot,
   by rw [← Arr.comp_mul_comp i.top.tgt j.top.tgt, i.comm,j.comm,
     Arr.comp_mul_comp i.bot.src.symm j.bot.src.symm]⟩

open scoped Classical in
theorem eq (i : Sq v w f F) (j : Sq v w g G) (mono : w.Mono) (e : F = G) :
    f = g :=
  mono.cancel i.top.tgt j.top.tgt (by rw [i.comm,j.comm,e])

end Sq
end Couple

namespace Grid

open scoped Classical in
/-- Specification for section multiplication in a split. -/
structure Acts [C.Tensor] (W X Y : Grid T C) (s t : Shape k)
    (μ : Face → Face → HMat ℕ → HMat ℕ → C.Arr)
    (A B : HMat ℕ) (f : C.Arr) : Prop where
  on : f :ₒ (X.sections s).X ∅ A * Y.X ∅ B ⟶ (W.sections (s+t)).X ∅ (A+B)
  iso : f.Iso
  comm {P Q : Face} : s.Point P → t.Point Q →
    (W.sections (s+t)).res ∅ (P ∪ Q) (A+B) ⊚ f =
      μ P Q A B ⊚ (X.sections s).res ∅ P A * Y.res ∅ Q B

variable [Ambient C]

open scoped Classical in
/-- Split system in two slots for collapsing. -/
structure Factors (W X Y : Grid T C) (L R : Slot k)
    (μ : Face → Face → HMat ℕ → HMat ℕ → C.Arr) : Prop where
  total : W.Runs (L+R)
  first : X.Runs L
  second : ∃ m, Y.IsAllGrid R.shape false m
  pair : R.pair = 0
  left {P : Face} {A : HMat ℕ} : L.shape.Point P → L.shape.Valid false A →
    (Y.tensorLeft (X.X P A)).Iso (R.shape.dom false)
      (W.freeze P A) (fun Q B => μ P Q A B)
  right {Q : Face} {B : HMat ℕ} : R.shape.Point Q → R.shape.Valid false B →
    (X.tensorRight (Y.X Q B)).Iso (L.shape.dom false)
      (W.freeze Q B) (fun P A => μ P Q A B)

variable {pencil : Wall ℤ}

open scoped Classical in
theorem Laws.eval_on (g : W.Laws (s.all false)) (p : s.IsFace P) (a : s.Valid false A) :
    W.res ∅ P A :ₒ W.X ∅ A ⟶ W.X P A :=
  g.res_on s.face_empty p (Face.refines_empty _) a

open scoped Classical in
private theorem Laws.sq_d (g : W.Laws (s.all false)) (p : s.IsFace P)
    (a : s.Valid false A) (h : s.Step false pencil) :
    Sq (W.res ∅ P A) (W.res ∅ P (A+pencil.wt)) (W.d ∅ pencil A) (W.d P pencil A) :=
  .of_on (g.eval_on p a) (g.eval_on p (a.add_wt h))
    ((g.wall s.face_empty).on a h) ((g.wall p).on a h)
    (g.res_d s.face_empty p (Face.refines_empty _) a h)

variable [T.Laws]

namespace IsGrid

open scoped Classical in
local notation "U" => W.sections s
variable (g : W.IsGrid s false m) (p : s.Point P) (a : s.Valid false A)
include g p a

open scoped Classical in
theorem point_on : (U).res ∅ P A :ₒ (U).X ∅ A ⟶ W.X P A :=
  g.res_node s.face_empty p.node (Face.refines_empty _) a

open scoped Classical in
private theorem sq_d (h : s.Step false pencil) :
    Sq ((U).res ∅ P A) ((U).res ∅ P (A+pencil.wt)) ((U).d ∅ pencil A) (W.d P pencil A) :=
  W.sections_d p.node ▸ g.sections_regular.sq_d p.face a h

open scoped Classical in
private theorem sq_mark (h : s.Allows H) {z} (hz : z ∈ T.H H) :
    Sq ((U).res ∅ P A) ((U).res ∅ P (A+H)) ((U).mark ∅ H A z) (W.mark P H A z) :=
  .of_on (g.point_on p a) (g.point_on p (a.add_mark h))
    ((g.sections_regular.mark s.face_empty).on a h hz) ((g.mark p.node).on a h hz) (by
      rw [g.sections_regular.res_mark s.face_empty p.face (Face.refines_empty _) a h hz,
        W.sections_mark p.node])

end IsGrid

namespace Factors

open scoped Classical in
local notation "U" => X.sections L.shape
open scoped Classical in
local notation "V" => W.sections (Slot.shape (L+R))
variable (g : W.Factors X Y L R μ) (a : L.shape.Valid false A)
  (b : R.shape.Valid false B) {f f' : C.Arr}
include g

open scoped Classical in
omit [T.Laws] in
theorem laws : Y.Laws (R.shape.all false) :=
  g.second.choose_spec.toRegular.toLaws

include a b

open scoped Classical in
theorem sq (act : W.Acts X Y L.shape R.shape μ A B f)
    (p : L.shape.Point P) (q : R.shape.Point Q) :
    Sq ((U).res ∅ P A * Y.res ∅ Q B) ((V).res ∅ (P ∪ Q) (A+B)) f (μ P Q A B) :=
  .of_on ((g.first.point_on p a).mul (g.laws.eval_on q.face b))
    (g.total.point_on (g.total.ind.apart.point p q) (a.add_add b))
    act.on ((g.left p a).on q.node b) (act.comm p q)

open scoped Classical in
theorem detect :
    ∃ P Q, L.shape.Point P ∧ R.shape.Point Q ∧ ((V).res ∅ (P ∪ Q) (A+B)).Mono := by
  obtain ⟨P,p⟩ := L.shape.face_empty.exists_large a
  obtain ⟨Q,q⟩ := R.shape.face_empty.exists_large b
  have d := g.total.ind.apart.large p q
  rw [Finset.empty_union] at d
  exact ⟨P,Q,p.point,q.point,g.total.res_mono d (a.add_add b)⟩

variable (act : W.Acts X Y L.shape R.shape μ A B f)
include act

open scoped Classical in
/-- Naturality of section multiplication for walls on left. -/
theorem d_left (h : L.shape.Step false pencil)
    (k' : W.Acts X Y L.shape R.shape μ (A + pencil.wt) B f') :
    f' ⊚ (U).d ∅ pencil A * (Y.X ∅ B).id = (V).d ∅ pencil (A+B) ⊚ f := by
  have a' := a.add_wt h
  obtain ⟨P,Q,p,q,j⟩ := g.detect a' b
  have l := (g.sq a' b k' p q).comp
    ((g.first.sq_d p a h).mul (.id (g.laws.eval_on q.face b)))
  have r := (g.total.sq_d (g.total.ind.apart.point p q) (a.add_add b)
    (h.mono_fits (Shape.fits_add_left ..))).comp (g.sq a b act p q)
  rw [add_right_comm A B] at r
  apply l.eq r j
  have e := (g.right q b).d p.node a h
  rw [freeze_d, Finset.union_comm Q, add_comm B] at e
  exact e

open scoped Classical in
theorem mark_left (h : L.shape.Allows H) {z} (hz : z ∈ T.H H)
    (k' : W.Acts X Y L.shape R.shape μ (A + H) B f') :
    f' ⊚ (U).mark ∅ H A z * (Y.X ∅ B).id = (V).mark ∅ H (A+B) z ⊚ f := by
  have a' := a.add_mark h
  obtain ⟨P,Q,p,q,j⟩ := g.detect a' b
  have l := (g.sq a' b k' p q).comp
    ((g.first.sq_mark p a h hz).mul (.id (g.laws.eval_on q.face b)))
  have r := (g.total.sq_mark (g.total.ind.apart.point p q) (a.add_add b)
    (h.mono (Shape.fits_add_left ..)) hz).comp (g.sq a b act p q)
  rw [add_right_comm A B] at r
  apply l.eq r j
  have e := (g.right q b).mark p.node a h hz
  rw [freeze_mark, Finset.union_comm Q, add_comm B] at e
  exact e

open scoped Classical in
theorem d_right (h : R.shape.Step false pencil)
    (k' : W.Acts X Y L.shape R.shape μ A (B + pencil.wt) f') :
    f' ⊚ ((U).X ∅ A).id * Y.d ∅ pencil B = (V).d ∅ pencil (A+B) ⊚ f := by
  have b' := b.add_wt h
  obtain ⟨P,Q,p,q,j⟩ := g.detect a b'
  have r := (g.total.sq_d (g.total.ind.apart.point p q) (a.add_add b)
    (h.mono_fits (Shape.fits_add_right ..))).comp (g.sq a b act p q)
  rw [add_assoc] at r
  exact ((g.sq a b' k' p q).comp ((Sq.id (g.first.point_on p a)).mul (g.laws.sq_d q.face b h))).eq
    r j ((g.left p a).d q.node b h)

end Factors
end Grid

open scoped Classical in
theorem Grid.IsAllGrid.change [Ambient C]
    (g : W.IsAllGrid s false m) (h : s.Same t) :
    W.IsAllGrid t false (m * s.I.relDelta t.I) where
  toRegular := by rw [← h.all]; exact g.toRegular
  cuts := by rw [← h.all]; exact g.cuts
  rk p a := by
    rw [g.rk (h.face.mpr p) (h.valid.mpr a), h.cap (h.face.mpr p), mul_assoc]

namespace Grid

variable {L' R' : Slot k}

open scoped Classical in
theorem Acts.change [C.Tensor] {f : C.Arr}
    (act : W.Acts X Y s t μ A B f)
    {s' t' : Shape k} (l : s.Same s') (r : t.Same t') :
    W.Acts X Y s' t' μ A B f where
  on := by rw [← l.sections, ← (l.add r).sections]; exact act.on
  iso := act.iso
  comm p q := by
    rw [← (l.add r).sections, ← l.sections]
    exact act.comm (l.point.mpr p) (r.point.mpr q)

namespace Factors

variable [Ambient C]
variable (g : W.Factors X Y L R μ) (a : L.shape.Valid false A)
  (b : R.shape.Valid false B) {f f' : C.Arr}
include g

open scoped Classical in
theorem change (l : L.Same L') (r : R.Same R') :
    W.Factors X Y L' R' μ where
  total := g.total.change (l.add r)
  first := g.first.change l
  second := ⟨_,g.second.choose_spec.change r.shape⟩
  pair := r.pair.symm.trans g.pair
  left p a := by
    rw [← r.shape.dom]
    exact g.left (l.shape.point.mpr p) (l.shape.valid.mpr a)
  right q b := by
    rw [← l.shape.dom]
    exact g.right (r.shape.point.mpr q) (r.shape.valid.mpr b)

open scoped Classical in
omit g in
private theorem iso_zero {I J : C.Ob} (i : I.rk = 0) (j : J.rk = 0) :
    (I.zero J).Iso := by
  rw [Ob.rk_eq_zero] at i j
  exact ⟨(Arr.ker_le_full _).trans_eq i |>.antisymm bot_le,
    (Arr.im_le_full _).antisymm (j.le.trans bot_le)⟩

open scoped Classical in
omit g in
private theorem eq_zero {I J : C.Ob} (i : I.rk = 0) (h : f :ₒ I ⟶ J) (h' : f' :ₒ I ⟶ J) :
    f = f' := by
  apply (iso_zero i i).epi.cancel h.src.symm h'.src.symm
  simp [h.tgt, h'.tgt]

variable [T.Laws]

open scoped Classical in
local notation "U" => X.sections L.shape
open scoped Classical in
local notation "V" => W.sections (Slot.shape (L+R))

include a b

open scoped Classical in
private theorem zero (hz : L.shape.cap ∅ A = 0 ∨ R.shape.cap ∅ B = 0) :
    ∃ f, W.Acts X Y L.shape R.shape μ A B f := by
  have ht := g.total.ind.apart.cap_union L.shape.face_empty R.shape.face_empty a b
  rw [Finset.empty_union,mul_eq_zero.mpr hz] at ht
  have t := g.total.vol_eq_zero (L+R).shape.face_empty (a.add_add b) ht
  have s : ((U).X ∅ A * Y.X ∅ B).rk = 0 := by
    rw [Ob.rk_mul,mul_eq_zero]
    apply hz.imp (g.first.vol_eq_zero L.shape.face_empty a)
    intro z
    rw [g.second.choose_spec.rk R.shape.face_empty b, z, mul_zero]
  refine ⟨_,⟨rfl,rfl⟩,iso_zero s t,fun p q => eq_zero s
    ((g.total.point_on (g.total.ind.apart.point p q) (a.add_add b)).comp ⟨rfl,rfl⟩)
    (((g.left p a).on q.node b).comp ((g.first.point_on p a).mul (g.laws.eval_on q.face b)))⟩

open scoped Classical in
theorem lift_reference
    (refcase : ∀ (l r : Slot k), W.Factors X Y l r μ →
      ∃ f, W.Acts X Y l.shape r.shape μ l.width r.width f) :
    ∃ f, W.Acts X Y L.shape R.shape μ A B f := by
  by_cases z : L.shape.cap ∅ A = 0 ∨ R.shape.cap ∅ B = 0
  · exact g.zero a b z
  obtain ⟨L',l,rfl⟩ := Slot.exists_change a
    ((L.shape.face_empty.cap_nonneg ..).lt_of_ne' (not_or.mp z).1)
  obtain ⟨R',r,rfl⟩ := Slot.exists_change b
    ((R.shape.face_empty.cap_nonneg ..).lt_of_ne' (not_or.mp z).2)
  obtain ⟨_,h⟩ := refcase L' R' (g.change l r)
  exact ⟨_,h.change l.shape.symm r.shape.symm⟩

end Factors
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
