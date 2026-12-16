/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Cx.Basic
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Topos.Geom

/-!
# Complexes of sheaves and arrows

`CxSh.Hom` = chain map.
`CxSh.Arrow A B` = over a geometric map `base` **from B's site to A's site**;
sends sections of A to sections of B (over pulled-back domains).
`Sh.Piece f U V` = over `f : Geom S T`, a morphism **from V to the
inverse image of U**. Thus an Arrow and a Piece with the same orientations
give a section map from sections of A over U to sections of B over V.

No boundedness conventions in this file.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}

/-- A sheaf of cochain complexes given by its stalk complexes and compatible degreewise sheets.
-/
structure CxSh (S : Site.{u}) where
  /-- The cochain complex at a point of the site. -/
  stalk : S.pt → Cx.{v}
  /-- The sheets of the terms of the stalk complexes in one degree. -/
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)

attribute [instance] CxSh.additive

namespace CxSh

/-- The sheaf of additive groups in the indicated degree. -/
@[implicit_reducible]
def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩

/-- The differential as a morphism of additive sheaves. -/
def d (A : CxSh S) {i j} (h : i + 1 = j) : (A.term i).Hom (A.term j) :=
  ⟨_, A.d_map h⟩

/-- A family of stalkwise cochain maps that respects sections in each degree. -/
structure Hom (A : CxSh S) (B : CxSh S) where
  /-- Evaluate the morphism of complex sheaves at the chosen stalk. -/
  app (p : S.pt) : A.stalk p ⟶ₖ B.stalk p
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}

/-- The induced morphism of additive sheaves in the specified degree. -/
def term (f : A.Hom B) (i : ℤ) : (A.term i).Hom (B.term i) :=
  ⟨_, f.map i⟩

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)

/-- The identity cochain map at every stalk of the complex sheaf. -/
def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩

/-- Compose two maps of complex sheaves by composing their stalk cochain maps. -/
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

/-- Stalkwise quasi-isomorphism. -/
def Qiso (f : A.Hom B) : Prop := ∀ p, (f.app p).Qiso

end Hom

end CxSh

/-- Pull a sheaf of complexes back along a map of sites. -/
@[implicit_reducible]
def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)

/-- Pull a morphism of sheaves of complexes back along the map of sites. -/
def Geom.pullCxHom (f : Geom S T) {A : CxSh T} {B : CxSh T} (u : A.Hom B) :
    (f.pullCx A).Hom (f.pullCx B) where
  app p := u.app (f p)
  map i := f.pull_map (u.map i)

namespace CxSh

/-- A map of sheaves of complexes over a specified site map. -/
structure Arrow (A : CxSh T) (B : CxSh S) where
  /-- The underlying site map, from the target site to the source site. -/
  base : Geom S T
  /-- The cochain map from the source stalk at the image point to the target stalk. -/
  app (p : S.pt) : A.stalk (base p) ⟶ₖ B.stalk p
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)

/-- Bundle a morphism on a fixed site as an arrow over the identity. -/
@[implicit_reducible]
def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i

namespace Arrow

variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) i x,
      (f.app p).f i x = (g.app p).f i (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => Cx.Hom.ext (ha p rfl)
  rfl

/-- View a morphism from the pulled-back complex sheaf as an arrow over the site map. -/
@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

/-- View the arrow as a morphism from the pulled-back source sheaf over the identity. -/
def hom (u : A.Arrow B) : (u.base.pullCx A).Hom B :=
  ⟨u.app, u.map⟩

/-- The bundled identity arrow of a complex sheaf. -/
@[implicit_reducible]
def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow

/-- Compose the complex sheaf maps together with their base maps. -/
@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p : R.pt) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (Geom.comp_assoc ..).symm fun _ => .refl _

end Arrow

lemma Hom.comp_arrow {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _

/-- The complex of sections over the specified sheaf of sets. -/
@[implicit_reducible]
def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)

end CxSh

namespace Sh

/-- A map of sheets into the pullback of a sheaf of sets. -/
structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  /-- The map of fibers into the source sheaf evaluated at the image point. -/
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app

namespace Piece

variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}

/-- View a sheaf morphism over the same site as a piece over the identity. -/
def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩

/-- The identity piece over the identity site map. -/
def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)

/-- Bundle a map into a pulled-back sheaf as a piece over the base map. -/
def ofMap (i : V.Hom (f.pullSh U)) : Piece f U V :=
  ⟨i.app, i.map⟩

/-- Forget the base-map packaging and retain the map into the pulled-back sheaf. -/
def hom (i : Piece f U V) : V.Hom (f.pullSh U) :=
  ⟨i.app, i.map⟩

/-- The piece corresponding to the identity map of a pulled-back sheaf. -/
def canonical (f : Geom S T) (U : Sh T) : Piece f U (f.pullSh U) :=
  ofMap (Sheets.id _)

/-- View a map into the sheets of a pulled-back chart as a piece over the chart sheaf. -/
def chart {U : T.Obj} (i : V.sheets.Hom (f.over U)) : Piece f (T.yon U) V :=
  ⟨i.app, by change V.sheets.Map (f.pullSheets (T.chart U)) _; rw [f.pull_chart]; exact i.map⟩

/-- First `i`, then `j`. -/
def trans (i : Piece f U V) (j : Piece g V W) : Piece (f.comp g) U W :=
  ⟨fun p x => i.app _ (j.app p x), by rw [Geom.pull_comp]; exact (g.pull_map i.map).comp j.map⟩

/-- Precompose the piece by a morphism into its source sheaf. -/
def pre (i : Piece f U V) {V' : Sh S} (k : V'.Hom V) : Piece f U V' :=
  ofMap (i.hom.comp k)

/-- Postcompose with the pullback of a morphism out of its target sheaf. -/
def post (i : Piece f U V) {U' : Sh T} (k : U.Hom U') : Piece f U' V :=
  ofMap ((f.pullHom k).comp i.hom)

/-- The unique piece with target the constant sheaf on a one-element set. -/
def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩

@[ext] lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl

end Piece

end Sh

namespace CxSh

variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}

/-- Evaluate a section complex at a stalk and a point of the sheaf of sets. -/
def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
    A.sectionCx U ⟶ₖ A.stalk p where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl

lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s

/-- Construct a term of the section complex from a pointwise family preserving the sheets. -/
def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩

namespace Arrow

/-- Apply the sheaf arrow on section complexes along the indicated piece. -/
def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    A.sectionCx U ⟶ₖ B.sectionCx V where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _

lemma eval_onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) :
    (B.sectionEval V p x).comp (u.onSection k) =
    (u.app p).comp (A.sectionEval U _ (k.app p x)) :=
  Cx.Hom.ext fun _ _ => rfl

lemma eval_onSection_f (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) (i s) :
    (B.sectionEval V p x).f i ((u.onSection k).f i s) =
    (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s) := rfl

lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl

lemma comp_onSection {W : Sh R} {C : CxSh R}
    (v : B.Arrow C) (u : A.Arrow B) (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onSection (k.trans l) = (v.onSection l).comp (u.onSection k) := rfl

lemma onSection_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onSection k = u'.onSection k' := by
  subst u'
  obtain rfl : k = k' := Sh.Piece.ext fun p x => h' p rfl x
  rfl

end Arrow

/-- Restrict the section complex along a morphism of sheaves of sets. -/
def res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) :
    A.sectionCx U ⟶ₖ A.sectionCx V :=
  (Arrow.id A).onSection (.ofHom i)

lemma res_comp (A : CxSh T) {U : Sh T} {V : Sh T} {W : Sh T}
    (i : V.Hom U) (j : W.Hom V) :
    A.res (i.comp j) = (A.res j).comp (A.res i) := rfl

lemma eval_res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) (p : T.pt) (x : V p) (j s) :
    (A.sectionEval V p x).f j ((A.res i).f j s) =
    (A.sectionEval U p (i p x)).f j s := rfl

namespace Hom

variable {C : CxSh T}

/-- Apply the map of complex sheaves to sections over a fixed sheaf of sets. -/
def onSection (f : A.Hom C) (U : Sh T) : A.sectionCx U ⟶ₖ C.sectionCx U :=
  f.arrow.onSection (.id _)

lemma id_onSection (U : Sh T) : (id A).onSection U = .id _ := rfl

lemma comp_onSection {D : CxSh T} (g : C.Hom D) (f : A.Hom C) (U : Sh T) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl

lemma eval_onSection (f : A.Hom C) (U : Sh T) (p : T.pt) (x : U p) (j s) :
    (C.sectionEval U p x).f j ((f.onSection U).f j s) =
    (f.app p).f j ((A.sectionEval U p x).f j s) := rfl

end Hom

/-- The complex of global sections. -/
abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)

/-- The presheaf of complexes of sections over site charts. -/
@[implicit_reducible]
def presheaf (A : CxSh S) : S.Objᵒᵖ ⥤ Cx where
  obj U := A.sectionCx (S.yon U.unop)
  map i := A.res (S.yonMap i.unop)
  map_id U := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (𝟙 _) p x)).f j s = _
    erw [S.map_id]
    rfl
  map_comp {U _ _} i k := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (k.unop ≫ i.unop) p x)).f j s = _
    erw [S.map_comp]
    rfl

/-- The constant sheaf whose stalks are the specified complex. -/
@[implicit_reducible]
def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _

/-- The arrow of constant complex sheaves given by a fixed cochain map over the site map. -/
@[implicit_reducible]
def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)

end CxSh
end OAI.NumberTheory.Transcendence
