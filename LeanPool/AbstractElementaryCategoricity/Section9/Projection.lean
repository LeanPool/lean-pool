/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section6.FreeExtension

/-! # Projection -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A **projection** `P : C → D` of working schemes (Proposition 9.1): `D`'s vertices are
retained vertices of `C` (`vmap`), every `C`-level is a `D`-level, `P` takes objects to objects
(with vertexwise isomorphisms onto the retained components) and permitted arrows, including
mixed-level ones, to permitted arrows, compatibly with those isomorphisms. -/
structure SchemeProjection {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S') where
  /-- The map locating the vertices of the projected shape in the original shape. -/
  vmap : S'.Vertex → S.Vertex
  levels : ∀ {μ : Cardinal.{u}}, μ ∈ C.eligible → μ ∈ D.eligible
  /-- The projected object at each eligible level. -/
  obj : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible}, C.Object μ hμ → D.Object μ (levels hμ)
  /-- The vertexwise identification between the projection and the original model at the retained
  vertex. -/
  iso : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} (X : C.Object μ hμ) (v : S'.Vertex),
    ((C.asSystem hμ X).obj (vmap v)).carrier ≃[K.τ] ((D.asSystem (levels hμ) (obj X)).obj v).carrier
  /-- The projected arrow between the projected scheme objects. -/
  arr : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y)), C.permitted (X := X) (Y := Y) f →
    SystemArrow K S' (D.asSystem (levels hμ) (obj X)) (D.asSystem (levels hν) (obj Y))
  arr_permitted : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f),
    D.permitted (X := obj X) (Y := obj Y) (arr X Y f hf)
  arr_comm : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f) (v : S'.Vertex) (x),
    (arr X Y f hf).onVertex v (iso X v x) = iso Y v (f.onVertex (vmap v) x)

namespace SchemeProjection

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- A tuple of occurrences in the retained sorts of a `C`-system. -/
abbrev Retained {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} (X : C.Object μ hμ) (α : Type u) :=
  α → Σ v : S'.Vertex, ((C.asSystem hμ X).obj (P.vmap v)).carrier

/-- The retained tuple read in `C`. -/
def full {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ} {α : Type u}
    (xs : P.Retained X α) : α → Occurrence K S (C.asSystem hμ X) :=
  fun i => ⟨P.vmap (xs i).1, (xs i).2⟩

/-- The retained tuple read in the projection `P X`. -/
def proj {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ} {α : Type u}
    (xs : P.Retained X α) : α → Occurrence K S' (D.asSystem (P.levels hμ) (P.obj X)) :=
  fun i => ⟨(xs i).1, P.iso X _ (xs i).2⟩

/-- Read occurrences of `P X` in the corresponding retained vertices of `X`. -/
def unproj {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    {α : Type u} (xs : α → Occurrence K S' (D.asSystem _ (P.obj X))) : P.Retained X α :=
  fun i => ⟨(xs i).1, (P.iso X _).symm (xs i).2⟩

@[simp] theorem proj_unproj {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    {α : Type u} (xs : α → Occurrence K S' (D.asSystem _ (P.obj X))) :
    P.proj (P.unproj xs) = xs := by
  funext i
  exact congrArg (Sigma.mk (xs i).1) ((P.iso X _).apply_symm_apply _)

/-- **Diagram comparison hypothesis** of Proposition 9.1: for bounded retained tuples (bounded at
both levels), equality of `C`-diagrams is equivalent to equality of projected `D`-diagrams. -/
def Comparison : Prop :=
  ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν) {α : Type u}
    (xs : P.Retained X α) (ys : P.Retained Y α), #α < μ → #α < ν →
    (C.DiagramEq (X := X) (Y := Y) (P.full xs) (P.full ys) ↔
      D.DiagramEq (X := P.obj X) (Y := P.obj Y) (P.proj xs) (P.proj ys))

/-- A tuple over a `C`-object whose entries lie in retained sorts. -/
structure RetainedOver {μ : Cardinal.{u}} (hμ : μ ∈ C.eligible) (X : C.Object μ hμ) where
  /-- The eligible level of the host carrying the retained occurrences. -/
  ν : Cardinal.{u}
  hν : ν ∈ C.eligible
  /-- The larger scheme object in which the retained tuple lies. -/
  host : C.Object ν hν
  /-- The arrow from the fixed base to the host of the retained tuple. -/
  incl : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν host)
  incl_arrow : C.permitted (X := X) (Y := host) incl
  /-- The coordinate type of the retained tuple. -/
  idx : Type u
  /-- The retained occurrences realizing the tuple in its host. -/
  val : P.Retained host idx

/-- The `C`-type it determines (parameters: all of `X`, forgotten components included). -/
def RetainedOver.toFull {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (p : P.RetainedOver hμ X) : TupleOver K S C hμ X :=
  ⟨p.ν, p.hν, p.host, p.incl, p.incl_arrow, p.idx, P.full p.val⟩

/-- Its projection: a `D`-type over `P X`. -/
def RetainedOver.toProj {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}
    (p : P.RetainedOver hμ X) : TupleOver K S' D (P.levels hμ) (P.obj X) :=
  ⟨p.ν, P.levels p.hν, P.obj p.host, P.arr X p.host p.incl p.incl_arrow,
    P.arr_permitted X p.host p.incl p.incl_arrow, p.idx, P.proj p.val⟩

/-- The same retained tuple, read over the source of an arrow by composing inclusions. -/
def RetainedOver.restrict {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν}
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f) (q : P.RetainedOver hν Y) :
    P.RetainedOver hμ X :=
  ⟨q.ν, q.hν, q.host, SystemArrow.comp f q.incl, C.comp f q.incl hf q.incl_arrow, q.idx, q.val⟩


/-- The projected arrow, read through the vertex isomorphisms. -/
theorem arr_apply {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f) (v : S'.Vertex)
    (y : ((D.asSystem (P.levels hμ) (P.obj X)).obj v).carrier) :
    (P.arr X Y f hf).onVertex v y =
      P.iso Y v (f.onVertex (P.vmap v) ((P.iso X v).symm y)) := by
  conv_lhs => rw [← (P.iso X v).apply_symm_apply y]
  exact P.arr_comm X Y f hf v _

/-- Projection preserves composition of arrows, so `RetainedOver.restrict` commutes with
projection. -/
theorem arr_comp {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {hρ : ρ ∈ C.eligible} (X : C.Object μ hμ) (Y : C.Object ν hν) (Z : C.Object ρ hρ)
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (g : SystemArrow K S (C.asSystem hν Y) (C.asSystem hρ Z))
    (hf : C.permitted (X := X) (Y := Y) f) (hg : C.permitted (X := Y) (Y := Z) g) :
    P.arr X Z (SystemArrow.comp f g) (C.comp f g hf hg) =
      SystemArrow.comp (P.arr X Y f hf) (P.arr Y Z g hg) := by
  apply SystemArrow.ext
  intro v
  ext y
  simp only [P.arr_apply, SystemArrow.comp, Language.Embedding.comp_apply,
    Language.Equiv.symm_apply_apply]


theorem sameGaloisType_toFull_restrict {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible}
    {hν : ν ∈ C.eligible} {X : C.Object μ hμ} {Y : C.Object ν hν}
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f) (q : P.RetainedOver hν Y)
    {t : TupleOver K S C hμ X} {idx : Type u}
    (e₁ : t.idx ≃ idx) (e₂ : q.idx ≃ idx) :
    SameGaloisType t (RetainedOver.restrict P f hf q).toFull e₁ e₂ ↔
      SameGaloisType t (AEC.TupleOver.restrict f hf q.toFull) e₁ e₂ := by
  simp only [SameGaloisType, RetainedOver.toFull, RetainedOver.restrict,
    AEC.TupleOver.restrict]
  exact Iff.rfl

theorem sameGaloisType_toProj_restrict {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible}
    {hν : ν ∈ C.eligible} {X : C.Object μ hμ} {Y : C.Object ν hν}
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y))
    (hf : C.permitted (X := X) (Y := Y) f) (q : P.RetainedOver hν Y)
    {t : TupleOver K S' D (P.levels hμ) (P.obj X)} {idx : Type u}
    (e₁ : t.idx ≃ idx) (e₂ : q.idx ≃ idx) :
    SameGaloisType t (RetainedOver.restrict P f hf q).toProj e₁ e₂ ↔
      SameGaloisType t
        (AEC.TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
        e₁ e₂ := by
  have h := P.arr_comp X Y q.host f q.incl hf q.incl_arrow
  simp only [SameGaloisType, RetainedOver.toProj, RetainedOver.restrict,
    AEC.TupleOver.restrict, h]
  exact Iff.rfl

end SchemeProjection

end
end AEC
