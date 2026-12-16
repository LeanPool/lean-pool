/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Topos.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

/-- A sheaf of commutative rings given by its stalks and locally compatible ring operations on
sheets. -/
structure RingSh (S : Site.{u}) where
  /-- The commutative ring at a point of the site. -/
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  /-- The sheets underlying the sheaf of rings. -/
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)

attribute [instance] RingSh.instCommRing

instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩

/-- A sheaf of modules over a sheaf of rings, presented through its stalks and sheets. -/
structure ModSh {S : Site.{u}} (R : RingSh.{u, v} S) where
  /-- The module over the local ring at the given point. -/
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  /-- The sheets underlying the sheaf of modules. -/
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)

attribute [instance] ModSh.instAddCommGroup ModSh.instModule

instance {S : Site.{u}} {R : RingSh.{u, v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩

namespace RingSh

variable (R : RingSh S)

/-- The families of ring elements over a chart. -/
abbrev Fam := S.Fam R
/-- Families of ring stalk elements without any local regularity requirement. -/
abbrev Raw := ∀ p, R p
/-- A family of ring elements over a chart satisfies the section condition. -/
abbrev Good {U : S.Obj} := R.sheets.Good (U := U)

instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg

/-- The regular module over a sheaf of rings. -/
abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul

end RingSh

variable {R : RingSh S}

namespace ModSh

variable (M : ModSh R)

/-- The families of module elements over a chart. -/
abbrev Fam := S.Fam M
/-- Families of module stalk elements without any local regularity requirement. -/
abbrev Raw := ∀ p, M p
/-- A family of module elements over a chart satisfies the section condition. -/
abbrev Good {U : S.Obj} := M.sheets.Good (U := U)

instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg

/-- Forget the scalar action and retain the sheaf of additive groups. -/
abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance

/-- Forget the module structure and retain the underlying sheaf of sets. -/
abbrev toSh : Sh S := ⟨_, M.sheets⟩

end ModSh

/-- Forget ring multiplication and retain the sheaf of additive groups. -/
abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
/-- Forget the ring structure and retain the underlying sheaf of sets. -/
abbrev RingSh.toSh (R : RingSh S) := R.self.toSh

/-- Morphism of sheaves of rings on the same site. -/
@[ext] structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  /-- Evaluate a ring sheaf morphism as a ring homomorphism at the chosen stalk. -/
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

/-- Morphism of modules over the same sheaf of rings. -/
@[ext] structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  /-- Evaluate a module sheaf morphism as a linear map at the chosen stalk. -/
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

namespace RingSh.Hom

variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩

/-- The identity ring sheaf morphism, acting identically on each stalk. -/
def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl

/-- Compose two ring sheaf morphisms by composing the homomorphisms at each stalk. -/
def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext; rfl

/-- The homomorphism on the underlying sheaves of additive groups. -/
abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

/-- The map between the underlying sheets of the ring sheaves. -/
abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

/-- Apply the ring sheaf morphism to each member of a family of stalk elements. -/
def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end RingSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩

/-- The identity module sheaf morphism with the identity linear maps on stalks. -/
def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl

/-- Compose module sheaf maps by composing their stalkwise linear maps. -/
def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext; rfl

/-- The underlying map of sheaves of additive groups. -/
abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

/-- The underlying map between the sheets of the module sheaves. -/
abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

/-- Apply the morphism pointwise to arbitrary families of module elements. -/
def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end ModSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

/-- The additive subgroup of stalkwise linear maps preserving the sheet structure. -/
def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)

instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩

instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩

instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩

instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩

instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩

instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩

instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl

/-- Evaluate module sheaf homomorphisms at a stalk as an additive homomorphism. -/
def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl

end ModSh.Hom

/-- Stalkwise ring equivalences that preserve the sheets of the ring sheaves. -/
@[ext] structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  /-- The ring equivalence at the chosen stalk. -/
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

/-- Stalkwise linear equivalences that preserve the sheets of the module sheaves. -/
@[ext] structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  /-- The linear equivalence at the chosen stalk. -/
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

/-- A family of bilinear maps of stalks that sends pairs of local sections to local sections. -/
@[ext] structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  /-- The bilinear map of module stalks at the chosen point. -/
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)

instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩

end OAI.NumberTheory.Transcendence
