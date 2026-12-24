/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Yoneda

/-! # Model -/

@[expose] public section

namespace OAI

universe u v w

namespace Grothendieck

/-- A sequence of cell types with compatible source and target maps. -/
structure GlobularSet where
  /-- The type of cells in a given dimension. -/
  Cell : ℕ → Type u
  /-- The lower-dimensional source face of a cell. -/
  source : ∀ n, Cell (n + 1) → Cell n
  /-- The lower-dimensional target face of a cell. -/
  target : ∀ n, Cell (n + 1) → Cell n
  source_source : ∀ n x, source n (source (n + 1) x) = source n (target (n + 1) x)
  target_source : ∀ n x, target n (source (n + 1) x) = target n (target (n + 1) x)

namespace GlobularSet

/-- A dimensionwise map preserving sources and targets. -/
@[ext]
structure Hom (X Y : GlobularSet.{u}) where
  /-- The map on cells in a given dimension. -/
  app : ∀ n, X.Cell n → Y.Cell n
  source_app : ∀ n x, app n (X.source n x) = Y.source n (app (n + 1) x)
  target_app : ∀ n x, app n (X.target n x) = Y.target n (app (n + 1) x)

/-- Two positive-dimensional cells have the same source and target. -/
def Parallel (X : GlobularSet.{u}) : ∀ n, X.Cell n → X.Cell n → Prop
  | 0, _, _ => True
  | n + 1, x, y => X.source n x = X.source n y ∧ X.target n x = X.target n y

/-- An oriented higher cell joins the two given cells. -/
def Joined (X : GlobularSet.{u}) (n : ℕ) (x y : X.Cell n) : Prop :=
  ∃ h : X.Cell (n + 1), X.source n h = x ∧ X.target n h = y

theorem Joined.parallel {X : GlobularSet.{u}} {n : ℕ} {x y : X.Cell n}
    (h : X.Joined n x y) : X.Parallel n x y := by
  obtain ⟨h, rfl, rfl⟩ := h
  cases n with
  | zero => trivial
  | succ n => exact ⟨X.source_source n h, X.target_source n h⟩

theorem Hom.map_joined {X Y : GlobularSet.{u}} (f : Hom X Y) {n : ℕ}
    {x y : X.Cell n} (h : X.Joined n x y) : Y.Joined n (f.app n x) (f.app n y) := by
  obtain ⟨h, hs, ht⟩ := h
  exact ⟨f.app (n + 1) h, by rw [← f.source_app, hs], by rw [← f.target_app, ht]⟩

/-- Boundary data in a given dimension, consisting of two parallel faces in positive dimension.
-/
def Boundary (X : GlobularSet.{u}) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => { p : X.Cell n × X.Cell n // X.Parallel n p.1 p.2 }

/-- The boundary determined by a cell's source and target. -/
def boundary (X : GlobularSet.{u}) : ∀ n, X.Cell n → X.Boundary n
  | 0, _ => PUnit.unit
  | n + 1, x => ⟨(X.source n x, X.target n x), by
      cases n with
      | zero => trivial
      | succ n => exact ⟨X.source_source n x, X.target_source n x⟩⟩

theorem Hom.map_parallel {X Y : GlobularSet.{u}} (f : Hom X Y) {n : ℕ}
    {x y : X.Cell n} (h : X.Parallel n x y) :
    Y.Parallel n (f.app n x) (f.app n y) := by
  cases n with
  | zero => trivial
  | succ n =>
    change _ = _ ∧ _ = _
    exact ⟨by rw [← f.source_app, ← f.source_app, h.1],
      by rw [← f.target_app, ← f.target_app, h.2]⟩

/-- Map boundary data by applying a globular map to its faces. -/
def Hom.boundaryMap {X Y : GlobularSet.{u}} (f : Hom X Y) : ∀ n, X.Boundary n → Y.Boundary n
  | 0, _ => PUnit.unit
  | n + 1, b => ⟨(f.app n b.val.1, f.app n b.val.2), by
      cases n with
      | zero => trivial
      | succ n =>
        exact ⟨by rw [← f.source_app, ← f.source_app, b.property.1],
          by rw [← f.target_app, ← f.target_app, b.property.2]⟩⟩

end GlobularSet

open CategoryTheory CategoryTheory.Limits Opposite

/-- An object of the globe category, specified by its dimension. -/
@[ext]
structure Globe where
  /-- The dimension of a globe. -/
  dim : ℕ

namespace Globe

/-- The identity or a choice of lower-dimensional face of a globe. -/
inductive Face : ℕ → ℕ → Type
  | id (n : ℕ) : Face n n
  | face {m n : ℕ} (lt : m < n) (side : Bool) : Face m n

namespace Face

/-- Compose face maps by retaining the face at the smaller dimension. -/
def comp {m n k : ℕ} : Face m n → Face n k → Face m k
  | .id _, g => g
  | .face h b, .id _ => .face h b
  | .face h b, .face h' _ => .face (h.trans h') b

@[simp]
theorem id_comp {m n} (f : Face m n) : comp (.id m) f = f := rfl

@[simp]
theorem comp_id {m n} (f : Face m n) : comp f (.id n) = f := by cases f <;> rfl

theorem assoc {a b c d} (f : Face a b) (g : Face b c) (h : Face c d) :
    comp (comp f g) h = comp f (comp g h) := by
  cases f <;> cases g <;> cases h <;> rfl

end Face

instance : Category Globe where
  Hom m n := Face m.dim n.dim
  id m := .id m.dim
  comp := Face.comp
  id_comp _ := rfl
  comp_id {X Y} f := by cases X; cases Y; cases f <;> rfl
  assoc {W X Y Z} f g h := by
    cases W; cases X; cases Y; cases Z
    cases f <;> cases g <;> cases h <;> rfl

/-- The selected face inclusion between two distinct dimensions. -/
def face {m n : ℕ} (h : m < n) (side : Bool) : Globe.mk m ⟶ Globe.mk n :=
  Face.face h side

/-- The source-face inclusion in the globe category. -/
def source (n : ℕ) : Globe.mk n ⟶ Globe.mk (n + 1) := face (Nat.lt_succ_self n) false

/-- The target-face inclusion in the globe category. -/
def target (n : ℕ) : Globe.mk n ⟶ Globe.mk (n + 1) := face (Nat.lt_succ_self n) true

@[simp]
theorem source_source (n) : source n ≫ source (n + 1) = source n ≫ target (n + 1) := rfl

@[simp]
theorem target_source (n) : target n ≫ source (n + 1) = target n ≫ target (n + 1) := rfl

end Globe

/-- A presheaf of types on the globe category. -/
abbrev GlobularPresheaf := Globeᵒᵖ ⥤ Type u

namespace GlobularPresheaf

/-- Read the cell types and face maps of a globular presheaf. -/
def underlying (X : GlobularPresheaf.{u}) : GlobularSet.{u} where
  Cell n := X.obj (op (Globe.mk n))
  source n := X.map (Globe.source n).op
  target n := X.map (Globe.target n).op
  source_source n x := by
    have h := congrArg (fun f => X.map f) (congrArg Quiver.Hom.op (Globe.source_source n))
    simpa only [op_comp, X.map_comp, types_comp_apply] using ConcreteCategory.congr_hom h x
  target_source n x := by
    have h := congrArg (fun f => X.map f) (congrArg Quiver.Hom.op (Globe.target_source n))
    simpa only [op_comp, X.map_comp, types_comp_apply] using ConcreteCategory.congr_hom h x

/-- The cellwise map induced by a natural transformation of globular presheaves. -/
def underlyingMap {X Y : GlobularPresheaf.{u}} (f : X ⟶ Y) : X.underlying.Hom Y.underlying where
  app n := f.app (op (Globe.mk n))
  source_app n x := by
    exact ConcreteCategory.congr_hom (f.naturality (Globe.source n).op) x
  target_app n x := by
    exact ConcreteCategory.congr_hom (f.naturality (Globe.target n).op) x

/-- The globe represented as a presheaf, with its values lifted to the required universe. -/
def disk (n : ℕ) : GlobularPresheaf.{u} := uliftYoneda.{u}.obj (Globe.mk n)

/-- The map of representable disks induced by a globe face. -/
def face {m n : ℕ} (h : m < n) (side : Bool) : disk.{u} m ⟶ disk.{u} n :=
  uliftYoneda.{u}.map (Globe.face h side)

end GlobularPresheaf

/-- A finite list of iterated globe attachments indexed by the last globe's dimension. -/
inductive Table : ℕ → Type
  | globe (n : ℕ) : Table n
  | attach {last : ℕ} (T : Table last) (b h : ℕ) (left : b < last) (right : b < h) : Table h

namespace Table

/-- The height of a dimension table. -/
def height : {n : ℕ} → Table n → ℕ
  | _, .globe n => n
  | _, .attach T _ h _ _ => max T.height h

/-- The presheaf realizing the table together with its last globe's inclusion. -/
noncomputable def realizeWithLast : {n : ℕ} → Table n →
    (Σ X : GlobularPresheaf.{0}, GlobularPresheaf.disk n ⟶ X)
  | _, .globe n => ⟨GlobularPresheaf.disk n, 𝟙 _⟩
  | _, .attach T _ h hl hr =>
    let prev := T.realizeWithLast
    let f := GlobularPresheaf.face hl true ≫ prev.2
    let g := GlobularPresheaf.face hr false
    ⟨pushout f g, pushout.inr f g⟩

/-- The iterated pushout of the globes in a dimension table. -/
noncomputable def realize {n} (T : Table n) : GlobularPresheaf.{0} := T.realizeWithLast.1

/-- The map from the last globe into the realized table. -/
noncomputable def lastInclusion {n} (T : Table n) : GlobularPresheaf.disk n ⟶ T.realize :=
  T.realizeWithLast.2

end Table

/-- A dimension table paired with the dimension of its last globe. -/
abbrev Shape := Σ n, Table n

namespace Shape

/-- The globular presheaf presented by a shape. -/
noncomputable def realize (S : Shape) : GlobularPresheaf.{0} := S.2.realize

/-- The height of the table underlying the shape. -/
def height (S : Shape) : ℕ := S.2.height

/-- The shape with a single globe in the given dimension. -/
def globe (n : ℕ) : Shape := ⟨n, Table.globe n⟩

noncomputable instance : Category Shape where
  Hom S T := S.realize ⟶ T.realize
  id S := 𝟙 S.realize
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc


/-- The selected face map between single-globe shapes. -/
noncomputable def face {m n : ℕ} (h : m < n) (side : Bool) : globe m ⟶ globe n :=
  GlobularPresheaf.face h side

/-- The source-face map between successive single-globe shapes. -/
noncomputable def source (n : ℕ) : globe n ⟶ globe (n + 1) := face (Nat.lt_succ_self n) false

/-- The target-face map between successive single-globe shapes. -/
noncomputable def target (n : ℕ) : globe n ⟶ globe (n + 1) := face (Nat.lt_succ_self n) true

/-- Attach a globe to the last globe of a shape along the prescribed seam. -/
def attach (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) : Shape :=
  ⟨h, Table.attach S.2 b h hl hr⟩

/-- The map of the common face into the last globe of the shape. -/
noncomputable def seam (S : Shape) {b : ℕ} (hl : b < S.1) : globe b ⟶ S :=
  show GlobularPresheaf.disk b ⟶ S.realize from
    GlobularPresheaf.face hl true ≫ S.2.lastInclusion

/-- The pushout map from the original shape into the attached shape. -/
noncomputable def inl (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) :
    S ⟶ S.attach b h hl hr :=
  pushout.inl (GlobularPresheaf.face hl true ≫ S.2.lastInclusion)
    (GlobularPresheaf.face hr false)

/-- The pushout map from the newly attached globe into the attached shape. -/
noncomputable def inr (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h) :
    globe h ⟶ S.attach b h hl hr :=
  pushout.inr (GlobularPresheaf.face hl true ≫ S.2.lastInclusion)
    (GlobularPresheaf.face hr false)

end Shape

/-- Category operations on shapes and the map from geometric shape morphisms. -/
structure TheoryData where
  /-- The type of theory morphisms between two shapes. -/
  Hom : Shape → Shape → Type v
  /-- The identity theory morphism. -/
  id : ∀ S, Hom S S
  /-- Composition of theory morphisms. -/
  comp : ∀ {S T U}, Hom S T → Hom T U → Hom S U
  id_comp : ∀ {S T} (f : Hom S T), comp (id S) f = f
  comp_id : ∀ {S T} (f : Hom S T), comp f (id T) = f
  assoc : ∀ {R S T U} (f : Hom R S) (g : Hom S T) (h : Hom T U),
    comp (comp f g) h = comp f (comp g h)
  /-- Regard a geometric shape morphism as a theory morphism. -/
  base : ∀ {S T}, (S ⟶ T) → Hom S T
  base_id : ∀ S, base (𝟙 S) = id S
  base_comp : ∀ {R S T} (f : R ⟶ S) (g : S ⟶ T), base (f ≫ g) = comp (base f) (base g)

namespace TheoryData

/-- An object of the category presented by the theory data. -/
structure Obj (C : TheoryData.{v}) where
  /-- The globular shape underlying a theory object. -/
  shape : Shape

instance (C : TheoryData.{v}) : Category C.Obj where
  Hom S T := C.Hom S.shape T.shape
  id S := C.id S.shape
  comp f g := C.comp f g
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

/-- The shape functor into the category of the theory. -/
noncomputable def arity (C : TheoryData.{v}) : Shape ⥤ C.Obj where
  obj S := ⟨S⟩
  map f := C.base f
  map_id := C.base_id
  map_comp := C.base_comp

/-- The arity functor sends each globe attachment to a pushout. -/
def PreservesGlobularSums (C : TheoryData.{v}) : Prop :=
  ∀ (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h),
    IsPushout (C.arity.map (S.seam hl)) (C.arity.map (Shape.face hr false))
      (C.arity.map (S.inl b h hl hr)) (C.arity.map (S.inr b h hl hr))

end TheoryData

/-- A theory on globular shapes whose arity functor preserves globular sums. -/
structure GlobularTheory extends TheoryData.{v} where
  sums : toTheoryData.PreservesGlobularSums

namespace GlobularTheory

/-- The category's object type associated with a globular theory. -/
abbrev Obj (C : GlobularTheory.{v}) := C.toTheoryData.Obj

/-- A map of theories that fixes their shapes and respects their geometric morphisms. -/
@[ext]
structure Morphism (C D : GlobularTheory.{v}) where
  /-- The map on theory morphisms at the given source and target shapes. -/
  map : ∀ {S T}, C.Hom S T → D.Hom S T
  map_id : ∀ S, map (C.id S) = D.id S
  map_comp : ∀ {R S T} (f : C.Hom R S) (g : C.Hom S T),
    map (C.comp f g) = D.comp (map f) (map g)
  map_base : ∀ {S T} (f : S ⟶ T), map (C.base f) = D.base f

namespace Morphism

/-- The identity map of a globular theory. -/
def id (C : GlobularTheory.{v}) : Morphism C C where
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_base _ := rfl

/-- Composition of maps between globular theories. -/
def comp {C D E : GlobularTheory.{v}} (f : Morphism C D) (g : Morphism D E) : Morphism C E where
  map a := g.map (f.map a)
  map_id S := by rw [f.map_id, g.map_id]
  map_comp a b := by rw [f.map_comp, g.map_comp]
  map_base a := by rw [f.map_base, g.map_base]

end Morphism

/-- The boundary compatibility condition on two theory morphisms out of a globe. -/
def Parallel (C : GlobularTheory.{v}) {S : Shape} :
    ∀ n, C.Hom (Shape.globe n) S → C.Hom (Shape.globe n) S → Prop
  | 0, _, _ => True
  | n + 1, f, g =>
    C.comp (C.base (Shape.source n)) f = C.comp (C.base (Shape.source n)) g ∧
    C.comp (C.base (Shape.target n)) f = C.comp (C.base (Shape.target n)) g

/-- A parallel pair with an arity satisfying the dimension condition for a filler. -/
structure AdmissiblePair (C : GlobularTheory.{v}) where
  /-- The dimension of the two parallel maps. -/
  n : ℕ
  /-- The common target shape of the parallel maps. -/
  arity : Shape
  height : arity.height ≤ n + 1
  /-- The first morphism in the admissible pair. -/
  source : C.Hom (Shape.globe n) arity
  /-- The second morphism in the admissible pair. -/
  target : C.Hom (Shape.globe n) arity
  parallel : C.Parallel n source target

/-- A morphism fills a transported admissible pair if its faces are the two given maps. -/
def Fills {C D : GlobularTheory.{v}} (f : Morphism C D) (p : C.AdmissiblePair)
    (z : D.Hom (Shape.globe (p.n + 1)) p.arity) : Prop :=
  D.comp (D.base (Shape.source p.n)) z = f.map p.source ∧
  D.comp (D.base (Shape.target p.n)) z = f.map p.target

/-- The universal property of extending a theory by fillers for specified admissible pairs. -/
def IsFreeExtension {C D : GlobularTheory.{v}} (f : Morphism C D)
    (G : Type v) (pair : G → C.AdmissiblePair)
    (filler : ∀ g, D.Hom (Shape.globe ((pair g).n + 1)) (pair g).arity) : Prop :=
  (∀ g, Fills f (pair g) (filler g)) ∧
  ∀ (E : GlobularTheory.{v}) (a : Morphism C E)
    (chosen : ∀ g, E.Hom (Shape.globe ((pair g).n + 1)) (pair g).arity),
    (∀ g, Fills a (pair g) (chosen g)) →
    ∃! b : Morphism D E, f.comp b = a ∧ ∀ g, b.map (filler g) = chosen g

/-- A sequential presentation of a theory by free extensions from an initial theory. -/
structure CellularPresentation (C : GlobularTheory.{v}) where
  /-- The globular theory at the given stage of the presentation. -/
  stage : ℕ → GlobularTheory.{v}
  initial : ∀ D : GlobularTheory.{v}, Nonempty (Unique (Morphism (stage 0) D))
  /-- The free-extension map to the next theory. -/
  step : ∀ r, Morphism (stage r) (stage (r + 1))
  /-- The indexing type of freely adjoined fillers at the stage. -/
  generators : ℕ → Type v
  /-- The admissible boundary pair filled by a generator. -/
  pair : ∀ r, generators r → (stage r).AdmissiblePair
  /-- The filler selected for a generator in the next stage. -/
  filler : ∀ r g, (stage (r + 1)).Hom (Shape.globe ((pair r g).n + 1)) (pair r g).arity
  free : ∀ r, IsFreeExtension (step r) (generators r) (pair r) (filler r)
  /-- The map from a stage into the presented colimit theory. -/
  inclusion : ∀ r, Morphism (stage r) C
  compatible : ∀ r, (step r).comp (inclusion (r + 1)) = inclusion r
  colimit : ∀ (D : GlobularTheory.{v}) (a : ∀ r, Morphism (stage r) D),
    (∀ r, (step r).comp (a (r + 1)) = a r) →
    ∃! b : Morphism C D, ∀ r, (inclusion r).comp b = a r

/-- A cellularly presented theory in which every admissible pair has a filler. -/
def IsCoherator (C : GlobularTheory.{v}) : Prop :=
  Nonempty C.CellularPresentation ∧
  ∀ p : C.AdmissiblePair, ∃ z, Fills (Morphism.id C) p z


/-- Include the globe category into the category of globular shapes. -/
noncomputable def shapeGlobes : Globe ⥤ Shape where
  obj n := Shape.globe n.dim
  map f := uliftYoneda.map f
  map_id n := by exact uliftYoneda.map_id n
  map_comp f g := by exact uliftYoneda.map_comp f g

/-- The functor from globes into the theory through its arity functor. -/
noncomputable def globes (C : GlobularTheory.{v}) : Globe ⥤ C.Obj :=
  shapeGlobes ⋙ C.toTheoryData.arity

/-- A presheaf on the theory that sends globular sums to pullbacks. -/
structure Model (C : GlobularTheory.{v}) where
  /-- The underlying presheaf of a globular model. -/
  presheaf : C.Objᵒᵖ ⥤ Type v
  sums : ∀ (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h),
    IsPullback
      (presheaf.map (C.toTheoryData.arity.map (S.inl b h hl hr)).op)
      (presheaf.map (C.toTheoryData.arity.map (S.inr b h hl hr)).op)
      (presheaf.map (C.toTheoryData.arity.map (S.seam hl)).op)
      (presheaf.map (C.toTheoryData.arity.map (Shape.face hr false)).op)

namespace Model

instance (C : GlobularTheory.{v}) : Category C.Model where
  Hom X Y := X.presheaf ⟶ Y.presheaf
  id X := 𝟙 X.presheaf
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- The globular set obtained by restricting a model to globes. -/
noncomputable def underlying {C : GlobularTheory.{v}} (X : C.Model) : GlobularSet.{v} :=
  GlobularPresheaf.underlying (C.globes.op ⋙ X.presheaf)

/-- Restrict a morphism of models to the underlying globular sets. -/
noncomputable def underlyingMap {C : GlobularTheory.{v}} {X Y : C.Model} (f : X ⟶ Y) :
    X.underlying.Hom Y.underlying :=
  GlobularPresheaf.underlyingMap (Functor.whiskerLeft C.globes.op f)

/-- The representable model associated with a globular shape. -/
noncomputable def freeShape (C : GlobularTheory.{v}) (S : Shape) : C.Model where
  presheaf := yoneda.obj ⟨S⟩
  sums T b h hl hr := ((C.sums T b h hl hr).op.map (yoneda.obj ⟨S⟩)).flip

/-- The representable model for a single globe. -/
noncomputable def disk (C : GlobularTheory.{v}) (n : ℕ) : C.Model :=
  freeShape C (Shape.globe n)

/-- The source-face inclusion of model disks. -/
noncomputable def J (C : GlobularTheory.{v}) (n : ℕ) : disk C n ⟶ disk C (n + 1) :=
  show (disk C n).presheaf ⟶ (disk C (n + 1)).presheaf from
    yoneda.map (C.toTheoryData.arity.map (Shape.source n))

/-- The universal data for adjoining cells along their full boundaries. -/
structure BoundaryAttachment {C : GlobularTheory.{v}} {X Y : C.Model} (f : X ⟶ Y) where
  /-- The indexing type of the attached cells. -/
  index : Type v
  /-- The dimension of the attached cell with the given index. -/
  dimension : index → ℕ
  /-- The boundary in the starting model for an attached cell. -/
  boundary : ∀ k, X.underlying.Boundary (dimension k)
  /-- The corresponding adjoined cell in the target model. -/
  cell : ∀ k, Y.underlying.Cell (dimension k)
  cell_boundary : ∀ k, Y.underlying.boundary _ (cell k) =
    (underlyingMap f).boundaryMap _ (boundary k)
  universal : ∀ (Z : C.Model) (g : X ⟶ Z)
    (z : ∀ k, Z.underlying.Cell (dimension k)),
    (∀ k, Z.underlying.boundary _ (z k) = (underlyingMap g).boundaryMap _ (boundary k)) →
    ∃! h : Y ⟶ Z, f ≫ h = g ∧ ∀ k, (underlyingMap h).app _ (cell k) = z k

/-- A transfinite sequence of boundary attachments presenting a model from an initial model. -/
structure CellularPresentation {C : GlobularTheory.{v}} (X : C.Model) where
  /-- The indexing order of the transfinite presentation. -/
  order : Type v
  /-- The linear order on the stages. -/
  linearOrder : LinearOrder order
  /-- The least stage of the presentation. -/
  orderBot : OrderBot order
  /-- The successor operation on the stages. -/
  succOrder : SuccOrder order
  wellFoundedLT : WellFoundedLT order
  /-- The starting object of the presentation. -/
  initial : C.Model
  /-- The initiality witness for the starting model. -/
  isInitial : IsInitial initial
  /-- The morphism from the starting model to the presented model. -/
  start : initial ⟶ X
  /-- The transfinite composition witnessing the map from the initial model. -/
  chain : @TransfiniteCompositionOfShape _ _ order linearOrder orderBot
    _ _ start succOrder wellFoundedLT
  /-- The boundary-attachment data for a successor step. -/
  attachment : ∀ j, ¬ IsMax j → BoundaryAttachment
    (chain.F.map (homOfLE (Order.le_succ j)))

/-- The model admits a presentation by boundary attachments. -/
def IsCellular {C : GlobularTheory.{v}} (X : C.Model) : Prop := Nonempty X.CellularPresentation

end Model

/-- The admissible pair formed by two copies of the identity morphism of a globe. -/
def unitPair (C : GlobularTheory.{v}) (n : ℕ) : C.AdmissiblePair where
  n := n
  arity := Shape.globe n
  height := Nat.le_succ n
  source := C.id (Shape.globe n)
  target := C.id (Shape.globe n)
  parallel := by cases n <;> simp [Parallel]

/-- A choice of filler for the unit pair in a coherator. -/
noncomputable def unit (C : GlobularTheory.{v}) (hC : C.IsCoherator) (n : ℕ) :
    C.Hom (Shape.globe (n + 1)) (Shape.globe n) := Classical.choose (hC.2 (C.unitPair n))

end GlobularTheory

namespace GlobularTheory.Model

/-- Evaluate a theory morphism contravariantly on a model. -/
def eval {C : GlobularTheory.{v}} (X : C.Model) {S T : Shape} (f : C.Hom S T) :
    X.presheaf.obj (op (⟨T⟩ : C.Obj)) → X.presheaf.obj (op (⟨S⟩ : C.Obj)) :=
  X.presheaf.map (show (⟨S⟩ : C.Obj) ⟶ ⟨T⟩ from f).op

/-- Apply the coherator's unit operation to a cell. -/
noncomputable def unitCell {C : GlobularTheory.{v}} (X : C.Model) (hC : C.IsCoherator)
    (n : ℕ) (x : X.underlying.Cell n) : X.underlying.Cell (n + 1) :=
  X.eval (C.unit hC n) x

/-- Iterate unit cells on a given zero-dimensional basepoint. -/
noncomputable def baseCell {C : GlobularTheory.{v}} (X : C.Model) (hC : C.IsCoherator)
    (x : X.underlying.Cell 0) : ∀ n, X.underlying.Cell n
  | 0 => x
  | n + 1 => X.unitCell hC n (X.baseCell hC x n)

theorem map_unitCell {C : GlobularTheory.{v}} {X Y : C.Model} (f : X ⟶ Y)
    (hC : C.IsCoherator) (n : ℕ) (x : X.underlying.Cell n) :
    (underlyingMap f).app (n + 1) (X.unitCell hC n x) =
      Y.unitCell hC n ((underlyingMap f).app n x) := by
  exact ConcreteCategory.congr_hom (f.naturality
    (show (op (⟨Shape.globe n⟩ : C.Obj)) ⟶ op ⟨Shape.globe (n + 1)⟩ from
      Quiver.Hom.op (C.unit hC n))) x

theorem map_baseCell {C : GlobularTheory.{v}} {X Y : C.Model} (f : X ⟶ Y)
    (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ) :
    (underlyingMap f).app n (X.baseCell hC x n) =
      Y.baseCell hC ((underlyingMap f).app 0 x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [baseCell, map_unitCell, ih]

/-- Cells whose two faces both equal the iterated unit of the basepoint. -/
def Loops {C : GlobularTheory.{v}} (X : C.Model) (hC : C.IsCoherator)
    (x : X.underlying.Cell 0) (n : ℕ) : Type v :=
  { z : X.underlying.Cell (n + 1) // X.underlying.source n z = X.baseCell hC x n ∧
      X.underlying.target n z = X.baseCell hC x n }

/-- The quotient of zero-dimensional cells by the relation of being joined. -/
def Components {C : GlobularTheory.{v}} (X : C.Model) : Type v :=
  Quot (X.underlying.Joined 0)

/-- The quotient of based loops by the relation of being joined by a higher cell. -/
def HomotopyGroup {C : GlobularTheory.{v}} (X : C.Model) (hC : C.IsCoherator)
    (x : X.underlying.Cell 0) (n : ℕ) : Type v :=
  Quot (fun a b : X.Loops hC x n => X.underlying.Joined (n + 1) a.val b.val)

/-- The map on based loops induced by a model morphism. -/
noncomputable def loopsMap {C : GlobularTheory.{v}} {X Y : C.Model} (f : X ⟶ Y)
    (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ) :
    X.Loops hC x n → Y.Loops hC ((underlyingMap f).app 0 x) n := by
  have hb : ∀ k, (underlyingMap f).app k (X.baseCell hC x k) =
      Y.baseCell hC ((underlyingMap f).app 0 x) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := ConcreteCategory.congr_hom (f.naturality
        (show (op (⟨Shape.globe k⟩ : C.Obj)) ⟶ op ⟨Shape.globe (k + 1)⟩ from
          Quiver.Hom.op (C.unit hC k))) (X.baseCell hC x k)
      change (underlyingMap f).app (k + 1) (X.unitCell hC k (X.baseCell hC x k)) =
        Y.unitCell hC k ((underlyingMap f).app k (X.baseCell hC x k)) at h
      simpa only [baseCell, ih] using h
  exact fun z => ⟨(underlyingMap f).app (n + 1) z.val,
    by rw [← (underlyingMap f).source_app, z.property.1, hb],
    by rw [← (underlyingMap f).target_app, z.property.2, hb]⟩

/-- The induced map on components. -/
noncomputable def componentsMap {C : GlobularTheory.{v}} {X Y : C.Model} (f : X ⟶ Y) :
    X.Components → Y.Components :=
  Quot.map ((underlyingMap f).app 0) (by
    rintro _ _ ⟨h, hs, ht⟩
    exact ⟨(underlyingMap f).app _ h,
      by rw [← (underlyingMap f).source_app, hs],
      by rw [← (underlyingMap f).target_app, ht]⟩)

/-- The induced map on the based homotopy quotients. -/
noncomputable def homotopyMap {C : GlobularTheory.{v}} {X Y : C.Model} (f : X ⟶ Y)
    (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ) :
    X.HomotopyGroup hC x n → Y.HomotopyGroup hC ((underlyingMap f).app 0 x) n :=
  Quot.map (loopsMap f hC x n) (by
    rintro _ _ ⟨h, hs, ht⟩
    exact ⟨(underlyingMap f).app _ h,
      by rw [← (underlyingMap f).source_app, hs]; rfl,
      by rw [← (underlyingMap f).target_app, ht]; rfl⟩)

/-- A morphism inducing bijections on components and all based homotopy quotients. -/
def WeakEquivalence {C : GlobularTheory.{v}} (hC : C.IsCoherator) {X Y : C.Model}
    (f : X ⟶ Y) : Prop :=
  Function.Bijective (componentsMap f) ∧
    ∀ (x : X.underlying.Cell 0) (n : ℕ), Function.Bijective (homotopyMap f hC x n)

end GlobularTheory.Model

end Grothendieck

end OAI
