/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.BoundaryMap
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.DDFixed

/-! # Cube scheme -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The `n`-cube shape: one vertex for each set of axes, with a specified map along every
inclusion. This is the shape of the `n`-fold marked increment `C_n` (Section 9). -/
def cubeShape (n : ℕ) : SystemShape.{u} where
  Vertex := ULift.{u} (Set (Fin n))
  vertexFinite := inferInstance
  specified s t := s.down ⊆ t.down

/-- A working scheme on the `n`-cube shape whose objects are functorial along inclusions, so
each object is a `FaceFamily` (its projections). This is the Lean carrier for the marked
scheme `C_n`: an object `J ∈ C_n` has proper projections `J ↾ s` for `s ⊊ n` and top `J`. -/
structure CubeScheme (K : AbstractElementaryClass.{u}) (n : ℕ) where
  /-- The working scheme whose diagrams have the shape of the cube. -/
  W : WorkingScheme K (cubeShape.{u} n)
  edge_refl : ∀ {μ} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (s : Set (Fin n)),
    (W.asSystem hμ X).edge (i := ⟨s⟩) (j := ⟨s⟩) (Set.Subset.refl s) =
      Language.Embedding.refl K.τ ((W.asSystem hμ X).obj ⟨s⟩).carrier
  edge_trans : ∀ {μ} (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) {s t r : Set (Fin n)}
    (hst : s ⊆ t) (htr : t ⊆ r),
    (W.asSystem hμ X).edge (i := ⟨s⟩) (j := ⟨r⟩) (hst.trans htr) =
      ((W.asSystem hμ X).edge (i := ⟨t⟩) (j := ⟨r⟩) htr).comp
        ((W.asSystem hμ X).edge (i := ⟨s⟩) (j := ⟨t⟩) hst)
  /-- The scheme's *specified distinguished data*: the marks of `C_n` (aec.tex 3624). A `0`-cube
  has none; the increment `C_{n+1} = (C_n)^b` carries its axis marks (`Increment`). -/
  markData : DistinguishedData W

/-- The face family (projections and their inclusions) of an object of a cube scheme. -/
def CubeScheme.faces {K : AbstractElementaryClass.{u}} {n : ℕ} (C : CubeScheme K n)
    {μ : Cardinal.{u}} (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ) : FaceFamily K n where
  obj s := (C.W.asSystem hμ X).obj ⟨s⟩
  inK s := (C.W.asSystem hμ X).inK ⟨s⟩
  incl h := (C.W.asSystem hμ X).edge (i := ⟨_⟩) (j := ⟨_⟩) h
  incl_strong h := (C.W.asSystem hμ X).edge_strong (i := ⟨_⟩) (j := ⟨_⟩) h
  incl_refl s := C.edge_refl hμ X s
  incl_trans hst htu := C.edge_trans hμ X hst htu

/-- Working-package and level properties of `C_n`: a working package on the cube shape,
with objects at every eligible level, at working levels only, whose arrows are the componentwise
strong embeddings preserving its distinguished data (the Section 9 convention). These rule out the
object-free
(`WorkingScheme.emptied`) vacuity. They do not identify the marks: Theorem 9.3 separately
specifies the construction by `CubeScheme.IteratedIncrement` in `IteratedIncrement.lean`. -/
structure CubeScheme.IsMarked {K : AbstractElementaryClass.{u}} {n : ℕ}
    (C : CubeScheme K n) : Prop where
  package : IsWorkingPackage C.W
  nonempty : ∀ μ (hμ : μ ∈ C.W.eligible), Nonempty (C.W.Object μ hμ)
  working : ∀ μ ∈ C.W.eligible, IsWorkingLevel μ
  /-- Section 9 preamble (aec.tex 3624): "We work with schemes whose arrows are componentwise
  strong system embeddings, preserving the specified distinguished data." The data are the
  scheme's *specified* marks `C.markData`, not merely "some data that happens to work": in the
  iterated increment `C_{n+1} = (C_n)^b` these are the marks of both layers together with the
  axis marks `(axis A).mark`, each at its own vertex (`Increment.markIdx`,
  `IteratedIncrement.lean`);
  permitted arrows preserve them (`Increment.permitted_preserves`, `MarkLayout.lean`). A
  `0`-cube has `DistinguishedData.none`. -/
  arrows : Section8Arrows C.W C.markData
  /-- A structural isomorphism is exactly a permitted componentwise bijection. This records the
  meaning of "isomorphism onto the entire system" needed when the next marked increment uses
  Theorem 8.6. -/
  componentwiseIso : ComponentwiseIso C.W
  /-- Convention 5.3's unbounded, countably-sup-closed supply is retained at every stage, so
  the next marked increment can be applied to this scheme. -/
  eligible : EligibleSubclass C.W.eligible C.W.eligible
  /-- REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the standing assumption of Section 8
  on the presentations, Definition 5.2(2) (aec.tex 2103) "Fixed distinguished data are included in
  this request"; aec.tex 4072 "All distinguished data here already belong to the parameter model
  ... adding them as constants" (`DDFixedPres`). -/
  ddFixed : DDFixedPres C.W C.markData

/-- A boundary occurrence of a cube-scheme object: an element of a proper projection, read as
an occurrence of the system. -/
def CubeScheme.boundaryOcc {K : AbstractElementaryClass.{u}} {n : ℕ} (C : CubeScheme K n)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} (X : C.W.Object μ hμ) (s : Set (Fin n))
    (x : ((C.faces hμ X).obj s).carrier) : Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ X) :=
  ⟨⟨s⟩, x⟩

end
end AEC
