/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.StationaryPrescription
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedWorkingScheme

/-! # Marked pair -/

@[expose] public section

namespace AEC
section

universe u

/-- The shape of the marked increment `C^b` (Section 8): two copies of `S` (base `X` and
extension `Y`), with the specified maps of each copy and the inclusion `X_v → Y_v`. -/
def SystemShape.doubled (S : SystemShape.{u}) : SystemShape.{u} where
  Vertex := S.Vertex ⊕ S.Vertex
  vertexFinite := by have := S.vertexFinite; infer_instance
  specified
    | Sum.inl i, Sum.inl j => S.specified i j
    | Sum.inr i, Sum.inr j => S.specified i j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr _, Sum.inl _ => False

/-- The **distinguished data** of a working scheme (Section 8 convention; Definition 5.2(2):
"Fixed distinguished data are included in this request"): at each object a family of
occurrences, each carrying a label. For the input scheme `C` with no marks the family is empty
(`DistinguishedData.none`); for a marked scheme it is the mark, all positions carrying one label
(Definition 8.1: "The inclusions and the mark are part of the structure"); for the pointed
scheme of Proposition 10.6 it is the enumeration of the copy of `M₀`, labelled by position
("Arrows preserve the indicated copy pointwise"). -/
structure DistinguishedData {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) where
  /-- The type of labels recording the kinds of distinguished occurrences. -/
  Label : Type u
  /-- The indices of the distinguished data assigned to a scheme object. -/
  idx : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}, W.Object μ hμ → Type u
  /-- The selected occurrences in the scheme object's system. -/
  dat : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
    idx X → Occurrence K S (W.asSystem hμ X)
  /-- The label of each of the distinguished occurrences. -/
  lab : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ), idx X → Label

/-- No distinguished data. -/
def DistinguishedData.none {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : DistinguishedData W where
  Label := PUnit
  idx _ := PEmpty
  dat _ i := i.elim
  lab _ i := i.elim

/-- A system arrow preserves the distinguished data: it carries the data of the source,
entry by entry, onto the data of the target, matching labels (a bijection of the index
families, as "taking the mark to the mark" matches the mark's positions). -/
def DistinguishedData.Preserves {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (D : DistinguishedData W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) : Prop :=
  ∃ σ : D.idx X ≃ D.idx Y, ∀ i, D.lab Y (σ i) = D.lab X i ∧ f.mapOcc (D.dat X i) = D.dat Y (σ i)

theorem DistinguishedData.preserves_none {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) :
    (DistinguishedData.none W).Preserves f :=
  ⟨Equiv.refl _, fun i => i.elim⟩

/-- **Standing convention of Section 8.** English: "Throughout this Section, C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data. In particular, there is no additional condition on
intersections or on bases." (`SystemArrow` already preserves the specified maps.) A hypothesis,
not a `WorkingScheme` field; `D` is the scheme's distinguished data. -/
def Section8Arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (D : DistinguishedData W) : Prop :=
  ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
    W.permitted (X := X) (Y := Y) f ↔ (∀ v, K.Strong (f.onVertex v)) ∧ D.Preserves f

/-- With no vertices there are no occurrences, so every arrow preserves the distinguished data. -/
theorem DistinguishedData.preserves_of_isEmpty {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (D : DistinguishedData W)
    (hv : ¬ Nonempty S.Vertex)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) : D.Preserves f := by
  have : IsEmpty (D.idx X) := ⟨fun i => hv ⟨(D.dat X i).1⟩⟩
  have : IsEmpty (D.idx Y) := ⟨fun i => hv ⟨(D.dat Y i).1⟩⟩
  exact ⟨Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i⟩

/-- A vertexwise inverse of a data-preserving arrow preserves the data. -/
theorem DistinguishedData.preserves_inverse {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (D : DistinguishedData W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (e : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (g : SystemArrow K S (W.asSystem hν Y) (W.asSystem hμ X))
    (hge : ∀ v x, g.onVertex v (e.onVertex v x) = x) (he : D.Preserves e) :
    D.Preserves g := by
  obtain ⟨σ, hσ⟩ := he
  refine ⟨σ.symm, fun j => ⟨?_, ?_⟩⟩
  · have := (hσ (σ.symm j)).1
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · have h2 := (hσ (σ.symm j)).2
    rw [Equiv.apply_symm_apply] at h2
    rw [← h2]
    obtain ⟨v, x⟩ := D.dat X (σ.symm j)
    simp only [SystemArrow.mapOcc_mk, hge]

/-- **Definition 8.1.** An object of the marked scheme `C_b` at level `μ` is a triple `(X, Y, b)`
with `b` realizing the prescribed type and `Y` all-dominated over `X + b`. -/
structure MarkedPair (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  /-- The common eligible level of the base and upper objects in the pair. -/
  μ : Cardinal.{u}
  hμ : μ ∈ W.eligible
  /-- The base object of the marked pair. -/
  X : W.Object μ hμ
  /-- The upper object carrying the marked occurrences. -/
  Y : W.Object μ hμ
  /-- The arrow including the base in the marked upper object. -/
  incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)
  incl_arrow : W.permitted (X := X) (Y := Y) incl
  /-- The index type of the mark. -/
  bIdx : Type u
  /-- The occurrences comprising the mark in the upper object. -/
  b : bIdx → Occurrence K S (W.asSystem hμ Y)
  /-- The realizing identification of the mark's list positions with the prescribed tuple's
  coordinates, kept as data (cycle 97 ruling) so that marks of different pairs can be matched by
  position. -/
  realEq : bIdx ≃ (P.assign hμ X).idx
  realizes : SameGaloisType (asTuple incl incl_arrow b) (P.assign hμ X) realEq (Equiv.refl _)
  dominated : AllDominated incl incl_arrow bIdx b

/-- An arrow of marked pairs is a commuting pair of arrows carrying the mark to the mark.
English (Definition 8.1): "An arrow is a commuting pair of componentwise strong embeddings taking
the mark to the mark." The mark is a tuple, so the arrow carries it entrywise: `markMap` matches
the list positions (cycle 95; it was setwise `∀ i, ∃ j`, which is weaker than the English when
mark values repeat). -/
structure MarkedArrow (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (M N : MarkedPair K S W P) where
  /-- The underlying arrow on the base objects. -/
  onX : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)
  /-- The underlying arrow on the marked upper objects. -/
  onY : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y)
  onX_arrow : W.permitted (X := M.X) (Y := N.X) onX
  onY_arrow : W.permitted (X := M.Y) (Y := N.Y) onY
  comm : SystemArrow.comp M.incl onY = SystemArrow.comp onX N.incl
  /-- The bijection of mark indices respected by the upper arrow. -/
  markMap : M.bIdx ≃ N.bIdx
  preserves_mark : ∀ i,
    (⟨(M.b i).1, onY.onVertex (M.b i).1 (M.b i).2⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y)) = N.b (markMap i)

/-- The joint tuple `(t, b)` of a bounded tuple `t` of `N.Y` with the mark, viewed over `M.X`
along `e : M.X → N.X` (the mark indexed through `σ : M.bIdx ≃ N.bIdx`). -/
def markedJointOver {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (M N : MarkedPair K S W P)
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx) {ι : Type u}
    (t : ι → Occurrence K S (W.asSystem N.hμ N.Y)) : TupleOver K S W M.hμ M.X :=
  ⟨N.μ, N.hμ, N.Y, SystemArrow.comp e N.incl, W.comp e N.incl he N.incl_arrow, ι ⊕ M.bIdx,
    Sum.elim t (fun j => N.b (σ j))⟩

/-- Bounded pair tuples `t` of `M` and `t′` of `N` are in the same pair orbit (comparison of
pair tuples) with the marks matched along `σ`: some isomorphism of marked pairs (vertexwise
bijective marked arrow) taking the mark to the mark along `σ` takes `t` to `t′`. English (Lemma 8.2
proof and §8.1): pair orbits are "pair isomorphism orbits"; an isomorphism of pairs takes the mark
to the mark as a tuple, so for `M = N` the matching is `σ = refl` (cycle 95; previously the mark
matching was unconstrained). -/
def PairOrbitEq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (M N : MarkedPair K S W P)
    (σ : M.bIdx ≃ N.bIdx)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)) : Prop :=
  ∃ arr : MarkedArrow K S W P M N, arr.markMap = σ ∧
    (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
    (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧ ∀ i, arr.onY.mapOcc (t i) = t' i

end
end AEC
