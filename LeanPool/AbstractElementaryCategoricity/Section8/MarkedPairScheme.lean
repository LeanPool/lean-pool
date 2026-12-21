/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso

/-!
# The marked scheme `C^b` presented by marked pairs (Definition 8.1)

English (Definition 8.1): "An object of $C^{b}$ at level µ is a triple (X, Y, b), X ≤ Y, where
X, Y are objects of C at level µ, b ∈ Y realizes $p_{X}$, and Y is all-dominated over X + b.
The inclusions and the mark are part of the structure. An arrow is a commuting pair of
componentwise strong embeddings taking the mark to the mark."

A `MarkedPairScheme W P` is a working scheme of the doubled shape whose objects are presented
by marked pairs: the lower copy of each vertex is `X_v`, the upper copy is `Y_v`, the vertical
specified map is the inclusion `X ≤ Y`; every marked pair at one of its levels occurs up to
isomorphism, and its permitted arrows are exactly the `MarkedArrow`s read through the
presentations.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Definition 8.1** as a working scheme of shape `S.doubled` presented by marked pairs. -/
structure MarkedPairScheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  /-- The working scheme on the doubled diagram whose objects represent marked pairs. -/
  scheme : WorkingScheme K S.doubled
  componentwiseIso : ComponentwiseIso scheme
  /-- The marked pair `(X, Y, b)` presenting an object. -/
  pres : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible}, scheme.Object μ hμ → MarkedPair K S W P
  pres_level : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ),
    (pres X').μ = μ
  /-- The lower copy of vertex `v` is `X_v`. -/
  isoX : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ) (v : S.Vertex),
    ((scheme.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
      ((W.asSystem (pres X').hμ (pres X').X).obj v).carrier
  /-- The upper copy of vertex `v` is `Y_v`. -/
  isoY : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ) (v : S.Vertex),
    ((scheme.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
      ((W.asSystem (pres X').hμ (pres X').Y).obj v).carrier
  /-- The specified maps of the lower copy are those of `X`. -/
  isoX_edge : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ)
    {i j : S.Vertex} (h : S.specified i j) (x),
    isoX X' j ((scheme.asSystem hμ X').edge (i := Sum.inl i) (j := Sum.inl j) h x) =
      (W.asSystem (pres X').hμ (pres X').X).edge h (isoX X' i x)
  /-- The specified maps of the upper copy are those of `Y`. -/
  isoY_edge : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ)
    {i j : S.Vertex} (h : S.specified i j) (x),
    isoY X' j ((scheme.asSystem hμ X').edge (i := Sum.inr i) (j := Sum.inr j) h x) =
      (W.asSystem (pres X').hμ (pres X').Y).edge h (isoY X' i x)
  /-- The vertical specified map is the inclusion `X ≤ Y` ("The inclusions ... are part of the
  structure"). -/
  isoIncl : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} (X' : scheme.Object μ hμ)
    (v : S.Vertex) (x),
    isoY X' v ((scheme.asSystem hμ X').edge (i := Sum.inl v) (j := Sum.inr v) rfl x) =
      (pres X').incl.onVertex v (isoX X' v x)
  /-- Every marked pair at a level of the scheme is an object up to isomorphism of marked pairs. -/
  covers : ∀ (M : MarkedPair K S W P) (h : M.μ ∈ scheme.eligible),
    ∃ (X' : scheme.Object M.μ h) (a : MarkedArrow K S W P M (pres X')),
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧ ∀ v, Function.Bijective (a.onY.onVertex v)
  /-- Permitted arrows are exactly the marked arrows read through the presentations ("An arrow
  is a commuting pair of componentwise strong embeddings taking the mark to the mark"). -/
  permitted_iff : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ scheme.eligible} {hν : ν ∈ scheme.eligible}
    (X' : scheme.Object μ hμ) (Y' : scheme.Object ν hν)
    (f : SystemArrow K S.doubled (scheme.asSystem hμ X') (scheme.asSystem hν Y')),
    scheme.permitted (X := X') (Y := Y') f ↔
      ∃ a : MarkedArrow K S W P (pres X') (pres Y'),
        (∀ v x, a.onX.onVertex v (isoX X' v x) = isoX Y' v (f.onVertex (Sum.inl v) x)) ∧
        (∀ v x, a.onY.onVertex v (isoY X' v x) = isoY Y' v (f.onVertex (Sum.inr v) x))

namespace MarkedPairScheme

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

/-- The distinguished data of `C^b`: the mark, together with the distinguished data `D` of `C`
on each of the two copies (an arrow of `C^b` is a pair of arrows of `C`, which preserve `D`). -/
def data (W' : MarkedPairScheme W P) (D : DistinguishedData W) :
    DistinguishedData W'.scheme where
  Label := Option (D.Label ⊕ D.Label)
  idx X' := (W'.pres X').bIdx ⊕ (D.idx (W'.pres X').X ⊕ D.idx (W'.pres X').Y)
  dat X'
    | Sum.inl i => ⟨Sum.inr ((W'.pres X').b i).1, (W'.isoY X' _).symm ((W'.pres X').b i).2⟩
    | Sum.inr (Sum.inl j) => ⟨Sum.inl (D.dat _ j).1, (W'.isoX X' _).symm (D.dat _ j).2⟩
    | Sum.inr (Sum.inr j) => ⟨Sum.inr (D.dat _ j).1, (W'.isoY X' _).symm (D.dat _ j).2⟩
  lab _X'
    | Sum.inl _ => none
    | Sum.inr (Sum.inl j) => some (Sum.inl (D.lab _ j))
    | Sum.inr (Sum.inr j) => some (Sum.inr (D.lab _ j))

/-- A bijective embedding as an isomorphism. -/
noncomputable def equivOfBijective {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]
    (f : L.Embedding A B) (hf : Function.Bijective f) : A ≃[L] B :=
  { toEquiv := Equiv.ofBijective _ hf
    map_fun' := fun φ x => f.map_fun φ x
    map_rel' := fun r x => f.map_rel r x }

end MarkedPairScheme

end
end AEC
