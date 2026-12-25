/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch
public import LeanPool.AbstractElementaryCategoricity.Section3.UniformOrbitBound

/-!
# Placed comparisons in Theorem 12.2's forward step

- result: Theorem 12.2 (Exact geometric boundary lifting), placed comparison over the boundary
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:457-459
- step: definition: a tuple z* of terms over an enlargement J ⊆ J* of the target's order has the
  placed comparison prescribed by a source tuple x up to test size κ when, for every bounded
  occurrence-tagged boundary list of at most κ entries and every representation in E(J) of its
  transport along h, the joint K-diagram of x with the list equals that of z* with the represented
  list in E(J*).
- excerpt: aec.tex 4778 "Prescribe its joint comparisons with B⁺ by transport along h, and
  prescribe the actual values a⁺ for the old coordinates."; 4782 "For each bounded desired test
  size, closure under the full profile-count recursion in that lemma supplies a placement in an
  enlargement of this E-order realizing all prescriptions through that size. ... Thus a bounded
  tuple v* has the required placed comparison on every bounded query, with the previous coordinate
  equalities included. These are actual placements in arbitrary enlargements of the E-order; no
  horizontal-term representation of their new supports is assumed."
- note: INTERPRETATION (Dec 15): the target top is identified with E(J) by the top isomorphism `e`
  of a tiled presentation; a boundary query is an occurrence-tagged list as in (15)
  (`BoundaryMatch`), its transport is `h.onFace` read in the top, and its entries are represented
  by any terms over J; the comparison is `SD.same` at every infinite bound, as in (15). "Through
  that size" is `#γ ≤ κ`; "every bounded query" is the case κ = µ.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Placed comparison over the boundary** (aec.tex 4782): `zStar`, placed over `J* ⊇ J`, has
the joint K-diagram of `x` with every bounded boundary query of size at most `κ`, the query read
in the target top through `h` and the presentation `e : Y_top ≃ E(J)`. -/
def PlacedMatch {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) (E : OrderPresentation K) {J Jstar : Type u} [LinearOrder J] [Nonempty J]
    [LinearOrder Jstar] [Nonempty Jstar] (incl : J ↪o Jstar)
    (e : (Y.vertex Finset.univ).carrier ≃[K.τ] (E.obj J).carrier)
    {ζ : Type u} (x : ζ → (X.vertex Finset.univ).carrier)
    (zStar : ζ → SupportTerm E.lab E.arity Jstar) (κ : Cardinal.{u}) : Prop :=
  ∀ {γ : Type u} (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier)
    (rq : γ → SupportTerm E.lab E.arity J),
    (∀ i, E.realize (rq i) =
      e (Y.le (Finset.subset_univ _) (h.onFace (occ i).1.val (occ i).1.property (occ i).2))) →
    #γ ≤ κ → #(ζ ⊕ γ) < μ →
    ∀ (σ : Cardinal.{u}) (hσ : #(ζ ⊕ γ) ≤ σ) (_hσinf : aleph0 ≤ σ)
      (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ)) (hJ : SD.t σ ≤ Model.card (E.obj Jstar)),
      SD.same hσ (X.inK Finset.univ) (orderPresentation_obj_mem E Jstar) hX hJ
        (Sum.elim x (fun i => X.le (Finset.subset_univ _) (occ i).2))
        (fun k => E.realize (Sum.elim zStar (fun i => SupportTerm.along incl (rq i)) k))

end
end AEC
