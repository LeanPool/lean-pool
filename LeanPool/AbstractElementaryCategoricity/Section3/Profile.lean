/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section3.OrbitName
public import LeanPool.AbstractElementaryCategoricity.Section3.OrbitArrow
public import LeanPool.AbstractElementaryCategoricity.Section3.UniformOrbitBound
public import LeanPool.AbstractElementaryCategoricity.Section3.AdditivelyIndecomposable
public import LeanPool.AbstractElementaryCategoricity.Section1.Categorical

/-! # Profile -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The profile of a presentation, in the sense of Section 3.3: the named orbit-arrow
relation, together with the partial function sending each realized presentation record
to its orbit name. -/
structure Profile (Record Name : Type u) where
  /-- The relation on orbit names recorded by the comparison profile. -/
  arrow : Name → Name → Prop
  arrow_refl : ∀ n, arrow n n
  arrow_trans : ∀ a b c, arrow a b → arrow b c → arrow a c
  /-- The partial assignment of orbit names to presentation records. -/
  assign : Record → Option Name

/-- A package of common-profile data for Proposition 3.9: one indecomposable presentation of
`C_μ` and a cofinal family of indecomposable presentations of `C_a` sharing one assign. -/
structure CommonProfileSetup (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (θ a μ : Cardinal.{u}) (N : OrbitNaming K θ) (hθ : aleph0 ≤ θ) where
  /-- The reference ordinal used to index profile comparisons. -/
  β : _root_.Ordinal.{u}
  β_indecomposable : AdditivelyIndecomposable β
  β_card : β.card = μ
  β_cof : θ < Ordinal.cof β
  β_cof_a : a < Ordinal.cof β
  /-- The set of ordinals at which the common profile is realized. -/
  Deltas : Set (_root_.Ordinal.{u})
  deltas_spec : ∀ δ ∈ Deltas,
    AdditivelyIndecomposable δ ∧ δ.card = a ∧ θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord
  deltas_cofinal : ∀ η : _root_.Ordinal.{u}, η < (Order.succ a).ord →
    ∃ δ ∈ Deltas, η ≤ δ
  /-- The common partial assignment of orbit names to canonical records. -/
  assign : CanonicalRecord E.lab E.arity θ → Option (OrbitName K θ)
  /-- On the large presentation, the canonical record of a tuple receives its orbit name. -/
  assign_large :
    ∀ {I : Type u} [LinearOrder I] [Nonempty I] (_e : HOrder β ≃o I)
      {ι : Type u} (hι : #ι ≤ θ) (xs : ι → (E.obj I).carrier),
      assign (canonicalOfTuple E hθ hι xs) =
        some (N.name (orderPresentation_obj_mem E I) xs hι)
  /-- On each small presentation, the canonical record of a tuple receives its orbit name. -/
  assign_small :
    ∀ δ ∈ Deltas,
      ∀ {I : Type u} [LinearOrder I] [Nonempty I] (_e : HOrder δ ≃o I)
        {ι : Type u} (hι : #ι ≤ θ) (xs : ι → (E.obj I).carrier),
        assign (canonicalOfTuple E hθ hι xs) =
          some (N.name (orderPresentation_obj_mem E I) xs hι)
  /-- On the large presentation, a canonical record realized by the canonical reindexing of
  `xs` (along the fixed `embedBelow hι`, the one used by `canonicalOfTuple`) receives the name
  of `xs`.

  The reindexing must be the canonical one: an orbit naming separates a tuple from its
  non-conjugate permutations at categoricity cardinals, so no assign can be invariant under
  arbitrary bijections of the index set. -/
  assign_realizes_large :
    ∀ {I : Type u} [LinearOrder I] [Nonempty I] (_e : HOrder β ≃o I)
      {ι : Type u} (hι : #ι ≤ θ) (xs : ι → (E.obj I).carrier)
      (r : CanonicalRecord E.lab E.arity θ)
      (place : (CanonicalRecord.toOrbitRecord r).slot → I)
      (reindex : (CanonicalRecord.toOrbitRecord r).index ≃ ι),
      (∀ j : (CanonicalRecord.toOrbitRecord r).index, embedBelow hι (reindex j) = j.val) →
      RealizesOrbitRecord (I := I) E (CanonicalRecord.toOrbitRecord r) place
        (fun j => xs (reindex j)) →
      assign r = some (N.name (orderPresentation_obj_mem E I) xs hι)

end
end AEC
