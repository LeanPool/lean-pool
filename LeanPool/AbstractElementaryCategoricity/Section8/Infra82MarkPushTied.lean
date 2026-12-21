/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary
public import LeanPool.AbstractElementaryCategoricity.Section8.StationaryPrescription
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTiedGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:80-92
- step: The prescribed type of the mark in the second base is the free extension of its type in the
  first base.
- excerpt: Suppose first that a pair maps to another pair at the same level. The prescribed type of
  the mark in the second base is the free extension of its type in the first base. For each bounded
  t in the first upper object, Lemma 7.2 therefore says that its joint type with the mark in the
  second base is the free extension of its old joint type. Choose bounded approximation lists in
  the old base computing this joint type and its mark marginal at the needed testing arities, and
  include the base entries of t.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper): the step quoted above, aec.tex Lemma 8.2
proof, "The prescribed type of the mark in the second base is the free extension of its type in
the first base", is about marks: `b` realizes `p_A` and `b'` realizes `p_B` (Definition 8.1, "b ∈ Y
realizes p_X"), and `p_B` is the free extension of `p_A` along the arrow ("for every arrow X → X′
... p_X′ is the free extension of p_X", `P.along`). The earlier stub quantified over arbitrary
tuples `b` of `HA` with no realization hypothesis, which the English step does not cover; the only
caller (`infra_82_orbit_same_level_mark_pos`) has both realizations, so they are now hypotheses.
The second mark is `bN` read through the mark matching `σ` ("taking the mark to the mark").

Interpretation (Dec 8, not a repair): the prescription is a Definition 8.1 prescription in the
tied reading `TiedAlongGeneral` (aec.tex 3303 "for every arrow X → X', including an arrow between
eligible levels, p_{X'} is the free extension of p_X"), as in `infra_82_mark_reflect_general` and
the single-model `infra_82_mark_tied_along_single`; the structure field `P.along` is the untied
`IsFreeLift`, which does not give tied freeness. Proof: `infra_82_mark_tied_general` at `ν = μ`. -/
theorem infra_82_mark_push_tied {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (P : StationaryPrescription K S W) (hTA : P.TiedAlongGeneral)
    {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible}
    {A B HA HB : W.Object μ hμ}
    (inclA : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ HA))
    (hinclA : W.permitted (X := A) (Y := HA) inclA)
    (inclB : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ HB))
    (hinclB : W.permitted (X := B) (Y := HB) inclB)
    (fX : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (_hfX : W.permitted (X := A) (Y := B) fX)
    (fY : SystemArrow K S (W.asSystem hμ HA) (W.asSystem hμ HB))
    (_hfY : W.permitted (X := HA) (Y := HB) fY)
    (_hcomm : SystemArrow.comp inclA fY = SystemArrow.comp fX inclB)
    {idx idxN : Type u} (b : idx → Occurrence K S (W.asSystem hμ HA))
    (bN : idxN → Occurrence K S (W.asSystem hμ HB)) (σ : idx ≃ idxN)
    (eA : idx ≃ (P.assign hμ A).idx)
    (_hA : SameGaloisType (asTuple inclA hinclA b) (P.assign hμ A) eA (Equiv.refl _))
    (eB : idxN ≃ (P.assign hμ B).idx)
    (_hB : SameGaloisType (asTuple inclB hinclB bN) (P.assign hμ B) eB (Equiv.refl _))
    (_hcarry : ∀ i, fY.mapOcc (b i) = bN (σ i)) :
    General.IsTiedFreeMixed fX (asTuple inclA hinclA b)
      (asTuple inclB hinclB (fun k => bN (σ k))) (Equiv.refl idx) :=
  infra_82_mark_tied_general P hTA le_rfl inclA hinclA inclB hinclB fX _hfX fY _hfY _hcomm b bN σ
    eA _hA eB _hB _hcarry

end
end AEC
