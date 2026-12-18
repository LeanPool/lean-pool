/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.RemoveArity83
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: the target V.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The target** (proof of Lemma 8.3, aec.tex 3387): "Let V be all-dominated over X_H + b', with
b' of the prescribed type." The type of the finite mark `b` over `X_H` has an all-dominated
realization `b'` in some `V` over `X_H` (the finite clause of Theorem 7.9,
`infra_82_finite_realization`, through the second clause of `RemoveArityLevels83`).
interpretation: "b' of the prescribed type" is read as `tp(b'/X_H) = tp(b/X_H)`; by the mark
clause of `hBA` (3372 "the mark in Y_H realizes p_{X_H}") this is the prescribed type `p_{X_H}`,
and only the equality with `tp(b/X_H)` is used afterwards (3391 the recursion starts from it).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_target_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS)
    (_hBA : D.BoundedArity hLS) (hRA : RemoveArityLevels83 W P R)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) :
    ∃ (V : W.Object #I (D.hT.1 hI))
      (g : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem (D.hT.1 hI) V))
      (hg : W.permitted (X := D.X I hI) (Y := V) g)
      (b' : D.bIdx I hI → Occurrence K S (W.asSystem (D.hT.1 hI) V)),
      AllDominated g hg (D.bIdx I hI) b' ∧
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (⟨#I, D.hT.1 hI, V, g, hg, D.bIdx I hI, b'⟩ : TupleOver K S W (D.hT.1 hI) (D.X I hI))
        (Equiv.refl _) (Equiv.refl _) := by
  have hfin : Finite (D.bIdx I hI) := by
    obtain ⟨em, -⟩ := D.hmarkC I hI
    exact Finite.of_equiv _ em.symm
  obtain ⟨V, g, hg, b', hAll, hGal⟩ := hRA.2.1 #I (D.hT.1 hI) (D.hTR hI) (D.X I hI)
    (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI)) rfl hfin
  exact ⟨V, g, hg, b', hAll, hGal⟩

end
end AEC
