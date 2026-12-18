/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83RaTargetGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83RaExhaustGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83RaStepGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83RaUnionGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83RaPullbackGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "Removing the arity restriction", 3387-3393): "Consequently every
bounded tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated."
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true
support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): proved from five pieces following
3387-3393: the target `V` (`infra_83_ra_target_general`), exhausting lists of uniformly bounded
horizontal arity with the vertex witness models (`_ra_exhaust_`), the recursion of Proposition 7.5
(`_ra_step_`), the union arrow (`_ra_union_`) and the pull-back of isolation (`_ra_pullback_`). The
levels carry `hRA : RemoveArityLevels83 W P R` (3363 "a sufficiently closed input size λ"),
supplied in `infra_83_values_general`. -/
theorem infra_83_remove_arity_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hBA : D.BoundedArity hLS) (hRA : RemoveArityLevels83 W P R) :
    D.AllDom hLS := by
  intro I _ _ _ hI
  have hμR := D.hTR hI
  obtain ⟨V, g, hg, b', hAllV, hGal⟩ :=
    infra_83_ra_target_general W P hpack harr hiso hTA hcompIso hElig R hR D hLS hBA hRA I hI
  obtain ⟨α, c, e, q, hcard, hce, hcov, hq, hSC⟩ :=
    infra_83_ra_exhaust_general W P hpack harr hiso hTA hcompIso hElig R hR D hLS I hI (hRA.1 _ hμR)
  -- the mark is finite (`hmarkC`), hence bounded
  have hb : #(D.bIdx I hI) < #I := by
    obtain ⟨em, -⟩ := D.hmarkC I hI
    have : Finite (D.bIdx I hI) := Finite.of_equiv _ em.symm
    exact lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) (D.hTL _ hI).1.le
  -- "At each step the whole new list, the preceding list, and b satisfy the isolation
  -- conclusion already proved"
  have hisoN := fun n => (hBA I hI).2 (q n) (α n) (c n) (hcard n) (hq n)
  obtain ⟨d, hd, hGd⟩ := infra_83_ra_step_general W hpack (D.hT.1 hI) (D.X I hI) (D.Y I hI) V
    (D.incl I hI) (hLS.1 I hI).1 g hg (D.b I hI) b' hb c e hcard hce hisoN hGal
  obtain ⟨h, hh, hcomp, hbm⟩ := infra_83_ra_union_general W hpack (D.hT.1 hI) (D.X I hI)
    (D.Y I hI) V (D.incl I hI) (hLS.1 I hI).1 g hg (D.b I hI) b' c e hcard hce hcov hSC d hd hGd
  exact infra_83_ra_pullback_general W hpack (D.hT.1 hI) (hRA.2.2 _ (D.hT.1 hI) hμR) (D.X I hI)
    (D.Y I hI) V (D.incl I hI) (hLS.1 I hI).1 g hg (D.b I hI) b' h hh hcomp hbm hb hAllV

end
end AEC
