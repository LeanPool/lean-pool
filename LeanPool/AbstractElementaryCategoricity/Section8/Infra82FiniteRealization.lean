/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralTheorem79Scheme

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:73-78
- step: Existence is Theorem 7.9 applied to the finite prescription.
- excerpt: Proof. Existence is Theorem 7.9 applied to the finite prescription. The pointed
  existence and uniqueness assertions follow from Proposition 7.5: its back-and-forth form retains
  prescribed bounded tuples with the same type together with the mark. Necessity of the displayed
  type condition follows from invariance.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Existence is the finite clause of Theorem 7.9 (`general_theorem_7_9_scheme`) for the
working scheme `W`, on the eligible subclass `R`. `CategoricalUnbounded K` is the paper's standing
hypothesis (aec.tex 489: "it suffices to fix one AEC K categorical in unboundedly many cardinals"),
already carried by `lemma_8_2`. -/
theorem infra_82_finite_realization {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        (X : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ))
        (p : TupleOver K S W ((EligibleSubclass.trans hE hR).1 hμ) X), p.ν = μ → Finite p.idx →
        ∃ (Y : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ))
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K S (W.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨Cl⟩ := general_levelClosure W _hpack R hR
  obtain ⟨T, hE, h⟩ := general_theorem_7_9_scheme W _hpack R hR Cl
  exact ⟨T, hE, fun μ hμ X p hpν hfin => (h μ hμ X p).1 hpν hfin⟩

end
end AEC
