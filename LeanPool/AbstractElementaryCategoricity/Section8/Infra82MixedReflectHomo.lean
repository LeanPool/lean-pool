/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
Small-level homogeneity extends this match to an isomorphism of the small bases.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_reflect_homo {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ : MarkedPair K S W P),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ →
        ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X))
          (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
          #γ < M₁.μ →
          W.DiagramEq (X := M₁.X) (Y := M₂.X) Z Wcopy →
          ∃ e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X),
            W.permitted (X := M₁.X) (Y := M₂.X) e ∧
            (∀ v, Function.Bijective (e.onVertex v)) ∧
            ∀ j, e.mapOcc (Z j) = Wcopy j := by
  refine ⟨0, ?_⟩
  intro M₁ M₂ _hMR _hθ hMeq γ Z Wcopy hγ hD
  -- The two small bases have the same cardinal. Proof irrelevance identifies the
  -- eligibility proofs, so same-level homogeneity applies to the matched lists.
  obtain ⟨μ1, hμ1, X1, Y1, incl1, hincl1, bIdx1, bb1, rEq1, hreal1, hdom1⟩ := M₁
  obtain ⟨μ2, hμ2, X2, Y2, incl2, hincl2, bIdx2, bb2, rEq2, hreal2, hdom2⟩ := M₂
  have hμμ : μ1 = μ2 := hMeq
  subst hμμ
  have hp : hμ1 = hμ2 := proof_irrel _ _
  subst hp
  obtain ⟨e, heIso, hmap⟩ := (W.diagram_iso X1 X2 Z Wcopy hγ).mp hD
  refine ⟨e, W.structural_iso X1 X2 e heIso, W.isStructIso_bijective X1 X2 e heIso, ?_⟩
  intro j
  simpa [SystemArrow.mapOcc] using (hmap j).symm

end
end AEC
