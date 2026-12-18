/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
# Hole tip `infra_82_mixed_preserve_match`

English (Lemma 8.2 proof): "Matched small approximation lists can be matched in
the two large bases by underlying homogeneity."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_preserve_match {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            ∀ {γ : Type u}
              (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
              IsIsolatingFragment
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
              ∃ e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X),
                W.permitted (X := N₁.X) (Y := N₂.X) e ∧
                (∀ v, Function.Bijective (e.onVertex v)) ∧
                ∀ j, e.mapOcc (f₁.onX.mapOcc (Z j)) =
                  f₂.onX.mapOcc (α.onX.mapOcc (Z j)) := by
  classical
  refine ⟨0, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ _hMR _hθ hMeq _hNR _hθN hNeq hlt ι t₁ _t₂ _hι σ α hασ _hαt γ Z hZ
  have hγ : #γ < M₁.μ := hZ.1
  have hγM₂ : #γ < M₂.μ := hMeq ▸ hγ
  have hγN : #γ < N₁.μ := hγ.trans hlt
  have hγN₂ : #γ < N₂.μ := hNeq ▸ hγN
  have d1 := W.diagram_preserved M₁.X N₁.X f₁.onX f₁.onX_arrow Z hγ hγN
  have d2 := W.diagram_preserved M₁.X M₂.X α.onX α.onX_arrow Z hγ hγM₂
  have d3 := W.diagram_preserved M₂.X N₂.X f₂.onX f₂.onX_arrow
    (fun j => α.onX.mapOcc (Z j)) hγM₂ hγN₂
  have d12 := W.diagram_trans N₁.X M₁.X M₂.X _ _ _
    (W.diagram_symm M₁.X N₁.X _ _ d1) d2
  have d := W.diagram_trans N₁.X M₂.X N₂.X _ _ _
    d12 d3
  -- The two large bases have the same cardinal. Proof irrelevance identifies the
  -- eligibility proofs, so same-level homogeneity applies.
  obtain ⟨μ1, hμ1, X1, Y1, incl1, hincl1, bIdx1, bb1, rEq1, hreal1, hdom1⟩ := N₁
  obtain ⟨μ2, hμ2, X2, Y2, incl2, hincl2, bIdx2, bb2, rEq2, hreal2, hdom2⟩ := N₂
  have hμμ : μ1 = μ2 := hNeq
  subst hμμ
  have hp : hμ1 = hμ2 := proof_irrel _ _
  subst hp
  have hcard : #γ < μ1 := hγN
  obtain ⟨e, heIso, hmap⟩ :=
    (W.diagram_iso X1 X2 (fun j => f₁.onX.mapOcc (Z j))
      (fun j => f₂.onX.mapOcc (α.onX.mapOcc (Z j))) hcard).mp d
  refine ⟨e, W.structural_iso X1 X2 e heIso, W.isStructIso_bijective X1 X2 e heIso, ?_⟩
  intro j
  simpa [SystemArrow.mapOcc] using (hmap j).symm

end
end AEC
