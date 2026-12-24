/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
It transports the first small approximation list into the second large base.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_reflect_transport {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (_f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y)), #ι < M₁.μ →
          ∀ (β : MarkedArrow K S W P N₁ N₂),
            ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
              IsIsolatingFragment
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
              W.DiagramEq (X := N₁.X) (Y := N₂.X)
                (fun j => f₁.onX.mapOcc (Z j))
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) := by
  refine ⟨0, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ _hMR _hθ _hMeq _hNR _hθN hNeq hlt ι _t₁ _hι β γ Z hZ
  have hγ : #γ < M₁.μ := hZ.1
  have hγN : #γ < N₁.μ := hγ.trans hlt
  have hγN₂ : #γ < N₂.μ := hNeq ▸ hγN
  have hD := W.diagram_preserved N₁.X N₂.X β.onX β.onX_arrow
    (fun j => f₁.onX.mapOcc (Z j)) hγN hγN₂
  simpa [SystemArrow.mapOcc] using hD

end
end AEC
