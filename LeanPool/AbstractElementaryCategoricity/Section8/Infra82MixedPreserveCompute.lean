/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveComputeType

/-!
# Hole tip `infra_82_mixed_preserve_compute`

English (Lemma 8.2 proof): "Those lists compute the transported types."

The Galois identification is a separate tip. REPAIR OF STUB DECOMPOSITION (not of the paper):
returns an eligible subclass of `R` instead of a threshold, as
`infra_82_mixed_preserve_compute_type`. A point of the image list that already
lies on the base inclusion is matched by that identification, because the two amalgam
maps commute with the inclusions and are injective.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem mapOcc_injective {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (g : SystemArrow K S X Y)
    {a b : Occurrence K S X} (h : g.mapOcc a = g.mapOcc b) : a = b := by
  obtain ⟨v, x⟩ := a
  obtain ⟨w, y⟩ := b
  have hvw : v = w := congrArg Sigma.fst h
  subst hvw
  have hxy := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk v) ((g.onVertex v).injective hxy)

theorem infra_82_mixed_preserve_compute {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            AEC.General.IsTiedFreeMixed f₁.onX
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (asTuple N₁.incl N₁.incl_arrow
                (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) →
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) →
            ∀ {γ : Type u}
              (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
              IsIsolatingFragment
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
              ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
                (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
                (∀ v, Function.Bijective (e.onVertex v)) →
                (∀ j, e.mapOcc (f₁.onX.mapOcc (Z j)) =
                  f₂.onX.mapOcc (α.onX.mapOcc (Z j))) →
                SameGaloisType
                  (asTuple N₁.incl N₁.incl_arrow
                    (Sum.elim (fun i => f₁.onY.mapOcc (t₁ i)) N₁.b))
                  (markedJointOver N₁ N₂ e he
                    (f₁.markMap.symm.trans (σ.trans f₂.markMap))
                    (fun i => f₂.onY.mapOcc (t₂ i)))
                  (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl (ι ⊕ N₁.bIdx)) ∧
                ∀ i (x : Occurrence K S (W.asSystem N₁.hμ N₁.X)),
                  f₁.onY.mapOcc (t₁ i) = N₁.incl.mapOcc x →
                    f₂.onY.mapOcc (t₂ i) = N₂.incl.mapOcc (e.mapOcc x) := by
  obtain ⟨T, hT, htype⟩ :=
    infra_82_mixed_preserve_compute_type W P hpack harr hiso hTA R hR
  refine ⟨T, hT, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMR hMeq hNR hNeq hlt ι t₁ t₂ hι σ α hασ hαt
    hFree1 hFree2 γ Z hZ e he hbij hmatch
  let τ : N₁.bIdx ≃ N₂.bIdx := f₁.markMap.symm.trans (σ.trans f₂.markMap)
  let left := asTuple N₁.incl N₁.incl_arrow
    (Sum.elim (fun i => f₁.onY.mapOcc (t₁ i)) N₁.b)
  let right := markedJointOver N₁ N₂ e he τ (fun i => f₂.onY.mapOcc (t₂ i))
  have hsgt : SameGaloisType left right (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl _) :=
    htype M₁ M₂ N₁ N₂ f₁ f₂ hMR hMeq hNR hNeq hlt t₁ t₂ hι σ α hασ hαt
      hFree1 hFree2 Z hZ e he hbij hmatch
  refine ⟨hsgt, ?_⟩
  intro i x hx
  obtain ⟨ρ, hρ, top, g1, g2, -, -, hc, hv⟩ := hsgt
  have hident := hv (Sum.inl i)
  change g1.mapOcc (left.val (Sum.inl i)) = g2.mapOcc (right.val (Sum.inl i)) at hident
  have hL : left.val (Sum.inl i) = f₁.onY.mapOcc (t₁ i) := rfl
  have hR : right.val (Sum.inl i) = f₂.onY.mapOcc (t₂ i) := rfl
  rw [hL, hR, hx] at hident
  have hpush := DFunLike.congr_fun (hc x.1) x.2
  change (g1.onVertex x.1) ((N₁.incl.onVertex x.1) x.2) =
    (g2.onVertex x.1) ((N₂.incl.onVertex x.1) ((e.onVertex x.1) x.2)) at hpush
  have hcomm : g1.mapOcc (N₁.incl.mapOcc x) = g2.mapOcc (N₂.incl.mapOcc (e.mapOcc x)) :=
    congrArg (fun z : ((W.asSystem hρ top).obj x.1).carrier =>
      (⟨x.1, z⟩ : Occurrence K S (W.asSystem hρ top))) hpush
  exact mapOcc_injective g2 (hident.symm.trans hcomm)

end
end AEC
