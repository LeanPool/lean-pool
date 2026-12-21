/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82ExistsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82IsoExtendGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectGeneral

/-!
# Hole tip `infra_82_remaining`

The five clauses of Lemma 8.2, on one tail. Each clause is a closure refinement of an
eligible subclass, and a subclass of an eligible subclass stays eligible, so the
clauses restrict to the last refinement.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_82_assemble`. -/
theorem infra_82_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v)) ∧
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        ∀ (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          ((∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
              (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
              ∀ i, arr.onY.mapOcc (t i) = t' i) ↔
            ((∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
                t' i = N.incl.mapOcc (e.mapOcc x)) ∧
              SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _)))) ∧
      (∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i)))) ∧
      (∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)))) := by
  obtain ⟨T0, hE0, hPoint⟩ := infra_82_pointed_eligible W P hpack harr hiso hcompIso hElig
  obtain ⟨T1, hE1, hExists⟩ := infra_82_exists_eligible W P hpack harr hiso T0 hE0
  have h01 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hE1 hE0
  obtain ⟨T2, hE2, hIso⟩ :=
    infra_82_iso_extend_eligible W P hpack harr hiso hcompIso hElig T1 h01
  have h02 : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hE2 h01
  obtain ⟨T3, hE3, hOrb⟩ := infra_82_orbit_same_level_general W P hpack harr hiso hTA hcompIso
    hElig T2 h02
  have h03 : EligibleSubclass W.eligible T3 := EligibleSubclass.trans hE3 h02
  obtain ⟨T4, hE4, hPres⟩ :=
    infra_82_mixed_preserve_general W P hpack harr hiso hTA hcompIso hElig T3 h03
  have h04 : EligibleSubclass W.eligible T4 := EligibleSubclass.trans hE4 h03
  obtain ⟨T5, hE5, hRefl⟩ := infra_82_mixed_reflect_general W P hpack harr hiso hTA hcompIso
    hElig T4 h04
  have hE : EligibleSubclass W.eligible T5 := EligibleSubclass.trans hE5 h04
  refine ⟨T5, ⟨hE.1, hE.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ X
    have hμ1 : μ ∈ T1 := hE2.1 (hE3.1 (hE4.1 (hE5.1 hμ)))
    exact hExists μ hμ1 X
  · intro M N e hM hN hbij he
    have hM2 : M.μ ∈ T2 := hE3.1 (hE4.1 (hE5.1 hM))
    have hN2 : N.μ ∈ T2 := hE3.1 (hE4.1 (hE5.1 hN))
    exact hIso M N e hM2 hN2 hbij he
  · intro M N e hM hN hbij he σ ι t t' hι
    have hM0 : M.μ ∈ T0 := hE1.1 (hE2.1 (hE3.1 (hE4.1 (hE5.1 hM))))
    have hN0 : N.μ ∈ T0 := hE1.1 (hE2.1 (hE3.1 (hE4.1 (hE5.1 hN))))
    exact hPoint M N e hM0 hN0 hbij he σ t t' hι
  · intro M N f hM hEq ι t₁ t₂ hι horb
    have hM3 : M.μ ∈ T3 := hE4.1 (hE5.1 hM)
    exact hOrb M N f hM3 hEq t₁ t₂ hι horb
  · intro M₁ M₂ N₁ N₂ f₁ f₂ hM hEq hN hEqN hlt ι t₁ t₂ hι σ
    have hM4 : M₁.μ ∈ T4 := hE5.1 hM
    have hN4 : N₁.μ ∈ T4 := hE5.1 hN
    exact ⟨fun h => hPres M₁ M₂ N₁ N₂ f₁ f₂ hM4 hEq hN4 hEqN hlt t₁ t₂ hι σ h,
      fun h => hRefl M₁ M₂ N₁ N₂ f₁ f₂ hM hEq hN hEqN hlt t₁ t₂ hι σ h⟩

end
end AEC
