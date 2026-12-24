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
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82Remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`Lemma82StepsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.2): assemble clauses (1)–(5) of the pair isomorphism test from
the English proof-step tips. The remaining hole must obtain a common suitable tail
and package the five conjuncts; arbitrary unbounded tails need not intersect. -/
theorem infra_82_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
  have := infra_82_exists_general W P hpack harr hiso hElig
  have := infra_82_pointed_general W P hpack harr hiso hcompIso hElig
  have := infra_82_iso_extend_general W P hpack harr hiso hcompIso hElig
  have := infra_82_orbit_same_level_general W P hpack harr hiso hTA hcompIso hElig _ hElig
  have := infra_82_mixed_preserve_general W P hpack harr hiso hTA hcompIso hElig _ hElig
  have := infra_82_mixed_reflect_general W P hpack harr hiso hTA hcompIso hElig _ hElig
  have hclosure := infra_82_closure_bounds W P hpack harr hiso
  exact infra_82_remaining W P hpack harr hiso hTA hcompIso hElig

end
end AEC
