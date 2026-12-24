/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82FiniteRealization

/-!
# Lemma 8.2, existence

Existence is the finite clause of Theorem 7.9, fed to the proved reduction
`infra_82_exists_general_of_finite_realization`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_exists_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  obtain ⟨T, hE, hfinite⟩ := infra_82_finite_realization W P hpack harr hiso R hR
  have hTW : EligibleSubclass W.eligible T := EligibleSubclass.trans hE hR
  have hT : Tail W.eligible T := ⟨hTW.1, hTW.2.1⟩
  refine ⟨T, hE, fun μ hμ X => ?_⟩
  let hel := Tail.mem hT hμ
  have hfin : Finite (P.assign hel X).idx := Finite.of_equiv _ (P.arity hel X).symm
  obtain ⟨Y, f, hf, b, hAll, htype⟩ := hfinite μ hμ X (P.assign hel X) (P.assign_level hel X) hfin
  let e := SystemArrow.refl (W.asSystem hel X)
  have he : W.permitted X X e := W.structural_iso X X e (W.isStructIso_refl X)
  exact ⟨⟨μ, hel, X, Y, f, hf, _, b, Equiv.refl _, htype.symm, hAll⟩,
    rfl, e, he, fun _ => Function.bijective_id⟩

theorem infra_82_exists_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  obtain ⟨T, hE, h⟩ := infra_82_exists_eligible W P hpack harr hiso _ hElig
  have hTW : EligibleSubclass W.eligible T := EligibleSubclass.trans hE hElig
  exact ⟨T, ⟨hTW.1, hTW.2.1⟩, h⟩

end
end AEC
