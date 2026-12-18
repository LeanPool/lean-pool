/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftFree

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded type over A has a tied-free lift to B
- excerpt: aec.tex 2920 "Lift q_{A'} freely to B."
- note: piece of `infra_79s_mixed_76`; proved from `infra_79s_lift_free`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Existence of tied-free lifts across levels: a type over `A` with fewer than `ν` coordinates has
  a tied-free lift along `f : A → B`. -/
theorem infra_79s_m76_free_lift {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : TupleOver K S W hν A),
        qA.ν = ν → #qA.idx < ν →
        ∃ (qB : TupleOver K S W hl B) (e : qA.idx ≃ qB.idx),
          qB.ν = l ∧ SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f qA qB e := by
  obtain ⟨T, hT, H⟩ := infra_79s_lift_free W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν l hνT hlT hν hl hνl A B f hf qA hqA hlen
  obtain ⟨Y, g, hg, bq, hgal, htied⟩ := H ν l hνT hlT hν hl hνl f hf qA hqA hlen
  exact ⟨asTuple g hg bq, Equiv.refl _, rfl, hgal, htied⟩

end
end AEC
