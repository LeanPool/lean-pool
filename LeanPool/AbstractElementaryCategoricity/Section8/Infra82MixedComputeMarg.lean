/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.ReflectGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:81-82
- step: "The prescribed type of the mark in the second base is the free extension of its type in
  the first base" (3327), used in the mixed-level case (3329): the image of `M₁`'s mark in `N₁`
  along `f₁`, and its image in `N₂` along `f₂ ∘ α` read back along a base isomorphism
  `e : N₁.X ≅ N₂.X`, have the same type over `N₁.X`, position by position.
- note: any-scheme port of `infra_82_mark_transport_cross_single` (ComparisonSingle.lean); uses
  Definition 8.1 (aec.tex 3303 "The assignment commutes with isomorphisms, and, for every arrow
  X → X', including an arrow between eligible levels, p_X' is the free extension of p_X"):
  `infra_82_mark_positional_general` (positional form), `infra_82_mark_type_iso_general`
  (isomorphism invariance), and Galois transitivity at the common level of the `N`s
  (`infra_82_sgt_trans_amalg_general`, amalgamation from `infra_79s_amalgam_subclass`). Not a
  repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_compute_marg {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂) (α : MarkedArrow K S W P M₁ M₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ ≤ N₁.μ →
        ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
          (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
          (∀ v, Function.Bijective (e.onVertex v)) →
          SameGaloisType
            (⟨N₁.μ, N₁.hμ, N₁.Y, N₁.incl, N₁.incl_arrow, M₁.bIdx,
              fun k => N₁.b (f₁.markMap k)⟩ : TupleOver K S W N₁.hμ N₁.X)
            (⟨N₂.μ, N₂.hμ, N₂.Y, SystemArrow.comp e N₂.incl,
              W.comp e N₂.incl he N₂.incl_arrow, M₁.bIdx,
              fun k => N₂.b (f₂.markMap (α.markMap k))⟩ : TupleOver K S W N₁.hμ N₁.X)
            (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T1, hT1, hpos⟩ := infra_82_mark_positional_general W P hpack hTA R hR
  have hR1 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T2, hT2, hamal⟩ := infra_79s_amalgam_subclass W hpack T1 hR1
  refine ⟨T2, EligibleSubclass.trans hT2 hT1, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ α hMT hMeq hNT hNeq hle e he hbij
  have hM1 : M₁.μ ∈ T1 := hT2.1 hMT
  have hN1 : N₁.μ ∈ T1 := hT2.1 hNT
  have hN2 : N₂.μ ∈ T1 := hNeq ▸ hN1
  have hap : General.AmalgamationAt W N₁.hμ := hamal N₁.μ hNT N₁.hμ
  -- (1) the image of `M₁`'s mark in `N₁` is `N₁`'s mark, positionally (Definition 8.1)
  have P1 := infra_82_sgt_uncommon_general (hpos M₁ N₁ f₁ hM1 hN1 hle)
  -- (2) the base isomorphism `e` carries `N₁`'s mark type to `N₂`'s (commutes with isomorphisms)
  have P2 := SameGaloisType.swap_refl
    (infra_82_mark_type_iso_general hpack P hiso N₁ N₂ hNeq hap e he hbij)
  have H12 := infra_82_sgt_uncommon_general
    (infra_82_sgt_trans_amalg_general hpack hap rfl rfl hNeq.symm P1 P2)
  -- (3) the image of `M₁`'s mark in `N₂` along `f₂ ∘ α`, read back along `e`
  have P3 := SameGaloisType.swap_refl (SameGaloisType.symm
    (infra_82_sameGalois_restrict_general e he
      (hpos M₁ N₂ (infra82MarkedCompGeneral α f₂) hM1 hN2 (hNeq ▸ hle))))
  have H := infra_82_sgt_trans_amalg_general hpack hap rfl hNeq.symm hNeq.symm H12 P3
  have key : ∀ k : M₁.bIdx,
      ((M₁.realEq.trans ((P.arity M₁.hμ M₁.X).trans (P.arity N₂.hμ N₂.X).symm)).trans
          N₂.realEq.symm).symm
        ((N₁.realEq.trans (((P.arity N₁.hμ N₁.X).trans (P.arity N₂.hμ N₂.X).symm).trans
          N₂.realEq.symm))
          (((M₁.realEq.trans ((P.arity M₁.hμ M₁.X).trans (P.arity N₁.hμ N₁.X).symm)).trans
            N₁.realEq.symm) k)) = k := by
    intro k
    simp
  exact infra_82_sgt_collapse_general H (Equiv.refl _) (fun j => key j)

end
end AEC
