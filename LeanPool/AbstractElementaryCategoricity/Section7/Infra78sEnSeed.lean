/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEsPresent
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEsGalois
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed (X_0, Y_0 and the mark b)
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥
  X_0 containing a realization b of the free lift of p."
- note: piece of `infra_78s_engine` (input of `infra_78s_en_build`); general-scheme counterpart of
  SeedStage.lean. Interpretation: `p` is at `X`'s level (`p.ν = λ`, Section 7 preamble 2802 "All
  objects and extensions in a displayed type are at one eligible level"). Assembled (Dec 8) from
  `infra_78s_es_present` (the presentation arrow X → X_0, Definition 5.2(2)), Theorem 6.10
  existence across levels (`infra_610s_exist`, aec.tex 2710 "There is a specified actual type p_B
  over B, called its free lift, extending p") and `infra_78s_es_galois` (the realization has the
  type p over X). Interpretation (not a repair): "a realization b of the free lift of p" is the
  tied free lift (`General.IsTiedFreeMixed`) realized in Y_0 ≥ X_0, with tp(b/X) = p.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The seed.** At the levels of an eligible subclass, a level-`λ` `X` has a presentation arrow
`X → X_0` to a level-`κ` object and `X_0 ≤ Y_0` containing a realization `b` of the tied free lift
of `p`. -/
theorem infra_78s_en_seed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible)
        (X : W.Object μ hμ) (p : TupleOver K S W hμ X), #p.idx < μ → p.ν = μ →
        ∃ (X0 Y0 : W.Object κ hκ)
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0)),
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _) := by
  obtain ⟨Te, he, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨Tg, hg, Hg⟩ := infra_78s_es_galois W hW T5 hT5
  refine ⟨Te ∩ Tg, he.inter hg, ?_⟩
  rintro μ κ ⟨me, mg⟩ ⟨ke, kg⟩ hμκ hμ hκ X p hidx hpν
  -- "Extend X by a presentation arrow to a level-κ object X_0"
  obtain ⟨X0, ι0, hι0⟩ := infra_78s_es_present W hW hμ hκ hμκ.le X
  -- "choose Y_0 ≥ X_0 containing a realization b of the free lift of p" (Theorem 6.10)
  obtain ⟨qB, eB, hqν, hD, hT⟩ := Hex μ κ me ke hμ hκ hμκ.le ι0 hι0 p hpν hidx
  rcases qB with ⟨ν', hν', host, incl, hincl, idx, val⟩
  dsimp only at hqν eB hD hT
  subst hqν
  refine ⟨X0, host, ι0, hι0, incl, hincl, fun a => val (eB a), ?_, ?_⟩
  · -- the free lift extends p: the mark has the type p over X
    apply Hg μ ν' mg kg hμκ hμ p ((asTuple incl hincl (fun a => val (eB a))).restrict ι0 hι0)
      (Equiv.refl _) hpν rfl hidx
    intro β Z hβ
    refine infra_79s_dEq_transport (hD Z hβ) (Equiv.refl _) (fun _ => rfl) ?_
    rintro (k | x) <;> rfl
  · exact hT

end
end AEC
