/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1113
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part13EnumFresh
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralTheorem79Scheme

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), second clause
- step: `U` embeds over `X` into any extension realizing a prescribed matching of `b`.
- excerpt: aec.tex 4548 "A prescribed matching of b into another extension gives the same whole
  type over X, by Claim 11.11. Primeness of the all-dominated object therefore gives the desired
  arrow fixing X and realizing that matching."
- reading: the whole type is Claim 11.11's bounded clause (both lists jointly fresh with the same
  labels); primeness is Theorem 7.9's embedding of an all-dominated realization, applied to `U`,
  all-dominated by the first clause.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_13_embed (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hhull : BoundedFreshHull K S W Gd T hT) (hdom : ComplementsAllDominated K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      ComplementsEmbed K S W Gd T' hT' := by
  obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
  obtain ⟨T79, hE, h79⟩ := general_theorem_7_9_scheme W hpack T hTe Cl
  have hE' : EligibleSubclass W.eligible T79 := EligibleSubclass.trans hE hTe
  refine ⟨T79, hE, ⟨hE'.1, hE'.2.1⟩, ?_⟩
  intro μ hμ X U sf hsf f hfp hfa ι label active b hcard henum Y sg hsg g c hgp hga hjf
  have hjf0 := infra_11_13_enum_fresh f label active b henum
  have hgal := (hhull μ (hE.1 hμ) X U Y sf hsf sg hsg f g label active b c hcard hfp hgp hfa hga
    hjf0 hjf).1
  have hAll := hdom μ (hE.1 hμ) X U sf hsf f hfp hfa label active b hcard henum
  obtain ⟨sh, hsh, hcomp, hmap⟩ := (h79 μ hμ X (asTuple sf hsf _)).2.2 rfl hcard U sf hsf _ hAll
    (SameGaloisType.refl _) μ _ Y sg hsg _ le_rfl hgal
  exact ⟨sh, hsh, hcomp, hmap⟩

end
end AEC
