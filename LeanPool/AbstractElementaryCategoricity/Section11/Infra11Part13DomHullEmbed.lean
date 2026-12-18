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
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: an all-dominated object over `X + b` embeds into `U` over these data.
- excerpt: aec.tex 4546 "The list b is product-independent by Claim 11.11. Take an all-dominated
  object over X + b and embed it into U over these data."
- reading: Claim 11.11's bounded clause gives the all-dominated hull of the jointly fresh list
  `b`; the embedding is Theorem 7.9's primeness ("An all-dominated realization embeds over X, b
  into any actual ambient containing a realization of that type") at its levels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_13_dom_hull_embed (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hhull : BoundedFreshHull K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧
      ∀ μ, μ ∈ T' → ∀ (hμ : μ ∈ W.eligible) (X U : W.Object μ hμ)
        (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
        (_hsf : W.permitted (X := X) (Y := U) sf)
        (f : GeometricArrow K (Gd.G X) (Gd.G U)),
        f.IsPointed (Gd.P X) (Gd.P U) → SchemeFacesAgree f sf (Gd.F X) (Gd.F U) →
        ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
          (b : ∀ i, ((Gd.G U).vertex (label i)).carrier),
          #ι < μ → EnumeratesComplements f label active b →
          ∃ (Z : W.Object μ hμ) (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
            (hincl : W.permitted (X := X) (Y := Z) incl)
            (c : ι → Occurrence K S (W.asSystem _ Z))
            (emb : SystemArrow K S (W.asSystem _ Z) (W.asSystem _ U)),
            AllDominated incl hincl ι c ∧ W.permitted (X := Z) (Y := U) emb ∧
            SystemArrow.comp incl emb = sf ∧
            ∀ i, emb.mapOcc (c i) =
              (Gd.F U).toOccurrence (⟨label i, active i, b i⟩ : Coordinate (Gd.G U)) := by
  obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
  obtain ⟨T79, hE, h79⟩ := general_theorem_7_9_scheme W hpack T hTe Cl
  refine ⟨T79, hE, ?_⟩
  intro μ hμ hμe X U sf hsf f hfp hfa ι label active b hcard henum
  have hjf0 := infra_11_13_enum_fresh f label active b henum
  obtain ⟨-, Z, incl, hincl, c, hAll, hgal⟩ :=
    hhull μ (hE.1 hμ) X U U sf hsf sf hsf f f label active b b hcard hfp hfp hfa hfa hjf0 hjf0
  obtain ⟨emb, hemb, hcomp, hmap⟩ := (h79 μ hμ X (asTuple incl hincl c)).2.2 rfl hcard Z incl
    hincl c
    hAll (SameGaloisType.refl _) μ _ U sf hsf _ le_rfl hgal.symm
  exact ⟨Z, incl, hincl, c, emb, hAll, hemb, hcomp, hmap⟩

end
end AEC
