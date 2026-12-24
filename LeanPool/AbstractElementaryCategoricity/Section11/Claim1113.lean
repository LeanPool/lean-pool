/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111

/-!
# Claim 11.13 — the two clauses, in the scheme `G_L`

aec.tex 4544: "Claim 11.13 (Primeness over bounded complementary pieces). If X → U has a bounded
list b enumerating all its complementary pieces, then U is all-dominated over X + b. It embeds
over X into any extension realizing a prescribed matching of these coordinates."

The claim sits in Theorem 11.9's proof, after "Refine the levels using Proposition 11.7" (4482);
it is stated for the scheme `G_L` (`GLSchemeData`), with objects read as pointed geometric systems
through the scheme's own faces, as Claim 11.11 is. The embedding is an arrow of the scheme (an
arrow of `G_L` in the sense of Definition 11.1, 4338), not a piece-preserving map.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (S : SystemShape.{u})
  (W : WorkingScheme K S) {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}
  (Gd : GLSchemeData W D n L)

/-- First clause: `U` is all-dominated over `X + b` when `b` enumerates the complementary pieces
of `X → U` (aec.tex 4544 "then U is all-dominated over X + b"). -/
abbrev ComplementsAllDominated (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X U : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsf : W.permitted (X := X) (Y := U) sf)
    (f : GeometricArrow K (Gd.G X) (Gd.G U)),
    f.IsPointed (Gd.P X) (Gd.P U) → SchemeFacesAgree f sf (Gd.F X) (Gd.F U) →
    ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
      (b : ∀ i, ((Gd.G U).vertex (label i)).carrier),
      #ι < μ → EnumeratesComplements f label active b →
      AllDominated sf hsf ι (fun i =>
        (Gd.F U).toOccurrence (⟨label i, active i, b i⟩ : Coordinate (Gd.G U)))

/-- Second clause: `U` embeds over `X` into any extension realizing a prescribed (jointly fresh)
matching of `b` (aec.tex 4544 "It embeds over X into any extension realizing a prescribed matching
of these coordinates"). -/
abbrev ComplementsEmbed (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X U : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (_hsf : W.permitted (X := X) (Y := U) sf)
    (f : GeometricArrow K (Gd.G X) (Gd.G U)),
    f.IsPointed (Gd.P X) (Gd.P U) → SchemeFacesAgree f sf (Gd.F X) (Gd.F U) →
    ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
      (b : ∀ i, ((Gd.G U).vertex (label i)).carrier),
      #ι < μ → EnumeratesComplements f label active b →
      ∀ (Y : W.Object μ (Tail.mem hT hμ))
        (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (_hsg : W.permitted (X := X) (Y := Y) sg)
        (g : GeometricArrow K (Gd.G X) (Gd.G Y))
        (c : ∀ i, ((Gd.G Y).vertex (label i)).carrier),
        g.IsPointed (Gd.P X) (Gd.P Y) → SchemeFacesAgree g sg (Gd.F X) (Gd.F Y) →
        JointlyFreshIndexed g label active c →
        ∃ sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y),
          W.permitted (X := U) (Y := Y) sh ∧ SystemArrow.comp sf sh = sg ∧
          ∀ i, sh.mapOcc ((Gd.F U).toOccurrence (⟨label i, active i, b i⟩ : Coordinate (Gd.G U)))
            = (Gd.F Y).toOccurrence (⟨label i, active i, c i⟩ : Coordinate (Gd.G Y))

variable {K S W Gd}

theorem BoundedFreshHull.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : BoundedFreshHull K S W Gd T hT) : BoundedFreshHull K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem ComplementsAllDominated.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : ComplementsAllDominated K S W Gd T hT) : ComplementsAllDominated K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

theorem ComplementsEmbed.mono {T T' : Set Cardinal.{u}} {hT : Tail W.eligible T}
    {hT' : Tail W.eligible T'} (hsub : T' ⊆ T)
    (h : ComplementsEmbed K S W Gd T hT) : ComplementsEmbed K S W Gd T' hT' :=
  fun μ hμ => h μ (hsub hμ)

end
end AEC
