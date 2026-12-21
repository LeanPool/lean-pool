/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part13DomHullEmbed
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part13DomOnto
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part13DomTransport

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: `U` is all-dominated over `X + b`.
- excerpt: aec.tex 4546 "The list b is product-independent by Claim 11.11. Take an all-dominated
  object over X + b and embed it into U over these data. Its image V contains in each vertex the
  old P-set and all the complementary coordinates with labels below that vertex. Relative
  closedness and the span identity imply P(V_t) = P(U_t) for every t. The no-proper-pair
  conclusion then gives V_t = U_t for every vertex. Thus V = U, proving the domination assertion."
- assembly: `infra_11_13_dom_hull_embed` (hull and embedding), `infra_11_13_dom_onto` (V = U),
  `infra_11_13_dom_transport` (all-domination carried to `U`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_13_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hhull : BoundedFreshHull K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      ComplementsAllDominated K S W Gd T' hT' := by
  obtain ⟨T1, hE1, hhe⟩ := infra_11_13_dom_hull_embed K S W hpack Gd T hTe hT hhull
  obtain ⟨θ, honto⟩ := infra_11_13_dom_onto K S W Gd hD hD0 hls0
  have hE : EligibleSubclass T (eligibleTail T1 θ) := hE1.tail θ
  have hE' : EligibleSubclass W.eligible (eligibleTail T1 θ) := EligibleSubclass.trans hE hTe
  refine ⟨eligibleTail T1 θ, hE, ⟨hE'.1, hE'.2.1⟩, ?_⟩
  intro μ hμ X U sf hsf f hfp hfa ι label active b hcard henum
  have hμe : μ ∈ W.eligible := hE'.1 hμ
  obtain ⟨Z, incl, hincl, c, emb, hAll, hemb, hcomp, hmap⟩ :=
    hhe μ hμ.1 hμe X U sf hsf f hfp hfa label active b hcard henum
  have hsurj := honto μ hμe hμ.2 X U Z sf hsf f hfp hfa label active b henum incl c emb hemb
    hcomp hmap
  exact infra_11_13_dom_transport incl hincl sf hsf emb hemb hcomp hsurj hcard c _ hmap hAll

end
end AEC
