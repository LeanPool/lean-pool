/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbProduct
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbDominated
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbContra
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FiniteChain

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:764-767
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition
  7.5.
  Call its image U. Suppose one complementary piece of U is infinite. ... Therefore every
  complementary piece of U is finite."
- `X → U → Y`, a finite tuple `d` in `U` with `U` all-dominated over `X + d`: every complementary
  piece of `U` is finite. An infinite piece gives a jointly fresh `ω`-sequence
  (`infra_11_12_finite_chain`); some `a_k` and `d` have product over `X` (`infra_11_12_fb_product`);
  domination makes `tp(a_k/U)` free from `X` (`infra_11_12_fb_dominated`); Claim 11.11 forbids it
  (`infra_11_12_fb_contra`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Every complementary piece of an all-dominated hull of a finite tuple is finite. -/
theorem infra_11_12_finite_bound (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hfresh : FreeLiftFresh K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteComplementBound K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hprod⟩ := infra_11_12_fb_product K S W hpack Gd hD hls0 T hTe hT
  have hE2' : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hE2 hTe
  obtain ⟨T3, hE3, hT3, hfree⟩ :=
    infra_11_12_fb_dominated K S W hpack Gd hD hls0 T2 hE2' hT2 hprod
  refine ⟨T3, EligibleSubclass.trans hE3 hE2, hT3, ?_⟩
  intro μ hμ X U Y sf hsf sg hsg sh hsh f g h extra hfa hsub ι _ dU hdom s hs
  by_contra hinf
  have hκ : ℵ₀ ≤ #(↥(extra s hs)) := not_lt.mp hinf
  obtain ⟨a, ha, hfr⟩ := infra_11_12_finite_chain g extra hsub.2.2.2.2.2 s hs hκ
  have hset : FreshSequenceSetting K S W Gd sf sg hsg sh f g h extra dU s hs a :=
    ⟨hfa, hsub, inferInstance, hdom, ha, hfr⟩
  obtain ⟨k, hk⟩ := hfree μ hμ X U Y sf sg hsg sh f g h extra dU s hs a hset
  exact infra_11_12_fb_contra K S W Gd T hT hfresh μ (hE2.1 (hE3.1 hμ)) X U Y sf sg hsg sh f g h
    extra dU s hs a hset k hk

end
end AEC
