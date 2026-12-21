/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhScheme
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhImage

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:764-766
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition
  7.5.
  Call its image U."
- The all-dominated object over `X + d` is the hull of Theorem 7.9 / Proposition 7.5 for the scheme
  `G_L` (4482 "All the one-dimensional calculus and dominated-hull results are then available for
  G_L"); its image is a subextension `X → U → Y` of `G_L` (glue of `infra_11_12_fh_scheme` and
  `infra_11_12_fh_image`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The hull step of Claim 11.12: an all-dominated object over `X + d` embedded into `Y`. -/
theorem infra_11_12_finite_hull (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullEmbeds K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hsch⟩ := infra_11_12_fh_scheme K S W hpack Gd hD hls0 T hTe hT
  obtain ⟨T3, hE3, hT3, himg⟩ := infra_11_12_fh_image K S W hpack Gd hD hls0 T2
    (EligibleSubclass.trans hE2 hTe) hT2
  refine ⟨T3, EligibleSubclass.trans hE3 hE2, hT3, ?_⟩
  intro μ hμ X Y sf hsf f hfa ι d hd
  obtain ⟨Z, sz, hsz, sk, hsk, b, hcomp, hdom, hb⟩ := hsch μ (hE3.1 hμ) X Y sf hsf d hd
  exact himg μ hμ X Z Y sf hsf sz hsz sk hsk f hfa hcomp d b hd hdom hb

end
end AEC
