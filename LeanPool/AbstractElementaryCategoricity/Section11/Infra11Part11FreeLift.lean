/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlIndep
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlSomeOfIndep

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:685-690
- step: Let a realize the free lift in an extension Y of V.
- excerpt: Proof. Let a realize the free lift in an extension Y of V. If a is not fresh, finite
  character gives a finite tuple $ c ⊆ P (V_{s}) $ with a ∈ cl $ c ∪ D_{s} $ (Y).
- note: assembly (Dec 15), REPAIR OF STUB DECOMPOSITION: split into infra_11_11_fl_indep (finite
  character, comparison tuples, transport, rank: fl_finite_char, fl_approx, fl_iso_closure,
  fl_rank) and infra_11_11_fl_some_of_indep (Lemma 11.4). Conclusion is Definition 11.8 as stated
  (INTERPRETATION Dec 15, see FreeLiftFresh).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_free_lift (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T, FreeLiftFresh K S W Gd T hT := by
  -- assembly (REPAIR OF STUB DECOMPOSITION, Dec 15): the coordinate of the free lift is
  -- independent over cl(P(V_s) ∪ D_s(Y)) (infra_11_11_fl_indep, aec.tex 4650-4656), hence fresh
  -- for some extension of the pieces (infra_11_11_fl_some_of_indep, aec.tex 4608, Lemma 11.4).
  obtain ⟨T, hTe, hT, hind⟩ := infra_11_11_fl_indep K S W Gd hpack hD hls0 hT5
  refine ⟨T, hTe, hT, ?_⟩
  intro μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hvt, hx, hncl⟩ :=
    hind μ hμ X V f hf p q e ep s hs geoXV geoXP geoVQ hpν hqν h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨hvt, infra_11_11_fl_some_of_indep K hD hls0 (Gd.P V) (Gd.P q.host) geoVQ h3 s hs _ hx hncl⟩

end
end AEC
