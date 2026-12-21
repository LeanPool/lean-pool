/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Results
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Remaining

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-112
- step: the minimal type of Proposition 10.2, whose realizations do not depend on the section:
  strong maps over M₀ preserve and reflect them, and each is witnessed in a strong section of size
  λ₀.
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a
  third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings
  into that section preserve their types over $ M_{0}.$ ... Strong embeddings over $ M_{0}$
  preserve and reflect both membership in P and finite independence."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): `proposition_10_2` hides how `realizes` was built
  (`infra_10_2_transport`: a size-λ₀ strong section carrying a type equal to p₀). The product
  clauses need that realization is preserved and reflected by strong maps, which is false for
  arbitrary `MinimalData` (its `realizes` field is unconstrained), so the data of Proposition 10.2
  is rebuilt here with that property. Proof route: run the construction of `infra_10_2_remaining`
  and prove invariance for `infra_10_2_transport`'s `realizes`: forward by composing the section
  with the strong map; backward by an LS section of M and coherence (aec.tex 3963).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_data (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, ℵ₀ ≤ D.lam0 ∧ D.LamClosed ∧ D.RealizesStrong ∧
      D.RealizesLocal := by
  obtain ⟨lam0, hlam, hcl, M0, hM, hcard⟩ := infra_10_2_base K
  obtain ⟨realizes, hnon, hex, huniq, hinv, hloc⟩ := infra_10_2_type K hcl hM hcard
  obtain ⟨productCopies, hsing, hempty⟩ := infra_10_2_product K realizes
  obtain ⟨Delta, hDelta, hDeltaS, hDeltaR⟩ := infra_10_2_delta K M0 hM
  exact ⟨
    { lam0 := lam0
      M0 := M0
      inM0 := hM
      card_eq := hcard
      realizes := realizes
      productCopies := productCopies
      nonalgebraic := hnon
      singleton := hsing
      empty := hempty
      exists_ext := hex
      unique_ext := huniq
      Delta := Delta
      Delta_base := hDelta
      Delta_strong := hDeltaS
      Delta_reflect := hDeltaR },
    hlam, hcl, hinv, hloc⟩

end
end AEC
