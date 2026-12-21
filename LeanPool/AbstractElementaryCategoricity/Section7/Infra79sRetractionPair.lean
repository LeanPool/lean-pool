/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRpFamily
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRpClosure

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:534-545
- step: Here is the closure construction. Start with level-ν sections containing the desired
  entries. From the current top of size ν, adjoin to the next base all its images under the ν
  selected maps; there are at most ν · ν = ν coordinates. Enlarge the next top to contain that base
  and the old top. Iterate countably many times and take unions.
- note: general-scheme version of `infra79RetractionPairStatement` (single-model).
- excerpt: Same-level chain closure and the common upper bound clause into A, U give the pair and
  (6).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.9, retraction pair (arbitrary scheme).** For `ν ≤ λ` sufficiently closed, a
level-`λ` pair `B ≤ U`, a map `ι : X → B` from a level-`ν` object and a bounded mark `bU` in `U`:
a level-`ν` pair `A' ≤ U'` with a commuting square into `B ≤ U`, `A' ⊇ ι[X]`, the mark in `U'`,
and `ν` permitted arrows `r_j : U → B` (Corollary 6.16), each fixing all but finitely many
indices on every `a ∈ B`, with `r_j[U'] ⊆ A'` (display (6)). -/
theorem infra_79s_retraction_pair {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (B U : W.Object l hl)
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (_hι : W.permitted (X := X) (Y := B) ι)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (_hf : W.permitted (X := B) (Y := U) f)
        {uIdx : Type u} (bU : uIdx → Occurrence K S (W.asSystem hl U)), #uIdx < ν →
      ∃ (A' U' : W.Object ν hν)
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
        (b' : uIdx → Occurrence K S (W.asSystem hν U'))
        (ιs : Type u) (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl B)),
        W.permitted (X := A') (Y := B) toA ∧ W.permitted (X := U') (Y := U) toU ∧
        W.permitted (X := A') (Y := U') incl' ∧ (∀ i, W.permitted (X := U) (Y := B) (r i)) ∧
        (∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v)) ∧
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) ∧
        (∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x) ∧
        #ιs = ν ∧
        (∀ a : Occurrence K S (W.asSystem hl B),
          Finite {i : ιs // (r i).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2}) ∧
        (∀ v i (x : ((W.asSystem hν U').obj v).carrier),
          ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_rp_family W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_rp_closure W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν l ⟨n1, n2⟩ ⟨l1, l2⟩ hν hl hνl X B U ι hι f hf uIdx bU hu
  obtain ⟨ιs, r, hr, hcard, hfin⟩ := H1 ν l n1 l1 hν hl hνl B U f hf
  obtain ⟨A', U', toA, toU, incl', b', h1', h2', h3', hc, hb, hX, hR⟩ :=
    H2 ν l n2 l2 hν hl hνl X B U ι hι f hf bU hu ιs r hr hcard
  exact ⟨A', U', toA, toU, incl', b', ιs, r, h1', h2', h3', hr, hc, hb, hX, hcard, hfin, hR⟩

end
end AEC
