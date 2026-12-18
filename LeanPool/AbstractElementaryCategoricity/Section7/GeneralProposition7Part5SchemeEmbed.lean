/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEmbedSection
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEmbedDown
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEmbedSame
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:207-213
- step: Its embedding into an actual ambient is Proposition 7.5.
- note: cited by Theorem 7.9 (aec.tex 3217: "An all-dominated realization embeds over X, b into
  any actual ambient containing a realization of that type, with the mixed-level conventions of
  Proposition 7.5"). The proved `general_proposition_7_5` is the Path-A (single-model, ordinary,
  same-level) packaging; this is the clause for an arbitrary working scheme. Proof (aec.tex 2900):
  "Choose increasing bounded lists c_n, n < ω, exhausting Y ... Saturation in N extends this
  bounded match ... Relative isolation makes its full type over X correct. Taking the union gives a
  map on all of Y fixing X ... The strong-submodel exhaustions and the map criterion in the working
  package show that this map is an arrow."
- excerpt: If an extension N of X contains a tuple b' of the same type over X, there is an arrow Y
  → N over X sending b to b'. The target may be at a larger eligible level.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 7.5 (1), arbitrary scheme.** At a sufficiently closed level `μ`, if `Y` is
all-dominated over `X + b` with `b` realizing a bounded `p`, then for every extension `N` of `X`
at an eligible `ν ≥ μ` containing a realization `b'` of `p`, there is a permitted arrow
`Y → N` over `X` sending `b` to `b'`.

Interpretation: `p.ν = μ` -- aec.tex 3008 "every finite-tuple type p = tp(b/X)" with 2802 "All
objects and extensions in a displayed type are at one eligible level, unless a change of level is
stated"; 2888 states clause 1 directly as "a tuple b' of the same type over X". -/
theorem general_proposition_7_5_scheme_embed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (p : TupleOver K S W hμ X)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f)
        (b : p.idx → Occurrence K S (W.asSystem hμ Y)), p.ν = μ → #p.idx < μ →
        AllDominated f hf p.idx b →
        SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) →
        ∀ ν (hν : ν ∈ W.eligible) (N : W.Object ν hν)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : p.idx → Occurrence K S (W.asSystem hν N)),
          μ ≤ ν →
          SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ : TupleOver K S W hμ X)
            (Equiv.refl p.idx) (Equiv.refl p.idx) →
          ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hν N),
            W.permitted (X := Y) (Y := N) h ∧
            SystemArrow.comp f h = g ∧
            ∀ i, h.mapOcc (b i) = b' i := by
  obtain ⟨T1, h1, Hsec⟩ := infra_75s_embed_section W hW T5 hT5
  obtain ⟨T2, h2, Hsame⟩ := infra_75s_embed_same W hW T5 hT5
  obtain ⟨T3, h3, Htr⟩ := infra_79s_galois_trans W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨m1, m2⟩, m3⟩ hμ X Y p f hf b hpν hb hAll hGal ν hν N g hg b' hμν hGal'
  obtain ⟨N0, k, g0, b0, hk, hg0, hgk, hb0⟩ := Hsec μ m1 hμ hν hμν X N g hg b' hb
  have hd := infra_75s_embed_down p g hg k g0 hk hg0 hgk b' b0 hb0 hGal'
  -- "a tuple b' of the same type over X": tp(b/X) = p = tp(b0/X), transitivity at level μ.
  have hbb := Htr μ μ m3 m3 hμ hμ le_rfl X (asTuple f hf b) p
    (⟨μ, hμ, N0, g0, hg0, p.idx, b0⟩ : TupleOver K S W hμ X)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) hpν le_rfl le_rfl hb hGal.symm hd
  obtain ⟨h0, hh0, hc0, hm0⟩ := Hsame μ m2 hμ X Y f hf b hb hAll N0 g0 hg0 b0 hbb
  refine ⟨SystemArrow.comp h0 k, W.comp h0 k hh0 hk, ?_, fun i => ?_⟩
  · rw [← hgk, ← hc0]
    rfl
  · rw [← hb0 i, ← hm0 i]
    rfl

end
end AEC
