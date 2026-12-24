/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftIsolate
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRetractionPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sDescent
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdentify
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRename
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralProposition7Part5SchemeEmbed

/-!
# Theorem 7.9 for an arbitrary working scheme

Paper (aec.tex 3217): "Theorem 7.9. At sufficiently closed eligible levels, every finite-tuple
type p = tp(b/X) has an all-dominated realization: there is Y ≥ X all-dominated over X + b
realizing p. More generally this holds for a bounded marginal satisfying Definition 7.7. An
all-dominated realization embeds over X, b into any actual ambient containing a realization of
that type, with the mixed-level conventions of Proposition 7.5."

Section 7 is stated for an arbitrary working scheme (aec.tex 2802: "Throughout this section, C is
a working scheme in the sense of Definition 5.2"). `general_theorem_7_9` is the Path-A packaging
(`oneVertexShape`, `W = Cl.P.scheme`). This file states the theorem for every shape and working
scheme, with "sufficiently closed" read as an eligible subclass of the Convention 5.3 class `T5`
(aec.tex 2132: "The intersection with the bound-closure class is still closed under strictly
increasing countable suprema").

Interpretation, not a repair: in the existence clauses the type `p` is hosted at the level `μ` of
`X` (`p.ν = μ`): aec.tex 3008 "p = tp(b/X) ... there is Y ≥ X all-dominated over X + b realizing
p", read with 2802 "All objects and extensions in a displayed type are at one eligible level,
unless a change of level is stated".

The proof follows aec.tex 3008–3026 step by step:
* `infra_79s_lift_isolate`: lift to a much larger `λ` and apply Proposition 7.8 with `θ = ν`;
* `infra_79s_retraction_pair`: Corollary 6.16 retractions and the closure construction (6);
* `infra_79s_descent`: Lemma 6.17 and downward transfer of isolation (Lemma 7.6);
* `infra_79s_identify`: retained anchors and bounded diagram homogeneity, `A' ≃ X`;
* `infra_79s_rename`: transport of all-domination along `A' ≃ X`;
* `general_proposition_7_5_scheme_embed`: the embedding clause (Proposition 7.5 (1)).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The existence clauses of Theorem 7.9 on an arbitrary working scheme, assembled from the
lift-and-isolate, retraction-pair, descent, identification and transport steps. -/
theorem general_theorem_7_9_scheme_exists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, ∃ hE : EligibleSubclass T5 T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ ((EligibleSubclass.trans hE hT5).1 hμ))
        (p : TupleOver K S W ((EligibleSubclass.trans hE hT5).1 hμ) X), p.ν = μ →
        (Finite p.idx ∨ (#p.idx < μ ∧ General.SatisfiesContinuityTied Cl p)) →
        ∃ (Y : W.Object μ ((EligibleSubclass.trans hE hT5).1 hμ))
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K S (W.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) := by
  obtain ⟨T1, h1, hLift⟩ := infra_79s_lift_isolate W hW T5 hT5 Cl
  obtain ⟨T2, h2, hPair⟩ := infra_79s_retraction_pair W hW T5 hT5
  obtain ⟨T3, h3, hDesc⟩ := infra_79s_descent W hW T5 hT5
  obtain ⟨T4, h4, hIdent⟩ := infra_79s_identify W hW T5 hT5
  have hE : EligibleSubclass T5 (T1 ∩ T2 ∩ T3 ∩ T4) :=
    ((h1.inter h2).inter h3).inter h4
  refine ⟨_, hE, fun μ hμ X p hpν hcase => ?_⟩
  have hμe : μ ∈ W.eligible := (EligibleSubclass.trans hE hT5).1 hμ
  have hbd : #p.idx < μ := by
    rcases hcase with hfin | ⟨hlt, -⟩
    · exact (lt_aleph0_of_finite p.idx).trans_le (W.eligible_infinite μ hμe)
    · exact hlt
  obtain ⟨l, hμl', hl⟩ := hE.2.1 (max (Order.succ μ) p.ν)
  have hμl : μ < l :=
    (Order.lt_succ_of_not_isMax (not_isMax μ)).trans_le ((le_max_left _ _).trans hμl')
  have hpl : p.ν ≤ l := (le_max_right _ _).trans hμl'
  have hle : (T1 ∩ T2 ∩ T3 ∩ T4) ⊆ T5 := hE.1
  have hle' : l ∈ W.eligible := hT5.1 (hE.1 hl)
  obtain ⟨⟨⟨hμ1, hμ2⟩, hμ3⟩, hμ4⟩ := hμ
  obtain ⟨⟨⟨hl1, hl2⟩, hl3⟩, hl4⟩ := hl
  obtain ⟨B, U, ι, hι, f, hf, bU, hseed, hT, hiso⟩ :=
    hLift μ l hμ1 hl1 hμe hle' hμl X p hcase hpν
  obtain ⟨A', U', toA, toU, incl', b', ιs, r, htoA, htoU, hincl', hr, hsq, hbU, hX, hcard,
    halmost, himg⟩ := hPair μ l hμ2 hl2 hμe hle' hμl.le X B U ι hι f hf bU hbd
  have hdom := hDesc μ l hμ3 hl3 hμe hle' hμl.le B U A' U' toA toU f incl' htoA htoU hf hincl'
    hsq r hcard hr halmost himg b' bU hbd hbU (fun c hc => hiso c hc.le)
  obtain ⟨φ, hφ, hgal⟩ := hIdent μ l hμ4 hl4 hμe hle' hμl.le X p hbd hpν ι hι f hf bU hseed hT
    toA toU incl' htoA htoU hincl' hsq b' hbU hX
  exact ⟨U', _, _, b', infra_79s_rename φ hφ incl' hincl' b' hdom, hgal⟩

/-- **Theorem 7.9 (arbitrary working scheme).** At the levels of an eligible subclass `T` of
the Convention 5.3 class `T5`: every finite-tuple type, and every bounded marginal satisfying
Definition 7.7, has a same-level all-dominated realization; and every bounded all-dominated
realization embeds over `X, b` into any extension of `X` at an eligible `ν ≥ μ` containing a
realization of that type (Proposition 7.5 (1)). -/
theorem general_theorem_7_9_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, ∃ hE : EligibleSubclass T5 T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ ((EligibleSubclass.trans hE hT5).1 hμ))
        (p : TupleOver K S W ((EligibleSubclass.trans hE hT5).1 hμ) X),
        (p.ν = μ → Finite p.idx →
          ∃ (Y : W.Object μ ((EligibleSubclass.trans hE hT5).1 hμ))
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
            (hf : W.permitted (X := X) (Y := Y) f)
            (b : p.idx → Occurrence K S (W.asSystem _ Y)),
            AllDominated f hf p.idx b ∧
            SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx)) ∧
        -- "More generally this holds for a bounded marginal satisfying Definition 7.7."
        (p.ν = μ → #p.idx < μ → General.SatisfiesContinuityTied Cl p →
          ∃ (Y : W.Object μ ((EligibleSubclass.trans hE hT5).1 hμ))
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
            (hf : W.permitted (X := X) (Y := Y) f)
            (b : p.idx → Occurrence K S (W.asSystem _ Y)),
            AllDominated f hf p.idx b ∧
            SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx)) ∧
        -- "An all-dominated realization embeds over X, b into any actual ambient containing a
        -- realization of that type, with the mixed-level conventions of Proposition 7.5."
        (p.ν = μ → #p.idx < μ →
          ∀ (Y : W.Object μ ((EligibleSubclass.trans hE hT5).1 hμ))
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
            (hf : W.permitted (X := X) (Y := Y) f)
            (b : p.idx → Occurrence K S (W.asSystem _ Y)),
            AllDominated f hf p.idx b →
            SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) →
            ∀ ν (hν : ν ∈ W.eligible) (N : W.Object ν hν)
              (g : SystemArrow K S (W.asSystem _ X) (W.asSystem hν N))
              (hg : W.permitted (X := X) (Y := N) g)
              (b' : p.idx → Occurrence K S (W.asSystem hν N)),
              μ ≤ ν →
              SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ :
                TupleOver K S W ((EligibleSubclass.trans hE hT5).1 hμ) X)
                (Equiv.refl p.idx) (Equiv.refl p.idx) →
              ∃ h : SystemArrow K S (W.asSystem _ Y) (W.asSystem hν N),
                W.permitted (X := Y) (Y := N) h ∧
                SystemArrow.comp f h = g ∧
                ∀ i, h.mapOcc (b i) = b' i) := by
  obtain ⟨T1, h1, hEx⟩ := general_theorem_7_9_scheme_exists W hW T5 hT5 Cl
  obtain ⟨T2, h2, hEmb⟩ := general_proposition_7_5_scheme_embed W hW T5 hT5
  have hE : EligibleSubclass T5 (T1 ∩ T2) := h1.inter h2
  refine ⟨_, hE, fun μ hμ X p => ⟨fun hpν hfin => ?_, fun hpν hlt hp => ?_, fun hpν hlt => ?_⟩⟩
  · exact hEx μ hμ.1 X p hpν (Or.inl hfin)
  · exact hEx μ hμ.1 X p hpν (Or.inr ⟨hlt, hp⟩)
  · intro Y f hf b hAll hgal ν hν N g hg b' hμν hN
    exact hEmb μ hμ.2 _ X Y p f hf b hpν hlt hAll hgal ν hν N g hg b' hμν hN

end
end AEC
