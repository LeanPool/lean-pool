/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEsLists
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEsStep

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the recursive copy construction into a level-μ target
- excerpt: aec.tex 2900 "Choose increasing bounded lists c_n, n < ω, exhausting Y; include b, the
  prescribed initial data, and exhaustions of every vertex by smaller strong submodels. Suppose the
  image of c_n has already been chosen with the correct full type over X. Let Z_{n+1} ⊆ X isolate
  tp(b, c_{n+1}/X). The old image and the source list have the same diagram over Z_{n+1}.
  Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative isolation makes its
  full type over X correct. Taking the union gives a map on all of Y fixing X ... The
  strong-submodel exhaustions and the map criterion in the working package show that this map is an
  arrow."
- note: piece of `general_proposition_7_5_scheme_embed`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 7.5 (1) at one level.** At closed levels of the tail, an object `Y`
all-dominated over `X + b` embeds over `X` into every level-`μ` extension `N` of `X` containing a
realization `b'` of the type of `b`, sending `b` to `b'`.

Interpretation (aec.tex 2888, clause 1): "If an extension N of X contains a tuple b' of the same
type over X" -- the hypothesis is stated directly as `tp(b/X) = tp(b'/X)`, with no intermediate
type `p`; the reduction from a type `p` at level `μ` is done (by transitivity at the closed level
`μ`) in `general_proposition_7_5_scheme_embed`. -/
theorem infra_75s_embed_same {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ) {bIdx : Type u}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f)
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)), #bIdx < μ →
        AllDominated f hf bIdx b →
        ∀ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : bIdx → Occurrence K S (W.asSystem hμ N)),
          SameGaloisType (asTuple f hf b) (⟨μ, hμ, N, g, hg, bIdx, b'⟩ : TupleOver K S W hμ X)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
            W.permitted (X := Y) (Y := N) h ∧
            SystemArrow.comp f h = g ∧
            ∀ i, h.mapOcc (b i) = b' i := by
  classical
  obtain ⟨T1, h1, HL⟩ := infra_75s_es_lists W hW T5 hT5
  obtain ⟨T2, h2, HS⟩ := infra_75s_es_step W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X Y bIdx f hf b hb hAll N g hg b' hGal
  obtain ⟨α, c, e, hcard, hmono, hcov, hclose⟩ := HL μ m1 hμ X Y f hf
  -- the recursion (`infra_75s_es_recursion`), each new list isolated by all-domination
  obtain ⟨d, hcompat, hd⟩ := infra_75s_es_recursion W hW hμ X Y N f hf g hg b b' hb c e hcard hmono
    (fun n => hAll (α n) (c n) (hcard n)) hGal
  obtain ⟨h, hh, hcomp, -, hbm⟩ :=
    hclose N g hg b b' d hcompat hd
  exact ⟨h, hh, hcomp, hbm⟩

end
end AEC
