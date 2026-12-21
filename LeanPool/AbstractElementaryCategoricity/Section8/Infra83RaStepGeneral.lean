/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.RemoveArity83
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEsStep


/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: the recursion along the lists.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The step** (proof of Lemma 8.3, aec.tex 3391): "At each step the whole new list, the
preceding list, and b satisfy the isolation conclusion already proved. The constructive primeness
argument of Proposition 7.5 realizes the new list over the previous assignment and X_H. Its
isolating fragment together with the preceding list is bounded; underlying saturation supplies the
realization. Isolation gives equality of the full types over X_H." Along nested bounded lists `c n`
each isolated relative to `b`, a realization `b'` of `tp(b/X)` in `N` extends to nested
matches `d n` with `tp(b, c n/X) = tp(b', d n/X)` (the recursion of `infra_75s_embed_same`; its
step `infra_75s_es_step` uses all-domination only for the new list).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): third piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_step_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y N : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N)) (hg : W.permitted (X := X) (Y := N) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ N)) (hb : #bIdx < μ)
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y)) (e : ∀ n, α n → α (n + 1))
    (hcard : ∀ n, #(α n) < μ) (hce : ∀ n i, c (n + 1) (e n i) = c n i)
    (hisoN : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := α n)
      (asTuple f hf (seqJoint b (c n))) (Equiv.refl _))
    (hGal : SameGaloisType (asTuple f hf b)
      (⟨μ, hμ, N, g, hg, bIdx, b'⟩ : TupleOver K S W hμ X) (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    ∃ d : ∀ n, α n → Occurrence K S (W.asSystem hμ N), (∀ n i, d (n + 1) (e n i) = d n i) ∧
      ∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : TupleOver K S W hμ X)
        (Equiv.refl _) (Equiv.refl _) :=
  infra_75s_es_recursion W hW hμ X Y N f hf g hg b b' hb c e hcard hce hisoN hGal

end
end AEC
