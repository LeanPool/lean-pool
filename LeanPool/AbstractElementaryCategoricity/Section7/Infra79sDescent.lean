/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sMixed76

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:556-573
- step: This argument applies separately to every bounded d ⊆ U'; it makes no assumption that d
  lies in one stage of the countable construction. Thus U' is all-dominated over A' + b.
- note: general-scheme version of `infra_79_descent` (single-model). Ingredients: Lemma 6.17
  (`general_lemma_6_17`, proved for arbitrary schemes) and the mixed-level Lemma 7.6
  (aec.tex 2802: "The second assertion also holds when A is at a smaller eligible level than B").
- excerpt: Downward transfer gives isolation of tp(b, d/A') relative to b. ... Thus U' is
  all-dominated over A' + b.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.9, descent (arbitrary scheme).** Level-`λ` pair `A ≤ U`, level-`ν` pair
`A' ≤ U'` (`ν ≤ λ` sufficiently closed) with a commuting square and `ν` approximate retractions
`r_j : U → A` that almost fix `A` and send `U'` into `A'`. If every `tp(bU, c/A)` with `|c| < ν`
is isolated relative to `bU` (the image of a bounded `b'` in `U'`), then `U'` is all-dominated
over `A' + b'`. -/
theorem infra_79s_descent {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (A U : W.Object l hl) (A' U' : W.Object ν hν)
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl A))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
        (_htoA : W.permitted (X := A') (Y := A) toA)
        (_htoU : W.permitted (X := U') (Y := U) toU)
        (hincl : W.permitted (X := A) (Y := U) incl)
        (hincl' : W.permitted (X := A') (Y := U') incl'),
        (∀ v, (incl.onVertex v).comp (toA.onVertex v) =
          (toU.onVertex v).comp (incl'.onVertex v)) →
      ∀ {ιs : Type u} (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
        #ιs = ν → (∀ i, W.permitted (X := U) (Y := A) (r i)) →
        (∀ a : Occurrence K S (W.asSystem hl A),
          Finite {i : ιs // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
        (∀ v i (x : ((W.asSystem hν U').obj v).carrier),
          ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) →
      ∀ {uIdx : Type u} (b' : uIdx → Occurrence K S (W.asSystem hν U'))
        (bU : uIdx → Occurrence K S (W.asSystem hl U)), #uIdx < ν →
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) →
        (∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hl U)), #J < ν →
          IsRelativelyIsolated (uIdx := uIdx) (cIdx := J)
            (asTuple incl hincl (seqJoint bU c)) (Equiv.refl (uIdx ⊕ J))) →
        AllDominated incl' hincl' uIdx b' := by
  classical
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨T6, h6, h76⟩ := infra_79s_mixed_76 W hW T5 hT5
  have hS : EligibleSubclass T5 (testingClosed C Order.succ) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hT5.2.2 _⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P T5 hT5.2.1 hT5.2.2 Order.succ κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨_, hS.inter h6, ?_⟩
  intro ν l hνT hlT hν hl hνl A U A' U' toA toU incl incl' htoA htoU hincl hincl' hsq ιs r
    hcard hr halmost himg uIdx b' bU hb hbU hiso cIdx c hc
  have hν0 : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  let d : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hν U') := seqJoint b' c
  have hd : #(uIdx ⊕ cIdx) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hν0 hb hc
  -- Lemma 6.17: the actual type of `d` over `A` is the tied free lift of its type over `A'`.
  have hT := general_lemma_6_17_at hW C hνT.1 A U A' U' toA toU incl incl' hνl htoA htoU
    hincl hincl' hsq r hcard hr halmost himg d hd
  have hGal : SameGaloisType (asTuple incl' hincl' d)
      ((asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩)).restrict
        toA htoA) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨l, hl, U, toU, SystemArrow.refl _, htoU,
      W.structural_iso U U _ (W.isStructIso_refl U), ?_, ?_⟩
    · intro v
      simp only [SystemArrow.refl, TupleOver.restrict, SystemArrow.comp]
      exact (hsq v).symm
    · intro i
      rfl
  let c' : cIdx → Occurrence K S (W.asSystem hl U) :=
    fun j => ⟨(c j).1, toU.onVertex (c j).1 (c j).2⟩
  have hfun : (fun j => (⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩ :
      Occurrence K S (W.asSystem hl U))) = seqJoint bU c' := by
    funext j
    rcases j with k | j
    · exact (hbU k).symm
    · rfl
  have hI := hiso c' hc
  rw [← hfun] at hI
  -- Downward transfer (mixed Lemma 7.6).
  exact h76 ν l hνT.2 hlT.2 hν hl hνl toA htoA (asTuple incl' hincl' d)
    (asTuple incl hincl _) (Equiv.refl _) (Equiv.refl _) rfl rfl hd hGal hT hI

end
end AEC
