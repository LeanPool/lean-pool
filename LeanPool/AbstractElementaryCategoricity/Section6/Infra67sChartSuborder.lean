/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sStripEmbed

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, chart of `N`
  and a presentation suborder
- step: for `ν < µ` eligible and a permitted `i : A → N` from a level-`ν` object into a level-`µ`
  object, there are a well-ordered chart `N ≅ G(µ)`, a suborder `S ⊆ µ` of size `ν`, and a
  permitted `a : A → G(S)` with `i ≫ θ = a ≫ G(S ↪ µ)`
- excerpt: eventual.pdf p.30 (after Definition 5.2) "The mixed downward assertion in the second
  condition usually needs no separate construction. In a chart for the large object, choose finite
  supports for the requested occurrences. Their union has size at most ν; enlarge it to a suborder
  of size ν and use the presentation arrow. If an already given small object is also to be
  included, put supports for all its occurrences into the request and use coherence."
- note: Interpretation (proof route of Corollary 6.7, eventual.pdf p.43 "Perform the compact
  placement in a chart of N"), not a repair: the chart of `N` is a well-ordered presentation
  (Definition 5.2(2) "Every object at a level is isomorphic to a well-ordered presentation"; all
  level objects are isomorphic by the empty-diagram clause); the image of `A` is put into a
  presentation suborder exactly as in the quoted construction, and coherence
  (`General.factorImage`) makes `A → G(S)` an arrow. This is the scheme form of the single-model
  route of `exists_strong_embedding_into_larger` (`exists_suborder_cover`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Chart of `N` with a presentation suborder holding `A` (`infra_67s_chart_suborder`).** -/
theorem infra_67s_chart_suborder {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (_hW : IsWorkingPackage W) {fs : W.template.FiniteSupport}
    (G : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    {ν μ : Cardinal.{u}} (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible) (hνμ : ν < μ)
    (A : W.Object ν hν) (N : W.Object μ hμ)
    (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N))
    (hi : W.permitted (X := A) (Y := N) i) :
    ∃ (Sₒ : Type u) (_ : LinearOrder Sₒ) (_ : Nonempty Sₒ) (_ : WellFoundedLT Sₒ)
      (hS : #Sₒ = ν) (s : Sₒ ↪o lvlOrder μ)
      (θ : SystemArrow K S (W.asSystem hμ N)
        (W.asSystem hμ (G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))))
      (sarr : SystemArrow K S (W.asSystem hν (G.pres hν Sₒ hS))
        (W.asSystem hμ (G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))))
      (a : SystemArrow K S (W.asSystem hν A) (W.asSystem hν (G.pres hν Sₒ hS))),
      W.IsStructIso (X := N) (Y := G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))
          θ ∧
        W.permitted (X := G.pres hν Sₒ hS)
          (Y := G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ))) sarr ∧
        (∀ v x, sarr.onVertex v (G.e hν Sₒ hS v x) =
          G.e hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)) v
            ((W.template.onOrder s).onVertex v x)) ∧
        W.permitted (X := A) (Y := G.pres hν Sₒ hS) a ∧
        i.comp θ = a.comp sarr := by
  classical
  have hμinf := W.eligible_infinite μ hμ
  have hνinf := W.eligible_infinite ν hν
  have hJ : #(lvlOrder μ) = μ := mk_lvlOrder hμinf
  let P := G.pres hμ (lvlOrder μ) hJ
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  -- "In a chart for the large object": all level-`µ` objects are isomorphic
  obtain ⟨θ, hθ, -⟩ := (W.diagram_iso N P _ _ h0).1 (W.diagram_empty N P)
  -- "choose finite supports for the requested occurrences"
  choose t ht using fun o : Occurrence K S (W.asSystem hν A) =>
    G.exists_termRep hμ (lvlOrder μ) hJ (θ.mapOcc (i.mapOcc o))
  have hT : #(tupleSupport t) ≤ ν :=
    (mk_tupleSupport_le (General.cardOcc A) t).trans (max_le hνinf le_rfl)
  -- "Their union has size at most ν; enlarge it to a suborder of size ν"
  obtain ⟨S₁, hS₁⟩ := le_mk_iff_exists_set.mp (hνμ.le.trans_eq hJ.symm)
  let Sset : Set (lvlOrder μ) := tupleSupport t ∪ S₁
  have hSc : #Sset = ν := by
    refine le_antisymm ((mk_union_le _ _).trans ?_)
      (hS₁.symm.trans_le (mk_le_mk_of_subset Set.subset_union_right))
    have h := add_le_add hT hS₁.le
    rwa [add_eq_self hνinf] at h
  have hne : Nonempty ↥Sset :=
    mk_ne_zero_iff.mp (by rw [hSc]; exact (aleph0_pos.trans_le hνinf).ne')
  let s : ↥Sset ↪o lvlOrder μ := OrderEmbedding.subtype (· ∈ Sset)
  -- "and use the presentation arrow"
  obtain ⟨sarr, hsarr, hsv⟩ := G.arrow hν hμ ↥Sset (lvlOrder μ) s hSc hJ
  have hr : ∀ o, ∃ b, (i.comp θ).mapOcc o = sarr.mapOcc b := by
    intro o
    have hsub : termSupport (t o) ⊆ Sset := fun x hx =>
      Or.inl (termSupport_subset_tupleSupport t o hx)
    refine ⟨G.occ hν ↥Sset hSc ((t o).restrict Sset hsub), ?_⟩
    refine Eq.trans (ht o).symm ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    change G.e hμ (lvlOrder μ) hJ _ (fs.realize _ (General.sigTerm (t o))) =
      sarr.onVertex _ (G.e hν ↥Sset hSc _ (fs.realize _ (General.sigTerm ((t o).restrict Sset
        hsub))))
    rw [hsv, fs.realize_map]
    rfl
  -- "use coherence"
  obtain ⟨a, ha, hac⟩ := General.factorImage (i.comp θ) sarr
    (W.comp _ _ hi (W.structural_iso _ _ θ hθ)) hsarr hr
  exact ⟨↥Sset, inferInstance, hne, inferInstance, hSc, s, θ, sarr, a, hθ, hsarr, hsv, ha, hac.symm⟩

end
end AEC
