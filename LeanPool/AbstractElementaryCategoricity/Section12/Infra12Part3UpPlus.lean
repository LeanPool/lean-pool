/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3PlusFamily
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:153-163
- step: (d) plus-child boundary extension: processing s ⊊ a by increasing cardinality, the
  induction hypothesis on the restriction to s ∪ {k} of the plus step and of the reference step
  lifts the boundary prescription onto the upper vertex; composing with the identification gives
  the minus boundary map; both extend b_η and the two test copies have equal reference images.
- excerpt: aec.tex 4714 "It remains to extend (14) to the children; merely choosing arbitrary
  isomorphisms of the new worlds would not suffice. First do this for the plus child. Process all
  proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the
  axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. ... The restriction has at most
  n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex.
  ... Compose it with the given minus-to-plus boundary identification to obtain the minus boundary
  map. Both extend b_η, and the two copies of the test have equal reference images."
- note: assembly proved (Dec 15) from `infra_12_3_plus_family` (the plus boundary map) composed
  with the given identification for the minus child (4714 "Compose it with the given minus-to-plus
  boundary identification to obtain the minus boundary map"). REPAIR OF STUB DECOMPOSITION (Dec 15,
  restated): the branch world C is asked to be uniform at µ (4702 "All these objects have level
  µ"), which the restriction and gluing of the steps need; `infra_12_3_up_tree`'s hypothesis and
  its use in `infra_12_3_act_upper` are restated to match. Originally a piece of
  `infra_12_3_act_upper` (split (a)–(h) of its file note).
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_plus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ {α β : Type u} {C : GeometricSystem K m L} {PC : C.IsPointed D}
        {f : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
        ∀ (ch : BranchChildren D SD Q μ β PC f),
        PlusBoundaryExt ch := by
  obtain ⟨T, hT, hfam⟩ := infra_12_3_plus_family K D hD hD0 hls0 hL hQ hup
  refine ⟨T, hT, fun μ hμ hlift α β C PC f hC ch => ?_⟩
  intro R R' PR PR' hR hR' r hr hrs b hb
  obtain ⟨bp, hbp, hbe⟩ := hfam μ hμ hlift PC (ch.P true) PR PR' hC (ch.uniform true) hR hR'
    (ch.inc true) (ch.inc_pointed true) (ch.inc_step true) r hr hrs b hb
  let bm : PrescribedBoundaryIso K (ch.child false) R' :=
    { onFace := fun s hs => (bp.onFace s hs).comp (ch.ident.onFace s hs)
      onFace_strong := fun s hs =>
        K.strong_trans _ _ (ch.ident.onFace_strong s hs) (bp.onFace_strong s hs)
      comm := fun s t hs ht hst => by
        ext x
        change bp.onFace t ht (ch.ident.onFace t ht ((ch.child false).le hst x)) =
          R'.le hst (bp.onFace s hs (ch.ident.onFace s hs x))
        rw [show ch.ident.onFace t ht ((ch.child false).le hst x) =
          (ch.child true).le hst (ch.ident.onFace s hs x) from
          DFunLike.congr_fun (ch.ident.comm s t hs ht hst) x]
        exact DFunLike.congr_fun (bp.comm s t hs ht hst) _ }
  refine ⟨fun c => match c with | false => bm | true => bp, fun c => ?_, fun c s hs x => ?_,
    fun j => ?_⟩
  · cases c
    · intro s hs a
      change bp.onFace s hs (ch.ident.onFace s hs ((ch.P false).copy s a)) = _
      rw [ch.ident_pointed]
      exact hbp s hs a
    · exact hbp
  · cases c
    · change bp.onFace s hs (ch.ident.onFace s hs ((ch.inc false).onVertex s x)) = _
      rw [ch.ident_inc]
      exact hbe s hs x
    · exact hbe s hs x
  · change bp.onFace _ _ (ch.ident.onFace _ _ (ch.test false j)) = bp.onFace _ _ (ch.test true j)
    rw [ch.ident_test]

end
end AEC
