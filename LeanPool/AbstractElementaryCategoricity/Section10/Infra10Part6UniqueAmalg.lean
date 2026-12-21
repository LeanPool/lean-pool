/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBTesting
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBRestrict

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $
  p^{B} $ over B.
- note: model-level form of the uniqueness clause (aec.tex 4066, 4070): two nonalgebraic
  realizations of p₀ over B in extensions at B's level are identified in a strong amalgam over B.
  Extensions at B's level per aec.tex 2802 ('A type over an object at a smaller eligible level is
  computed in a section of that level'); no amalgamation above closed levels is assumed (aec.tex
  457).
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $
  p^{B} $ over B; it is its free lift.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 10.6, uniqueness of `p^B`, model form** (aec.tex 4066 "For a pointed model B at
  such
a level, p₀ has a unique nonalgebraic extension p^B over B"; 4070 "The bounded testing theorem gives
equality over B"). Restated Dec 8 (interpretation, not a repair of the English proof): the two
extensions `N1`, `N2` are at the level of `B` (aec.tex 2802 "All objects and extensions in a
displayed
type are at one eligible level, unless a change of level is stated"); for hosts of arbitrary size
the amalgam would be amalgamation above closed levels, which the paper never assumes (aec.tex 457
"No amalgamation ... hypothesis is assumed"). The base satisfies `C.RealizesDiagram`, as in
the paper's fixed-diagram domain. Strong maps retain this diagram, so `B`, `N1`, `N2` are
copy-isomorphic to objects (`IsPointedScheme`), and `infra_10_6_pB_testing` identifies the two
tuples. -/
theorem infra_10_6_unique_amalg (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∀ (B : PointedModel K D), C.RealizesDiagram B →
      (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
      ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
        (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
        (a2 : N2.carrier),
        K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
        K.Strong g1 → K.Strong g2 →
        D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
        (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
        ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
          (h2 : Language.Embedding K.τ N2.carrier N.carrier),
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x) := by
  classical
  intro B hBD ⟨μ, hμ, hBc⟩ N1 N2 g1 g2 a1 a2 hN1 hN2 hc1 hc2 hg1 hg2 hr1 hr2 hn1 hn2
  have hPS0 := hPS
  obtain ⟨hcl, hperm, honto, hdg⟩ := hPS
  have hBm : K.Mem B.M := K.strong_mem_dom g1 hg1
  -- `B` is copy-isomorphic to an object at its level
  obtain ⟨X, eX, heX⟩ := (honto μ hμ B hBm hBc).mp hBD
  have hXm : K.Mem ((W.asSystem hμ X).obj PUnit.unit) := (W.asSystem hμ X).inK PUnit.unit
  have heXs : K.Strong eX.symm.toEmbedding := strong_of_equiv K eX.symm hXm
  have heXc : ∀ a, eX.symm (C.copy X a) = B.copy a := fun a => by
    rw [← heX a, FirstOrder.Language.Equiv.symm_apply_apply]
  -- each extension, with the carried copy, is an object at the same level, reached by an arrow
  have mk : ∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (a : N.carrier),
      K.Mem N → Model.card N = Model.card B.M → K.Strong g → D.realizes N (g.comp B.copy) a →
      (∀ b, g b ≠ a) →
      ∃ (Y : W.Object μ hμ) (e : N.carrier ≃[K.τ] ((W.asSystem hμ Y).obj PUnit.unit).carrier)
        (F : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y)),
        W.permitted (X := X) (Y := Y) F ∧ K.Strong e.toEmbedding ∧
        (∀ x, F.onVertex PUnit.unit (eX x) = e (g x)) ∧
        (∀ x, F.onVertex PUnit.unit x ≠ e a) ∧
        D.realizes ((W.asSystem hμ Y).obj PUnit.unit) ((F.onVertex PUnit.unit).comp (C.copy X))
          (e a) := by
    intro N g a hN hc hg hr hn
    let PN : PointedModel K D :=
      { M := N
        copy := g.comp B.copy
        copy_strong := K.strong_trans _ _ B.copy_strong hg
        hasDiagram := D.Delta_strong B.M N B.copy g hBm hN hg B.hasDiagram }
    obtain ⟨Y, e, he⟩ := (honto μ hμ PN hN (hc.trans hBc)).mp (hBD.map g hg (fun _ => rfl))
    have hes : K.Strong e.toEmbedding := strong_of_equiv K e hN
    let F : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y) :=
      ⟨fun _ => e.toEmbedding.comp (g.comp eX.symm.toEmbedding),
        fun _ => K.strong_trans _ _ (K.strong_trans _ _ heXs hg) hes, fun hs => hs.elim⟩
    have hF : W.permitted (X := X) (Y := Y) F := by
      refine (hperm _ _ hμ hμ X Y F).mpr fun a' => ?_
      change e (g (eX.symm (C.copy X a'))) = C.copy Y a'
      rw [heXc]; exact he a'
    have hYm : K.Mem ((W.asSystem hμ Y).obj PUnit.unit) := (W.asSystem hμ Y).inK PUnit.unit
    refine ⟨Y, e, F, hF, hes, fun x => ?_, fun x hx => ?_, ?_⟩
    · change e (g (eX.symm (eX x))) = e (g x)
      rw [FirstOrder.Language.Equiv.symm_apply_apply]
    · have hx' : e (g (eX.symm x)) = e a := hx
      exact hn _ (e.injective hx')
    · have hcE : (F.onVertex PUnit.unit).comp (C.copy X) = e.toEmbedding.comp (g.comp B.copy) := by
        ext a'; change e (g (eX.symm (C.copy X a'))) = e (g (B.copy a')); rw [heXc]
      rw [hcE]
      exact (D.realizes_strong hD (g.comp B.copy) e.toEmbedding hN hYm
        (K.strong_trans _ _ B.copy_strong hg) hes a).mpr hr
  obtain ⟨Y1, e1, F1, hF1, he1, hFx1, hn1', hr1'⟩ := mk N1 g1 a1 hN1 hc1 hg1 hr1 hn1
  obtain ⟨Y2, e2, F2, hF2, he2, hFx2, hn2', hr2'⟩ := mk N2 g2 a2 hN2 hc2 hg2 hr2 hn2
  let q1 : TupleOver K oneVertexShape.{u} W hμ X :=
    ⟨μ, hμ, Y1, F1, hF1, PUnit.{u + 1}, fun _ => ⟨PUnit.unit, e1 a1⟩⟩
  let q2 : TupleOver K oneVertexShape.{u} W hμ X :=
    ⟨μ, hμ, Y2, F2, hF2, PUnit.{u + 1}, fun _ => ⟨PUnit.unit, e2 a2⟩⟩
  have hsz : (singleModelDataOfCategorical K).g aleph0 + ls K < D.lam0 :=
    Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
  have hq1 : q1.NonAlg := fun _ x => hn1' x
  have hq2 : q2.NonAlg := fun _ x => hn2' x
  have hx1 : q1.ExtendsP0 D C := fun _ => hr1'
  have hx2 : q2.ExtendsP0 D C := fun _ => hr2'
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hpts⟩ :=
    infra_10_6_pB_testing K D hD hD0 W hW hlev hne C hPS0 μ hμ X q1 q2 (Equiv.refl _) ⟨Equiv.refl _⟩
      rfl rfl hq1 hq2 hx1 hx2
      (fun β hβ Z i => infra_10_6_pB_restrict K D hD hD0 hD0.closedLevel.ls_lt.le W hlev C μ hμ X
        q1 q2
        (Equiv.refl _) hq1 hq2 hx1 hx2 β (hβ.trans_lt hsz) Z i)
  refine ⟨(W.asSystem hρ top).obj PUnit.unit, (f1.onVertex PUnit.unit).comp e1.toEmbedding,
    (f2.onVertex PUnit.unit).comp e2.toEmbedding, (W.asSystem hρ top).inK PUnit.unit,
    K.strong_trans _ _ he1 (f1.onVertex_strong _),
      K.strong_trans _ _ he2 (f2.onVertex_strong _), ?_, ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.mp (hpts PUnit.unit)).2
  · intro x
    have h := congrArg (fun g => g (eX x)) (hcomm PUnit.unit)
    change f1.onVertex PUnit.unit (e1 (g1 x)) = f2.onVertex PUnit.unit (e2 (g2 x))
    rw [← hFx1, ← hFx2]; exact h

end
end AEC
