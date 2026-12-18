/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StDefs
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StTestingLevel

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: Their diagrams on Z are consequently equal. The bounded testing theorem gives equality over
  B.
- note: uniqueness clause of Proposition 10.6 (aec.tex 4070), last step: two singletons over the
  pointed base whose joint diagrams with every test Z ⊆ B of the uniform comparison size
  g(ℵ₀)+LS(K) (< λ₀) agree have the same type over B.
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $
  p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the
  permitted mixed arrows. Naming further bounded data of a fixed diagram within the base does not
  change type computation over the whole base.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_6_pB_testing (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (_hW : IsWorkingPackage W)
    (_hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
      (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
      Nonempty (q₁.idx ≃ PUnit.{u + 1}) → q₁.ν = μ → q₂.ν = μ →
      q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
      (∀ (β : Type u), #β ≤ (singleModelDataOfCategorical K).g aleph0 + ls K →
        ∀ (Z : β → ((W.asSystem hμ B).obj PUnit.unit).carrier) (i : q₁.idx),
          JointAgree (singleModelDataOfCategorical K).D D.lam0
            (fun _ : Fin 1 => (q₁.val i).2) (fun _ : Fin 1 => (q₂.val (e i)).2)
            (q₁.incl.onVertex PUnit.unit ∘ Z) (q₂.incl.onVertex PUnit.unit ∘ Z)) →
      SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx) := by
  classical
  intro μ hμ B q₁ q₂ e hsing hν1 hν2 hn1 hn2 hx1 hx2 htest
  have hBD := hPS.realizesDiagram B
  obtain ⟨hcl, hperm, honto, -⟩ := hPS
  obtain ⟨eq1⟩ := hsing
  rcases q₁ with ⟨ν₁, hν₁, H₁, i₁, hi₁, idx₁, v₁⟩
  rcases q₂ with ⟨ν₂, hν₂, H₂, i₂, hi₂, idx₂, v₂⟩
  dsimp only at hν1 hν2 e eq1 htest ⊢
  subst hν1 hν2
  let i0 : idx₁ := eq1.symm PUnit.unit
  have hB : K.Mem ((W.asSystem hμ B).obj PUnit.unit) := (W.asSystem hμ B).inK PUnit.unit
  have hH1 : K.Mem ((W.asSystem hν₁ H₁).obj PUnit.unit) := (W.asSystem hν₁ H₁).inK PUnit.unit
  have hH2 : K.Mem ((W.asSystem hν₂ H₂).obj PUnit.unit) := (W.asSystem hν₂ H₂).inK PUnit.unit
  -- bounded testing at the level of `B` (Theorem 4.11(2), aec.tex 4070 "The bounded testing
  -- theorem gives equality over B")
  obtain ⟨N', h, h₀, hN', hh, hh₀, hc, hcomm, hmap⟩ :=
    infra_10_7_st_testing_level K D hD0 _ (hcl _ hμ).closedLevel _ _ _ (W.vertex_card hμ B
      PUnit.unit)
      (W.vertex_card hν₁ H₁ PUnit.unit) (W.vertex_card hν₂ H₂ PUnit.unit) hB
      (i₁.onVertex PUnit.unit) (i₂.onVertex PUnit.unit) hH1 hH2 (i₁.onVertex_strong PUnit.unit)
      (i₂.onVertex_strong PUnit.unit) 1 (fun _ => (v₁ i0).2) (fun _ => (v₂ (e i0)).2)
      (fun β hβ Z => htest β hβ Z i0)
  -- the amalgam is a pointed model of size µ, hence an object of the pointed scheme
  have hs1 : K.Strong (h.comp (i₁.onVertex PUnit.unit)) :=
    K.strong_trans _ _ (i₁.onVertex_strong PUnit.unit) hh
  let P : PointedModel K D :=
    { M := N'
      copy := (h.comp (i₁.onVertex PUnit.unit)).comp (C.copy B)
      copy_strong := K.strong_trans _ _ (C.strong B) hs1
      hasDiagram := D.Delta_strong _ N' (C.copy B) _ hB hN' hs1 (C.delta B) }
  obtain ⟨X, ee, hee⟩ := (honto _ hμ P hN' hc).mp
    (hBD.map (h.comp (i₁.onVertex PUnit.unit)) hs1 (fun _ => rfl))
  have hee_s : K.Strong ee.toEmbedding := strong_of_equiv K ee hN'
  let f1 : SystemArrow K oneVertexShape (W.asSystem hν₁ H₁) (W.asSystem hμ X) :=
    ⟨fun _ => ee.toEmbedding.comp h, fun _ => K.strong_trans _ _ hh hee_s, fun hs => hs.elim⟩
  let f2 : SystemArrow K oneVertexShape (W.asSystem hν₂ H₂) (W.asSystem hμ X) :=
    ⟨fun _ => ee.toEmbedding.comp h₀, fun _ => K.strong_trans _ _ hh₀ hee_s, fun hs => hs.elim⟩
  have hc1 : ∀ a, i₁.onVertex PUnit.unit (C.copy B a) = C.copy H₁ a :=
    C.arrow B H₁ i₁ hi₁
  have hc2 : ∀ a, i₂.onVertex PUnit.unit (C.copy B a) = C.copy H₂ a :=
    C.arrow B H₂ i₂ hi₂
  refine ⟨_, hμ, X, f1, f2, ?_, ?_, ?_, ?_⟩
  · -- arrows of the pointed scheme preserve the indicated copy (aec.tex 4066)
    refine (hperm _ _ hμ hμ H₁ X f1).mpr fun a => ?_
    change ee (h (C.copy H₁ a)) = C.copy X a
    rw [← hc1 a]
    exact hee a
  · refine (hperm _ _ hμ hμ H₂ X f2).mpr fun a => ?_
    change ee (h₀ (C.copy H₂ a)) = C.copy X a
    rw [← hc2 a, ← hcomm (C.copy B a)]
    exact hee a
  · intro v
    ext x
    change ee (h (i₁.onVertex PUnit.unit x)) = ee (h₀ (i₂.onVertex PUnit.unit x))
    rw [hcomm x]
  · intro i
    have hi : e.symm i = i0 := eq1.injective (Subsingleton.elim _ _)
    obtain rfl : i = e i0 := by rw [← hi, Equiv.apply_symm_apply]
    have hm := hmap 0
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    have hm' : h (v₁ (e.symm (e i0))).2 = h₀ (v₂ (e i0)).2 := by
      rw [Equiv.symm_apply_apply]; exact hm
    exact Sigma.ext rfl (heq_of_eq (congrArg ee hm'))

end
end AEC
