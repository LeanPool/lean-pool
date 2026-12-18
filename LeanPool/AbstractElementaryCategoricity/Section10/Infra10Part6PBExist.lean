/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBSeed

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: Existence of p^B is mixed free extension of p₀, and Lemma 10.1 gives nonalgebraicity.
- note: existence clause of Proposition 10.6 (aec.tex 4070): over each pointed object B there is a
  nonalgebraic singleton extending the copy of p₀.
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

theorem infra_10_6_pB_exist (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (_hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ),
      ∃ q : TupleOver K oneVertexShape.{u} W hμ B,
        q.ν = μ ∧ Nonempty (q.idx ≃ PUnit.{u + 1}) ∧ q.NonAlg ∧ q.ExtendsP0 D C) := by
  classical
  intro μ hμ B
  have hBD := hPS.realizesDiagram B
  obtain ⟨hcl, hperm, honto, -⟩ := hPS
  have hBm : K.Mem ((W.asSystem hμ B).obj PUnit.unit) := (W.asSystem hμ B).inK PUnit.unit
  -- a realization of `p₀` outside the vertex of `B`, at B's level
  obtain ⟨H, g, b, hH, hg, hHc, hout, hreal⟩ := infra_10_6_pB_seed K D hD hD0 μ (hcl μ hμ)
    (hlev μ hμ) _ (C.copy B) hBm (C.strong B) (W.vertex_card hμ B PUnit.unit)
  -- the extension with the carried copy is a pointed model of size µ, hence an object
  let P : PointedModel K D :=
    { M := H
      copy := g.comp (C.copy B)
      copy_strong := K.strong_trans _ _ (C.strong B) hg
      hasDiagram := D.Delta_strong _ H (C.copy B) g hBm hH hg (C.delta B) }
  obtain ⟨X, ee, hee⟩ := (honto _ hμ P hH hHc).mp (hBD.map g hg (fun _ => rfl))
  have hee_s : K.Strong ee.toEmbedding := strong_of_equiv K ee hH
  let f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hμ X) :=
    ⟨fun _ => ee.toEmbedding.comp g, fun _ => K.strong_trans _ _ hg hee_s, fun hs => hs.elim⟩
  -- it preserves the indicated copy, so it is an arrow of the pointed scheme (aec.tex 4066)
  have hf : W.permitted (X := B) (Y := X) f := (hperm _ _ hμ hμ B X f).mpr fun a => hee a
  refine ⟨⟨μ, hμ, X, f, hf, PUnit.{u + 1}, fun _ => ⟨PUnit.unit, ee b⟩⟩, rfl, ⟨Equiv.refl _⟩,
    ?_, ?_⟩
  · intro i x hx
    exact hout x (ee.injective hx)
  · intro i
    have h := (D.realizes_strong hD (g.comp (C.copy B)) ee.toEmbedding hH
      ((W.asSystem hμ X).inK PUnit.unit) (K.strong_trans _ _ (C.strong B) hg) hee_s b).mpr hreal
    exact h

end
end AEC
