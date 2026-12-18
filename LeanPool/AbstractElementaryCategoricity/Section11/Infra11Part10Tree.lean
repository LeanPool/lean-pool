/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TreeLeaves

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-632
- step: Build a tree of extensions of X at level µ.
- excerpt: Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the
  diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f.
  Transport the two witness extensions along this isomorphism to form the children of V. Their
  marked tuples are fresh over V, and their diagrams with f have the two specified different
  values.
- note: restated Dec 8 (interpretation, not a repair): the tree lives in the working scheme `G_L`
  (`GLSchemeBase`); the separated images are compared by the scheme's `D`-diagrams over the
  reserved coordinates (4502); the first assertion of Theorem 11.9 for the present shape is a
  hypothesis (4500 "The first assertion for the present shape extends these maps"; 4553 "a fixed
  shape L whose first assertion has now been established").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The tree of extensions (aec.tex 4494–4502): from two fresh tuples whose diagrams with a
bounded `f` differ, a common object `U` of `G_L`, at most `χ` reserved coordinates, and `2^ε`
images of `f` in `U` with pairwise different diagrams over them. -/
theorem infra_11_10_tree (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
    (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hp0 : g0.IsPointed (Gb.P X) (Gb.P Y0)) (hp1 : g1.IsPointed (Gb.P X) (Gb.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed g0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed g1 labs hlabs b1)
    {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (hdiff : ¬ W.DiagramEq (X := Y0) (Y := Y1)
      (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)
      (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f))
    (sc : TreeScale μ) (hβ : #β ≤ sc.σ) :
    ∃ F : OrbitFamily W hμ sc β,
      #F.Branch = (2 : Cardinal.{u}) ^ sc.ε ∧
      ∀ b1 b2, b1 ≠ b2 →
        ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
          (Sum.elim (F.image b2) F.param) := by
  classical
  obtain ⟨U, c, fB, hleaf⟩ := infra_11_10_tree_leaves K W hpack D hD hls0 hL hn Gb hμ hSL hext
    hamal0
    hrich X Y0 Y1
    sf0 hf0 sf1 hf1 g0 g1 hp0 hp1 hface0 hface1 labs hlabs b0 b1 hfr0 hfr1 f sc hβ
  let F : OrbitFamily W hμ sc β :=
    { U := U
      ρ := treeLevels sc × ULift.{u} (Fin k)
      param := fun p => c p.1 p.2
      paramCard := by
        rw [mk_prod, lift_id, lift_id, Cardinal.mk_out]
        exact mul_le_of_le sc.chi_inf sc.eps_le
          ((by simp : #(ULift.{u} (Fin k)) ≤ ℵ₀).trans sc.chi_inf)
      Branch := treeLevels sc → Bool
      image := fB }
  refine ⟨F, ?_, fun e1 e2 hne hDE => ?_⟩
  · change #(treeLevels sc → Bool) = 2 ^ sc.ε
    rw [← Cardinal.mk_out sc.ε]
    simp
  · obtain ⟨η, hη⟩ := Function.ne_iff.mp hne
    let ρ : ULift.{u} (Fin k) ⊕ β → β ⊕ (treeLevels sc × ULift.{u} (Fin k)) :=
      Sum.elim (fun i => Sum.inr (η, i)) Sum.inl
    have hρ : Function.Injective ρ := by
      rintro (i | j) (i' | j') h <;>
        simp only [ρ, Sum.elim, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h ⊢ <;> tauto
    have hsub := W.diagramEq_precomp F.U F.U _ _ ρ hρ hDE
    have h12 : W.DiagramEq (X := U) (Y := U) (Sum.elim (c η) (fB e1)) (Sum.elim (c η) (fB e2)) := by
      convert hsub using 1 <;> funext t <;> rcases t with i | j <;> rfl
    cases h1 : e1 η <;> cases h2 : e2 η
    · exact hη (h1.trans h2.symm)
    · exact hdiff (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ ((hleaf e1 η).1 h1))
        (W.diagram_trans _ _ _ _ _ _ h12 ((hleaf e2 η).2 h2)))
    · exact hdiff (W.diagram_symm _ _ _ _ (W.diagram_trans _ _ _ _ _ _
        (W.diagram_symm _ _ _ _ ((hleaf e1 η).2 h1))
        (W.diagram_trans _ _ _ _ _ _ h12 ((hleaf e2 η).1 h2))))
    · exact hη (h1.trans h2.symm)

end
end AEC
