/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbBuild
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbCommon
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbLeafIso

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-659
- step: the tree of extensions, its rich leaves, and the leaf isomorphisms onto a common system U
  with reserved tuples c_η.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X
  preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V
  fixing f. Transport the two witness extensions along this isomorphism to form the children of V.
  Their marked tuples are fresh over V, and their diagrams with f have the two specified different
  values. At limit nodes take unions along the branch. Extend chosen basis pieces at every step.";
  4498 "There is a common system U with the same property ... For each level η < ε reserve in U a
  finite tuple c_η of coordinates with the same labels as the marked tuple at that level. Choose
  all of these coordinates from complementary pieces over X. Their total number is at most χ.";
  4500 "The first assertion for the present shape extends these maps and the root isomorphism to an
  isomorphism W ≃ U."; 4502 "Let f_W be the image of f in U."
- note: interpretation, not a repair (Dec 8): the conclusion records what the leaf isomorphism W ≃
  U gives on diagrams: at every level η the reserved tuple `c η` together with the image `fB b` of
  `f` has the diagram of `(b^i, f)` for the child `i = b η` taken at η ("their diagrams with f have
  the two specified different values", preserved along arrows and isomorphisms).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The tree of extensions and its leaves read in the common system `U` (aec.tex 4494-4502). For
each branch `b` (a choice of child at every level) and level `η`, the reserved tuple `c η` with the
image `fB b` of `f` has the diagram of `(b^{b η}, f)`. -/
theorem infra_11_10_tree_leaves (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
    (sc : TreeScale μ) (hβ : #β ≤ sc.σ) :
    ∃ (U : W.Object μ hμ) (c : treeLevels sc → ULift.{u} (Fin k) → Occurrence K S (W.asSystem hμ U))
      (fB : (treeLevels sc → Bool) → β → Occurrence K S (W.asSystem hμ U)),
      ∀ (b : treeLevels sc → Bool) (η : treeLevels sc),
        (b η = false → W.DiagramEq (X := U) (Y := Y0) (Sum.elim (c η) (fB b))
          (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)) ∧
        (b η = true → W.DiagramEq (X := U) (Y := Y1) (Sum.elim (c η) (fB b))
          (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f)) := by
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hk : #(ULift.{u} (Fin k)) ≤ ℵ₀ := by simp
  have hσχ : sc.σ ≤ sc.χ := (cantor _).le.trans
    ((power_le_power_right (((by simp) : (2 : Cardinal.{u}) ≤ ℵ₀).trans sc.chi_inf)).trans_eq
      sc.chi_pow)
  have hι : #(treeLevels sc × ULift.{u} (Fin k)) < μ := by
    rw [mk_prod, lift_id, lift_id, Cardinal.mk_out]
    exact (mul_le_of_le sc.chi_inf sc.eps_le (hk.trans sc.chi_inf)).trans_lt sc.chi_lt
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((hk.trans sc.chi_inf).trans_lt sc.chi_lt)
      ((hβ.trans hσχ).trans_lt sc.chi_lt)
  obtain ⟨V, sfV, gV, mV, hV⟩ := infra_11_10_tb_build K W hpack D hD hls0 hL hn Gb hμ hSL hext
    hamal0
    hrich
    X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1 hface0 hface1 labs hlabs b0 b1 hfr0 hfr1 f sc hβ
  obtain ⟨U, gU, hpU, hrU, mU, hfU⟩ := infra_11_10_tb_common K W hpack D hD hL hn Gb hμ hSL hext
    hamal0 hrich X hι (fun p : treeLevels sc × ULift.{u} (Fin k) => labs p.2.down)
    (fun p => hlabs p.2.down)
  have hφ := fun b => infra_11_10_tb_leaf_iso K W hpack D hD hls0 hL hn Gb hμ hSL hext hamal0 X
    (V b) U
    (gV b) gU (hV b).2.1 hpU (hV b).2.2.1 hrU hι (fun p : treeLevels sc × ULift.{u} (Fin k) =>
      labs p.2.down) (fun p => hlabs p.2.down)
    (mV b) mU (hV b).2.2.2.1 hfU
  choose φ hφp hφm using hφ
  refine ⟨U, fun η i => (Gb.F U).toOccurrence
      (⟨labs i.down, hlabs i.down, mU (η, i)⟩ : Coordinate (Gb.G U)),
    fun b j => (φ b).mapOcc ((sfV b).mapOcc (f j)), fun b η => ?_⟩
  have hpres := W.diagram_preserved (V b) U (φ b) (hφp b)
    (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
      (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
      (fun j => (sfV b).mapOcc (f j))) hlen hlen
  have heq : (fun t => (⟨(Sum.elim (fun i => (Gb.F (V b)).toOccurrence
      (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
      (fun j => (sfV b).mapOcc (f j)) t).1, (φ b).onVertex _ (Sum.elim (fun i =>
        (Gb.F (V b)).toOccurrence
      (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
      (fun j => (sfV b).mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ U))) =
      Sum.elim (fun i => (Gb.F U).toOccurrence
        (⟨labs i.down, hlabs i.down, mU (η, i)⟩ : Coordinate (Gb.G U)))
        (fun j => (φ b).mapOcc ((sfV b).mapOcc (f j))) := by
    funext t
    rcases t with i | j
    · exact hφm b (η, i)
    · rfl
  rw [heq] at hpres
  exact ⟨fun h => W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres)
    (((hV b).2.2.2.2 η).1 h),
    fun h => W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) (((hV b).2.2.2.2 η).2 h)⟩

end
end AEC
