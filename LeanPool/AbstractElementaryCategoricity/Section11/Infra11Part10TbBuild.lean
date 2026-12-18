/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.GLComplementaryRank
public import LeanPool.AbstractElementaryCategoricity.Section11.GLRichExtension
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbBranch
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbLeafRich

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-643
- step: the tree of extensions of X at level µ and its rich leaves.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X
  preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V
  fixing f. Transport the two witness extensions along this isomorphism to form the children of V.
  Their marked tuples are fresh over V, and their diagrams with f have the two specified different
  values. At limit nodes take unions along the branch. Extend chosen basis pieces at every step.
  Hence along every branch all marked coordinates, at their respective labels, lie in complementary
  pieces over the initial X. The total size along a branch is µ, so all unions are allowed. Notice
  that the return isomorphism fixing f uses diagram homogeneity, not categoricity alone."; 4496 "At
  every leaf make a further rich extension by Proposition 11.6, so that the root has complementary
  rank µ over the original X_∅."
- note: INTERPRETATION (Dec 14): the conclusion is per branch `b : treeLevels sc → Bool`, with no
  coherence between branches, so the proof builds, for each `b` separately, a chain of length ε
  along `b` (one branch of the paper's tree) and reads its leaf; the shared prefixes of the tree
  are not used, and the statement is unchanged. The proof is the assembly of
  `infra_11_10_tb_branch` (stages `infra_11_10_tb_stage`) and `infra_11_10_tb_leaf_rich`. Earlier
  note, interpretation, not a repair (Dec 8): a branch is a choice `b : treeLevels sc → Bool` of
  child at every level; its leaf `V b` comes with the composite arrow from `X` (scheme `sfV b`,
  geometric `gV b`). The marked tuple of level `η` is `mV b (η, ·)`; together with the image of `f`
  it has the diagram of `(b^{b η}, f)` (preserved along the arrows from the child at level `η` to
  the leaf).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Tree of extensions and its rich leaves (aec.tex 4494-4496). -/
theorem infra_11_10_tb_build (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))}
    (_hL : Admissible n L) (_hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (_hSL : μ.IsStrongLimit) (_hext : ClassifyExtend D n L μ)
    (_hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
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
    ∃ (V : (treeLevels sc → Bool) → W.Object μ hμ)
      (sfV : ∀ b, SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ (V b)))
      (gV : ∀ b, GeometricArrow K (Gb.G X) (Gb.G (V b)))
      (mV : ∀ b (p : treeLevels sc × ULift.{u} (Fin k)),
        ((Gb.G (V b)).vertex (labs p.2.down)).carrier),
      ∀ b, W.permitted (X := X) (Y := V b) (sfV b) ∧ (gV b).IsPointed (Gb.P X) (Gb.P (V b)) ∧
        (gV b).RootRich μ ∧
        JointlyFreshIndexed (gV b) (fun p : treeLevels sc × ULift.{u} (Fin k) => labs p.2.down)
          (fun p => hlabs p.2.down) (mV b) ∧
        ∀ η, (b η = false → W.DiagramEq (X := V b) (Y := Y0)
            (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
              (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
              (fun j => (sfV b).mapOcc (f j)))
            (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)) ∧
          (b η = true → W.DiagramEq (X := V b) (Y := Y1)
            (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
              (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
              (fun j => (sfV b).mapOcc (f j)))
            (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f)) := by
  -- Assembly (aec.tex 4494-4496). INTERPRETATION (Dec 14): the conclusion is per branch `b`, with
  -- no coherence between branches, so each branch is built on its own (`infra_11_10_tb_branch`)
  -- and its end is made rich (`infra_11_10_tb_leaf_rich`). The levels `treeLevels sc` are
  -- well-ordered by an equivalence with `(#(treeLevels sc)).ord.ToType`; there are `ε ≤ χ < μ` of
  -- them.
  classical
  have hσχ : sc.σ ≤ sc.χ := (cantor _).le.trans
    ((power_le_power_right (((by simp) : (2 : Cardinal.{u}) ≤ ℵ₀).trans sc.chi_inf)).trans_eq
      sc.chi_pow)
  have hβμ : #β < μ := (hβ.trans hσχ).trans_lt sc.chi_lt
  have hJ : #(treeLevels sc) < μ := by
    rw [Cardinal.mk_out]
    exact sc.eps_le.trans_lt sc.chi_lt
  let w : TbWitness Gb hμ X labs hlabs :=
    { Y := fun c => match c with | false => Y0 | true => Y1
      sf := fun c => match c with | false => sf0 | true => sf1
      hf := fun c => match c with | false => hf0 | true => hf1
      g := fun c => match c with | false => g0 | true => g1
      hp := fun c => match c with | false => hp0 | true => hp1
      hface := fun c => match c with | false => hface0 | true => hface1
      m := fun c => match c with | false => b0 | true => b1
      hfr := fun c => match c with | false => hfr0 | true => hfr1 }
  obtain ⟨e⟩ : Nonempty (treeLevels sc ≃ (#(treeLevels sc)).ord.ToType) :=
    Cardinal.eq.1 (Cardinal.mk_ord_toType _).symm
  have hJ' : #((#(treeLevels sc)).ord.ToType) < μ := by rw [Cardinal.mk_ord_toType]; exact hJ
  have hleaf : ∀ b : treeLevels sc → Bool, ∃ (V : W.Object μ hμ)
      (sfV : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
      (gV : GeometricArrow K (Gb.G X) (Gb.G V))
      (mV : ∀ p : (#(treeLevels sc)).ord.ToType × ULift.{u} (Fin k),
        ((Gb.G V).vertex (labs p.2.down)).carrier),
      W.permitted (X := X) (Y := V) sfV ∧ gV.IsPointed (Gb.P X) (Gb.P V) ∧ gV.RootRich μ ∧
      JointlyFreshIndexed gV (fun p : (#(treeLevels sc)).ord.ToType × ULift.{u} (Fin k) =>
        labs p.2.down) (fun p => hlabs p.2.down) mV ∧
      ∀ η c, b (e.symm η) = c → TbDiag w f c V sfV (fun i => mV (η, i)) := by
    intro b
    obtain ⟨a, ha⟩ := infra_11_10_tb_branch (w := w) (f := f) (b := fun j => b (e.symm j))
      hD hls0 hβμ hJ'
    exact infra_11_10_tb_leaf_rich hD hls0 hrich hβμ a ha
  choose V sfV gV mV hV using hleaf
  refine ⟨V, sfV, gV, fun b p => mV b (e p.1, p.2), fun b => ⟨(hV b).1, (hV b).2.1, (hV b).2.2.1,
    ?_, fun η => ⟨fun h => (hV b).2.2.2.2 (e η) false (by simpa using h),
      fun h => (hV b).2.2.2.2 (e η) true (by simpa using h)⟩⟩⟩
  -- reindex the fresh list along `e`
  obtain ⟨⟨extra, h1, h2, h3⟩, hinj⟩ := (hV b).2.2.2.1
  refine ⟨⟨extra, h1, h2, fun p => h3 (e p.1, p.2)⟩, fun p q hpq => ?_⟩
  have := hinj (a₁ := (e p.1, p.2)) (a₂ := (e q.1, q.2)) hpq
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2

end
end AEC
