/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part3Zero

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: At all sufficiently closed levels µ above the bounds for $ |mBar_{0} | =
    λ_{0}, $ models with
  a distinguished strong copy of $ M_{0} $ whose enumeration has diagram ∆ form a categorical
  working scheme.
- excerpt: At all sufficiently closed levels µ above the bounds for $ |mBar_{0} | = λ_{0}, $ models
  with a distinguished strong copy of $ M_{0} $ whose enumeration has diagram ∆ form a categorical
  working scheme. Arrows preserve the indicated copy pointwise. For a pointed model B at such a
  level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The sufficiently closed single-model levels retain Convention 5.3. -/
theorem lamClosedLevel_eligible (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    EligibleSubclass (singleModelDataOfCategorical K).eligible
      {μ | LamClosedLevel K μ} := by
  let P := singleModelDataOfCategorical K
  refine ⟨fun _ h => h.mem_eligible, exists_lamClosedLevel K, ⟨?_⟩⟩
  intro f hf hs
  have hc := testingClosed_countablySupClosed (levelClosureSingle P)
    (ZeroCube.eligible_subclass P).2.2 (fun _ => 0)
  have h := hc.sup f (fun n =>
    ⟨(hf n).2, (hf n).1, fun _ _ _ => aleph0_pos.trans (hf n).1⟩) hs
  exact ⟨h.2.1, h.1⟩

private theorem named_copy_exists {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (D : MinimalData K)
    {κ : Cardinal.{u}} (hκ : κ ∈ P.eligible) (X0 : SMObject K κ)
    (c0 : Language.Embedding K.τ D.M0.carrier X0.model.carrier) (hc0 : K.Strong c0)
    (hι : #D.M0.carrier < κ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hκμ : κ ≤ μ)
    (X : P.scheme.NamedObject (hμ0 := hκ) X0 (fun a => X0.occ (c0 a)) μ hμ) :
    ∃ c : Language.Embedding K.τ D.M0.carrier X.base.model.carrier,
      K.Strong c ∧ ∀ a, c a = (X.names a).2 := by
  obtain ⟨f, hf⟩ := P.exists_order_arrow hκ hμ (lvlOrder κ) (lvlOrder μ) X0 X.base
    (lvlEmb hκμ) (mk_lvlOrder (P.aleph0_le hκ)) (mk_lvlOrder (P.aleph0_le hμ))
  have hp := P.diagramEq_of_strong hκ hμ X0 X.base f hf c0 hι (hι.trans_le hκμ)
  have hx : P.DiagramEq hκ hμ X0 X.base c0 (fun a => (X.names a).2) := X.realizes
  obtain ⟨e, he⟩ := (P.diagramEq_iff_equiv hμ X.base X.base
    (fun a => f (c0 a)) (fun a => (X.names a).2) (hι.trans_le hκμ)).mp (hp.symm.trans hx)
  exact ⟨e.toEmbedding.comp (f.comp c0),
    K.strong_trans _ _ (K.strong_trans _ _ hc0 hf) (strong_of_equiv K e X.base.mem), he⟩

theorem infra_10_6_scheme (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      -- Convention 5.3 (aec.tex 2130): the sufficiently closed levels contain an eligible subclass
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∃ C : PointedCopies D W, C.IsPointedScheme) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) := by
  classical
  let P := singleModelDataOfCategorical K
  obtain ⟨κ, hlκ, hκ⟩ := P.exists_ge (Order.succ D.lam0)
  have hlκ' : D.lam0 < κ := Order.succ_le_iff.mp hlκ
  obtain ⟨N0, b0, hN0, hb0, hN0c⟩ := exists_extend_to_card K P.E D.lam0 κ
    hD0.1.le hD0.closedLevel.ls_lt.le hlκ'.le hD0.categorical D.M0 D.inM0 D.card_eq
  let X0 := SMObject.ofModel N0 hN0 hN0c
  let e0 := SMObject.ofModelEquiv N0 hN0 hN0c
  let c0 := e0.toEmbedding.comp b0
  have hc0 : K.Strong c0 := K.strong_trans _ _ hb0 (strong_of_equiv K e0 hN0)
  let c : D.M0.carrier → Occurrence K oneVertexShape X0.system := fun a => X0.occ (c0 a)
  have hι : #D.M0.carrier < κ := D.card_eq.trans_lt hlκ'
  let T := eligibleTail {μ | LamClosedLevel K μ} κ
  have hT : EligibleSubclass P.scheme.eligible T := (lamClosedLevel_eligible K).tail κ
  have htail : ∀ μ ∈ T, κ ≤ μ := fun _ h => h.2
  have hinf : ∀ μ ∈ T, ℵ₀ ≤ μ := fun _ h => h.1.1.le
  let W0 := P.scheme.namedWorkingScheme (hμ0 := hκ) X0 c T hT hι htail hinf
  obtain ⟨I0, linI0, nonI0, hpres⟩ :=
    P.scheme.hasTermPresentations_named P.isWorkingPackage (hμ0 := hκ) X0 c T hT hι htail hinf
  let W := W0.withTemplate (P.scheme.template.withFixedSupport I0)
  have hW : IsWorkingPackage W := isWorkingPackage_of_core
    (W0.isWorkingPackageCore_withTemplate _
      (P.scheme.isWorkingPackageCore_namedWorkingScheme P.isWorkingPackage (hμ0 := hκ)
        X0 c T hT hι htail hinf)) hpres
  have hlev : ∀ μ ∈ W.eligible, D.lam0 < μ := fun μ hμ => hlκ'.trans_le (htail μ hμ)
  have hιT : ∀ μ ∈ T, #D.M0.carrier < μ := fun μ hμ => hι.trans_le (htail μ hμ)
  have hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ) := by
    intro μ hμ
    obtain ⟨Y⟩ := P.nonempty_object (hT.mem_source hμ)
    obtain ⟨f, hf⟩ := P.exists_order_arrow hκ (hT.mem_source hμ)
      (lvlOrder κ) (lvlOrder μ) X0 Y (lvlEmb (htail μ hμ))
      (mk_lvlOrder (P.aleph0_le hκ)) (mk_lvlOrder (hinf μ hμ))
    exact ⟨⟨Y, fun a => Y.occ (f (c0 a)),
      P.diagramEq_of_strong hκ (hT.mem_source hμ) X0 Y f hf c0 hι (hιT μ hμ)⟩⟩
  have hcopy : ∀ {μ} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
      ∃ f : Language.Embedding K.τ D.M0.carrier ((W.asSystem hμ X).obj PUnit.unit).carrier,
        K.Strong f ∧ ∀ a, f a = (X.names a).2 :=
    fun {μ} {hμ} X => named_copy_exists P D hκ X0 c0 hc0 hι
      (hT.mem_source hμ) (htail μ hμ) X
  let C : PointedCopies D W :=
    { copy := fun X => Classical.choose (hcopy X)
      strong := fun X => (Classical.choose_spec (hcopy X)).1
      delta := fun {μ} {hμ} X => by
        have h := D.Delta_strong D.M0 ((W.asSystem hμ X).obj PUnit.unit)
          (Language.Embedding.refl K.τ D.M0.carrier) (Classical.choose (hcopy X))
          D.inM0 ((W.asSystem hμ X).inK PUnit.unit)
          (Classical.choose_spec (hcopy X)).1 D.Delta_base
        simpa using h
      arrow := fun X Y f hf a => by
        rw [(Classical.choose_spec (hcopy X)).2, (Classical.choose_spec (hcopy Y)).2]
        exact (congrArg (fun z => z.2) (hf.2 a)).symm }
  have hcp : ∀ {μ} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
      (C.copy X : D.M0.carrier → _) = fun a => (X.names a).2 :=
    fun X => funext (Classical.choose_spec (hcopy X)).2
  have hcoh : ∀ {μ} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ),
      C.RealizesDiagram (C.toPointed X) := by
    intro μ hμ X ν hν Y
    change P.D.SameD Y.base.model X.base.model (C.copy Y) (C.copy X)
    rw [hcp Y, hcp X]
    exact (P.diagramEq_iff_sameD (hT.mem_source hν) (hT.mem_source hμ) Y.base X.base
      _ _ (hιT ν hν) (hιT μ hμ)).mp
        (P.scheme.diagram_trans Y.base X0 X.base Y.names c X.names
          (P.scheme.diagram_symm X0 Y.base c Y.names Y.realizes) X.realizes)
  have hPS : C.IsPointedScheme := by
    refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
    · intro μ ν hμ hν X Y f
      constructor
      · exact C.arrow X Y f
      · intro hf
        refine ⟨trivial, fun a => ?_⟩
        have h := hf a
        rw [hcp X, hcp Y] at h
        refine Sigma.ext (Subsingleton.elim _ _) ?_
        change HEq ((Y.names a).2) (f.onVertex (X.names a).1 (X.names a).2)
        rw [show (X.names a).1 = PUnit.unit from Subsingleton.elim _ _]
        exact heq_of_eq h.symm
    · intro μ hμ Q hQ hQc
      constructor
      · intro hQd
        obtain ⟨X⟩ := hne μ hμ
        obtain ⟨e, he⟩ := P.sameD_equiv (hT.mem_source hμ) hQc X.base.card
          (hQd μ hμ X).symm (hιT μ hμ)
        exact ⟨X, e, he⟩
      · rintro ⟨X, e, he⟩
        exact (hcoh X).map e.symm.toEmbedding (strong_of_equiv K e.symm X.base.mem)
          (fun a => by
            change e.symm (C.copy X a) = Q.copy a
            rw [← he a]; exact e.symm_apply_apply _)
    · intro α μ ν hμ hν X Y xs ys hαμ hαν
      change P.DiagramEq (hT.mem_source hμ) (hT.mem_source hν) X.base Y.base
        (fun i => (Sum.elim X.names xs i).2) (fun i => (Sum.elim Y.names ys i).2) ↔
          P.D.SameD _ _ (Sum.elim (C.copy X) (fun i => (xs i).2))
            (Sum.elim (C.copy Y) (fun i => (ys i).2))
      rw [hcp X, hcp Y]
      have hxs : (fun i => (Sum.elim X.names xs i).2) =
          Sum.elim (fun a => (X.names a).2) (fun i => (xs i).2) := by
        funext i; cases i <;> rfl
      have hys : (fun i => (Sum.elim Y.names ys i).2) =
          Sum.elim (fun a => (Y.names a).2) (fun i => (ys i).2) := by
        funext i; cases i <;> rfl
      rw [hxs, hys]
      exact P.diagramEq_iff_sameD (hT.mem_source hμ) (hT.mem_source hν) X.base Y.base _ _
        (WorkingScheme.sum_mk_lt_of_lt (hinf μ hμ) (hιT μ hμ) hαμ)
        (WorkingScheme.sum_mk_lt_of_lt (hinf ν hν) (hιT ν hν) hαν)
  refine ⟨W, hW, hlev, hne, ⟨T, ⟨subset_rfl, hT.2⟩⟩,
    (fun _ _ X => ⟨C.toPointed X, rfl⟩), ⟨C, hPS⟩, ?_⟩
  intro μ hμ X Y
  obtain ⟨f, hf, -⟩ := WorkingScheme.exists_namedPermitted_iso X Y (hιT μ hμ)
  exact ⟨f, hf⟩

end
end AEC
