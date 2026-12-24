/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part8Defs
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBSeedLift

/-!
- result: Lemma 10.8 (Anchoring a singleton type)
- source: source/openai-tex/build/sections/10-geometry.tex:405-408
- step: The approximation construction for Theorem 6.10 gives a list c = (c_i : i < β') of
  approximations in A that computes r by majority on all these tests. Freely lift the actual r to
  arbitrarily large eligible models containing A. Query matching over the fixed approximation list
  shows that these lifts compute exactly the same majority prescription.
- note: the names are a Lemma 6.9 approximation sequence (`exists_approximationSequence`) of
  `r = tp(a/M)` at query size τ = `prescriptionArity K` with `τ⁺` entries; Definition 6.8's
  exception bound is the majority prescription at `M`. For every strong map `f : M → B` into a
  model at a sufficiently closed level `≥ ‖M‖`, the mixed tied free lift of `r` along `f`
  (Theorem 6.10, `infra_78_tied_free_lift_mixed`) answers every test `Z ⊆ B` as the entries
  `f(c_i)` do, except on the exceptions of the moved test (`infra_78_move_query_mixed`).
- excerpt: The approximation construction for Theorem 6.10 gives a list $ c = (c_{i}: i < $ β') of
  approximations in A that computes r by majority on all these tests.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_8_extract (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (lam0 : Cardinal.{u}) (hD0 : LamClosedLevel K lam0)
    (M : Model K.τ) (hM : K.Mem M) (μ : Cardinal.{u}) (hMc : Model.card M = μ)
    (hMl : LamClosedLevel K μ) (hlt : lam0 < μ)
    (A' : Model K.τ) (gA : Language.Embedding K.τ M.carrier A'.carrier) (a : A'.carrier)
    (hA' : K.Mem A') (hgA : K.Strong gA) :
    ∃ (ι : Type u) (c : ι → M.carrier), #ι = Order.succ (prescriptionArity K) ∧
      MajorityPrescribed K lam0 (prescriptionArity K) c gA a ∧
      ∀ (B : Model K.τ), K.Mem B → LamClosedLevel K (Model.card B) →
        Model.card M ≤ Model.card B →
        ∀ (f : Language.Embedding K.τ M.carrier B.carrier), K.Strong f →
          ∃ (N : Model K.τ) (g : Language.Embedding K.τ B.carrier N.carrier) (b : N.carrier),
            K.Mem N ∧ Model.card N = Model.card B ∧ K.Strong g ∧
            MajorityPrescribed K lam0 (prescriptionArity K) (fun i => f (c i)) g b := by
  classical
  -- the levels and the testing arity
  have hrecm : μ ∈ recursionClosedLevels (singleModelDataOfCategorical K) aleph0 :=
    (hMl.2.2.1 aleph0 le_rfl hMl.1).1
  have hm : μ ∈ (singleModelDataOfCategorical K).eligible := hrecm.1
  have hlsμ : ls K < μ := hMl.closedLevel.ls_lt
  have hlsl : ls K < lam0 := hD0.closedLevel.ls_lt
  have hσ₀inf : aleph0 ≤ prescriptionArity K := prescriptionArity_aleph0_le K
  have hσ₀l : prescriptionArity K < lam0 := hD0.prescriptionArity_lt
  have hσ₀μ : prescriptionArity K < μ := hσ₀l.trans hlt
  have hsuccμ : Order.succ (prescriptionArity K) < μ :=
    (Order.succ_le_of_lt hσ₀l).trans_lt hlt
  have hsz : ∀ {β : Type u}, #β ≤ prescriptionArity K → #(PUnit.{u + 1} ⊕ β) < lam0 := by
    intro β hβ
    rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hD0.1.le (Cardinal.one_lt_aleph0.trans hD0.1) (hβ.trans_lt hσ₀l)
  -- a section `NA` of `A'` of size µ containing `M` and `a`
  have hμA' : μ ≤ Model.card A' := by
    rw [← hMc]; exact Cardinal.mk_le_of_injective gA.injective
  have hbnd : #(Set.range gA ∪ {a} : Set A'.carrier) ≤ μ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    rw [Cardinal.mk_singleton]
    refine Cardinal.add_le_of_le hMl.1.le ?_ (Cardinal.one_le_aleph0.trans hMl.1.le)
    rw [← hMc]; exact Cardinal.mk_range_le
  obtain ⟨NA, s, hNA, hs, hNAc, hcov⟩ :=
    exists_strong_hull_exact_card K μ hlsμ.le hMl.1.le A' hA' hμA' _ hbnd
  have himg : ∀ x, ∃ y, s y = gA x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
  obtain ⟨a', ha'⟩ := hcov a (Or.inr rfl)
  let gN : Language.Embedding K.τ M.carrier NA.carrier := factorEmbedding gA s himg
  have hgN : K.Strong gN := strongFactorEmbedding gA s hgA hs himg
  have hsgN : ∀ x, s (gN x) = gA x := fun x =>
    DFunLike.congr_fun (factorEmbedding_comp gA s himg) x
  -- the single-model objects coding `M` and `NA`, and `r = tp(a'/M)` as a tuple over `M`
  let XA : SMObject K μ := SMObject.ofModel M hM hMc
  let eX := SMObject.ofModelEquiv M hM hMc
  let HA : SMObject K μ := SMObject.ofModel NA hNA hNAc
  let eH := SMObject.ofModelEquiv NA hNA hNAc
  have heX' : K.Strong eX.symm.toEmbedding := strong_of_equiv K eX.symm XA.mem
  have heH : K.Strong eH.toEmbedding := strong_of_equiv K eH hNA
  have heH' : K.Strong eH.symm.toEmbedding := strong_of_equiv K eH.symm HA.mem
  let inclE : Language.Embedding K.τ XA.model.carrier HA.model.carrier :=
    (eH.toEmbedding.comp gN).comp eX.symm.toEmbedding
  have hinclE : K.Strong inclE := K.strong_trans _ _ heX' (K.strong_trans _ _ hgN heH)
  let p : TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hm XA :=
    { ν := μ, hν := hm, host := HA, incl := oneVertexArrow inclE hinclE, incl_arrow := trivial,
      idx := PUnit.{u + 1}, val := fun _ => HA.occ (eH a') }
  -- Lemma 6.9: an approximation sequence of `r` at query size τ with `τ⁺` entries
  obtain ⟨seq, hτ, hκ⟩ := (singleModelDataOfCategorical K).exists_approximationSequence hm XA p
    rfl aleph0 (prescriptionArity K) (Order.succ (prescriptionArity K)) le_rfl hMl.1
    Cardinal.mk_le_aleph0 hσ₀inf hσ₀μ (hσ₀inf.trans (Order.le_succ _)) hsuccμ (by
      change Order.succ (prescriptionArity K) * #PUnit.{u + 1} < μ
      rw [Cardinal.mk_punit, mul_one]; exact hsuccμ)
    (hrecm.2 _ (max_lt (max_lt hMl.1 hσ₀μ) (max_lt hlsμ hMl.1)))
  have hXAt := hD0.t_le (M := XA.model) (by rw [XA.card]; exact hlt.le)
  have hHAt := hD0.t_le (M := HA.model) (by rw [HA.card]; exact hlt.le)
  refine ⟨seq.κIndex, fun i => eX.symm (XA.val (seq.family i PUnit.unit)), hκ, ?_, ?_⟩
  · -- the prescription at `M` is `r`: Definition 6.8's exception bound
    intro β hβ Z
    let Zo : β → Occurrence K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hm XA) := fun z => XA.occ (eX (Z z))
    refine le_trans (Cardinal.mk_subtype_mono ?_) (seq.few_exceptions Zo (by rw [hτ]; exact hβ))
    intro i hi hD
    apply hi
    have hd' := (SingleModelData.diagramEq_iff_sameD hm hm HA XA _ _ ((hsz hβ).trans hlt)
      ((hsz hβ).trans hlt)).mp hD
    have J1 := infra_10_6_jointAgree_of_sameD (singleModelDataOfCategorical K).D lam0 hlsl
      (fun _ : Fin 1 => eH a') (fun _ : Fin 1 => XA.val (seq.family i PUnit.unit))
      (eH ∘ gN ∘ Z) (eX ∘ Z) _ _ (Sum.map (fun _ => PUnit.unit) id)
      (by
        rintro (j | z)
        · rfl
        · change eH (gN (eX.symm (eX (Z z)))) = eH (gN (Z z))
          rw [FirstOrder.Language.Equiv.symm_apply_apply])
      (by
        rintro (j | z) <;> rfl)
      (hsz hβ) hHAt hXAt hd'
    have J0 := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) lam0
      (s.comp eH.symm.toEmbedding) (K.strong_trans _ _ heH' hs)
      (fun _ : Fin 1 => eH a') (fun _ : Fin 1 => a)
      (fun _ => by
        change s (eH.symm (eH a')) = a
        rw [FirstOrder.Language.Equiv.symm_apply_apply, ha'])
      (eH ∘ gN ∘ Z) (gA ∘ Z)
      (fun z => by
        change s (eH.symm (eH (gN (Z z)))) = gA (Z z)
        rw [FirstOrder.Language.Equiv.symm_apply_apply, hsgN])
    have J2 := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) lam0
      (gA.comp eX.symm.toEmbedding) (K.strong_trans _ _ heX' hgA)
      (fun _ : Fin 1 => XA.val (seq.family i PUnit.unit))
      (fun _ : Fin 1 => gA (eX.symm (XA.val (seq.family i PUnit.unit)))) (fun _ => rfl)
      (eX ∘ Z) (gA ∘ Z)
      (fun z => by
        change gA (eX.symm (eX (Z z))) = gA (Z z)
        rw [FirstOrder.Language.Equiv.symm_apply_apply])
    exact (J2.symm.trans XA.mem hXAt J1.symm).trans HA.mem hHAt J0
  · -- the mixed tied free lift along `f` computes the same majority prescription
    intro B hB hBl hle f hf
    have hrecB : Model.card B ∈ recursionClosedLevels (singleModelDataOfCategorical K) aleph0 :=
      (hBl.2.2.1 aleph0 le_rfl hBl.1).1
    have hmB : Model.card B ∈ (singleModelDataOfCategorical K).eligible := hrecB.1
    have hμB : μ ≤ Model.card B := hMc ▸ hle
    let XB : SMObject K (Model.card B) := SMObject.ofModel B hB rfl
    let eB := SMObject.ofModelEquiv B hB rfl
    have heB : K.Strong eB.toEmbedding := strong_of_equiv K eB hB
    let fE : Language.Embedding K.τ XA.model.carrier XB.model.carrier :=
      (eB.toEmbedding.comp f).comp eX.symm.toEmbedding
    have hfE : K.Strong fE := K.strong_trans _ _ heX' (K.strong_trans _ _ hf heB)
    let F : SystemArrow K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hm XA)
        ((singleModelDataOfCategorical K).scheme.asSystem hmB XB) := oneVertexArrow fE hfE
    obtain ⟨qB, eq, hqν, -, hT⟩ := infra_78_tied_free_lift_mixed
      (singleModelDataOfCategorical K) aleph0 le_rfl hm hrecm (Order.succ_le_of_lt hMl.1) hmB
      hrecB hμB F trivial p rfl Cardinal.mk_le_aleph0
    rcases qB with ⟨ν', hν', host, incl, hincl, idx, val⟩
    dsimp only at hqν
    subst hqν
    let g : Language.Embedding K.τ B.carrier host.model.carrier :=
      (incl.onVertex PUnit.unit).comp eB.toEmbedding
    have hg : K.Strong g := K.strong_trans _ _ heB (incl.onVertex_strong PUnit.unit)
    have hlB : lam0 ≤ Model.card B := hlt.le.trans hμB
    have hXBt := hD0.t_le (M := XB.model) (by rw [XB.card]; exact hlB)
    have hHt := hD0.t_le (M := host.model) (by rw [host.card]; exact hlB)
    refine ⟨host.model, g, host.val (val (eq PUnit.unit)), host.mem, host.card, hg, ?_⟩
    intro β hβ Z
    let Zs : β → Occurrence K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hmB XB) :=
      fun z => ⟨PUnit.unit, eB (Z z)⟩
    have hβμ : #β < μ := hβ.trans_lt hσ₀μ
    obtain ⟨Z0, hmv⟩ := infra_78_move_query_mixed F trivial hμB seq Zs hβμ
    have hd := hT seq Zs Z0 (by
        rw [hτ, hκ, Cardinal.add_eq_left hσ₀inf hσ₀inf]; exact Order.lt_succ _)
      (by rw [hτ]; exact hβ) hβμ hmv
    refine le_trans (Cardinal.mk_subtype_mono ?_) (seq.few_exceptions Z0 (by rw [hτ]; exact hβ))
    intro i hi hgood
    apply hi
    have hszμ := (hsz hβ).trans hlt
    have hszB := (hsz hβ).trans (hlt.trans_le hμB)
    have S1 := (SingleModelData.diagramEq_iff_sameD hm hmB HA host _ _ hszμ hszB).mp hd
    have S2 := (SingleModelData.diagramEq_iff_sameD hm hm HA XA _ _ hszμ hszμ).mp hgood
    have S3 := (SingleModelData.diagramEq_iff_sameD hm hmB XA XB _ _ hszμ hszB).mp (hmv i)
    have S := S3.symm.trans (S2.symm.trans S1)
    have J1 := infra_10_6_jointAgree_of_sameD (singleModelDataOfCategorical K).D lam0 hlsl
      (fun _ : Fin 1 => eB (f (eX.symm (XA.val (seq.family i PUnit.unit)))))
      (fun _ : Fin 1 => host.val (val (eq PUnit.unit))) (eB ∘ Z) (g ∘ Z) _ _
      (Sum.map (fun _ => PUnit.unit) id) (by rintro (j | z) <;> rfl) (by rintro (j | z) <;> rfl)
      (hsz hβ) hXBt hHt S
    have J2 := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) lam0
      (incl.onVertex PUnit.unit) (incl.onVertex_strong PUnit.unit)
      (fun _ : Fin 1 => eB (f (eX.symm (XA.val (seq.family i PUnit.unit)))))
      (fun _ : Fin 1 => g (f (eX.symm (XA.val (seq.family i PUnit.unit))))) (fun _ => rfl)
      (eB ∘ Z) (g ∘ Z) (fun _ => rfl)
    exact J2.symm.trans XB.mem hXBt J1

end
end AEC
