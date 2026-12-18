/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedTiedLift

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:288-289
- step: Existence of p^B is mixed free extension of p₀, and Lemma 10.1 gives nonalgebraicity.
- note: the mixed free extension of a nonalgebraic singleton type `tp(a/A)` over a λ₀-model `A`
  strong in a model `Bm` at a sufficiently closed level µ > λ₀ (Theorem 6.10, mixed levels, in the
  single-model scheme: "Throughout this Section, a level is eligible for the single-model working
  scheme", aec.tex 3984). Its realization `b` lies in an extension of `Bm` at level µ (aec.tex 2802
  "A type over an object at a smaller eligible level is computed in a section of that level"),
  outside `Bm` (Lemma 10.1, mixed case: "The mixed-level construction uses the same rule with the
  bounds taken below the input level"), and its joint diagrams with parameters from `A` of size
  below λ₀ are those of `a` (the restriction of the free lift to `A` is the type it lifts).
- excerpt: Existence of $ p^{B}$ is mixed free extension of $ p_{0},$ and Lemma 10.1 gives
  nonalgebraicity.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Diagram equality of a joint list (Proposition 4.2, `SameD`) gives agreement of the joint
diagrams at every test size below a level `lam` above `LS(K)` (moved by `same_relevel`). -/
theorem infra_10_6_jointAgree_of_sameD {K : AbstractElementaryClass.{u}} (SD : StableDiagram K)
    (lam : Cardinal.{u}) (hls : ls K < lam) {n : ℕ} {β α : Type u} {M N : Model K.τ}
    (u : Fin n → M.carrier) (v : Fin n → N.carrier) (Zm : β → M.carrier) (Zn : β → N.carrier)
    (xs : α → M.carrier) (ys : α → N.carrier) (ι : Fin n ⊕ β → α)
    (hx : ∀ i, xs (ι i) = Sum.elim u Zm i) (hy : ∀ i, ys (ι i) = Sum.elim v Zn i)
    (hα : #α < lam)
    (hMc : ∀ κ, aleph0 ≤ κ → κ < lam → SD.t κ ≤ Model.card M)
    (hNc : ∀ κ, aleph0 ≤ κ → κ < lam → SD.t κ ≤ Model.card N)
    (h : SD.SameD M N xs ys) : JointAgree SD lam u v Zm Zn := by
  intro ρ h0 hρ hj hM hN h1 h2
  obtain ⟨hM', hN', hMc0, hNc0, hs⟩ := h
  have hσ' : max (max (max #α aleph0) ρ) (ls K) < lam :=
    max_lt (max_lt (max_lt hα (h0.trans_lt hρ)) hρ) hls
  have hσinf : aleph0 ≤ max (max (max #α aleph0) ρ) (ls K) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hr := SD.same_relevel (le_max_left #α aleph0) (le_max_right _ _) h0
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    (le_max_right _ _) hM' hN' hMc0 hNc0 (hMc _ hσinf hσ') (hNc _ hσinf hσ') h1 h2 xs ys hs hj ι
  have ex : (fun c => xs (ι c)) = Sum.elim u Zm := funext hx
  have ey : (fun c => ys (ι c)) = Sum.elim v Zn := funext hy
  rw [ex, ey] at hr
  exact hr

theorem infra_10_6_pB_seed_lift (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : D.lam0 < μ)
    (Bm : Model K.τ) (hBm : K.Mem Bm) (hBc : Model.card Bm = μ)
    (A : Model K.τ) (sA : Language.Embedding K.τ A.carrier Bm.carrier) (hA : K.Mem A)
    (hsA : K.Strong sA) (hAc : Model.card A = D.lam0)
    (N₀ : Model K.τ) (gN : Language.Embedding K.τ A.carrier N₀.carrier) (a : N₀.carrier)
    (hN₀ : K.Mem N₀) (hgN : K.Strong gN) (hN₀c : Model.card N₀ = D.lam0)
    (ha : ∀ y, gN y ≠ a) :
    ∃ (H : Model K.τ) (g : Language.Embedding K.τ Bm.carrier H.carrier) (b : H.carrier),
      K.Mem H ∧ K.Strong g ∧ Model.card H = μ ∧ (∀ y, g y ≠ b) ∧
      ∀ (β : Type u), #β < D.lam0 → ∀ Z : β → A.carrier,
        JointAgree (singleModelDataOfCategorical K).D D.lam0
          (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) (g ∘ sA ∘ Z) (gN ∘ Z) := by
  classical
  -- the levels: λ₀ and µ are sufficiently closed single-model levels
  have hrecl : D.lam0 ∈ recursionClosedLevels (singleModelDataOfCategorical K) aleph0 :=
    (hD0.2.2.1 aleph0 le_rfl hD0.1).1
  have hrecm : μ ∈ recursionClosedLevels (singleModelDataOfCategorical K) aleph0 :=
    (hμ.2.2.1 aleph0 le_rfl hμ.1).1
  have hl : D.lam0 ∈ (singleModelDataOfCategorical K).eligible := hrecl.1
  have hm : μ ∈ (singleModelDataOfCategorical K).eligible := hrecm.1
  have hσl : Order.succ aleph0 ≤ D.lam0 :=
    (Order.succ_le_succ (le_max_left _ _)).trans (hD0.2.2.1 aleph0 le_rfl hD0.1).2
  have hlsl : ls K < D.lam0 := hD0.closedLevel.ls_lt
  -- the single-model objects coding `A`, `Bm`, `N₀`
  let Ao : SMObject K D.lam0 := SMObject.ofModel A hA hAc
  let eA := SMObject.ofModelEquiv A hA hAc
  let Bo : SMObject K μ := SMObject.ofModel Bm hBm hBc
  let eB := SMObject.ofModelEquiv Bm hBm hBc
  let No : SMObject K D.lam0 := SMObject.ofModel N₀ hN₀ hN₀c
  let eN := SMObject.ofModelEquiv N₀ hN₀ hN₀c
  have heA' : K.Strong eA.symm.toEmbedding := strong_of_equiv K eA.symm Ao.mem
  have heB : K.Strong eB.toEmbedding := strong_of_equiv K eB hBm
  have heN : K.Strong eN.toEmbedding := strong_of_equiv K eN hN₀
  let fE : Language.Embedding K.τ Ao.model.carrier Bo.model.carrier :=
    (eB.toEmbedding.comp sA).comp eA.symm.toEmbedding
  have hfE : K.Strong fE := K.strong_trans _ _ heA' (K.strong_trans _ _ hsA heB)
  let gE : Language.Embedding K.τ Ao.model.carrier No.model.carrier :=
    (eN.toEmbedding.comp gN).comp eA.symm.toEmbedding
  have hgE : K.Strong gE := K.strong_trans _ _ heA' (K.strong_trans _ _ hgN heN)
  let f : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem hl Ao)
      ((singleModelDataOfCategorical K).scheme.asSystem hm Bo) := oneVertexArrow fE hfE
  -- `tp(a/A)` as a tuple over `A` at level λ₀
  let p : TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hl Ao :=
    { ν := D.lam0, hν := hl, host := No, incl := oneVertexArrow gE hgE, incl_arrow := trivial,
      idx := PUnit.{u + 1}, val := fun _ => No.occ (eN a) }
  -- its mixed tied free extension to `Bm` (Theorem 6.10, mixed levels)
  obtain ⟨qB, eq, hqν, hDg, hT⟩ := infra_78_tied_free_lift_mixed (singleModelDataOfCategorical K)
    aleph0 le_rfl hl hrecl hσl hm hrecm hlμ.le f trivial p rfl Cardinal.mk_le_aleph0
  rcases qB with ⟨ν', hν', host, incl, hincl, idx, val⟩
  dsimp only at hqν
  subst hqν
  let g : Language.Embedding K.τ Bm.carrier host.model.carrier :=
    (incl.onVertex PUnit.unit).comp eB.toEmbedding
  have hg : K.Strong g := K.strong_trans _ _ heB (incl.onVertex_strong PUnit.unit)
  refine ⟨host.model, g, host.val (val (eq PUnit.unit)), host.mem, hg, host.card, ?_, ?_⟩
  · -- Lemma 10.1 (mixed): equality with a point of `Bm` is moved into `A`, where it fails for `p`
    intro y hy
    have hsucc : Order.succ aleph0 < D.lam0 := by
      have h1 := (singleModelDataOfCategorical K).D.above aleph0 le_rfl
      exact (Order.succ_le_of_lt (le_add_self.trans_lt h1)).trans_lt
        (hD0.closedLevel.t_lt le_rfl hD0.1)
    obtain ⟨seq, hτ, hκ⟩ := (singleModelDataOfCategorical K).exists_approximationSequence hl Ao p
      rfl aleph0 aleph0 (Order.succ aleph0) le_rfl hD0.1 Cardinal.mk_le_aleph0 le_rfl hD0.1
      (Order.le_succ _) hsucc (by
        change Order.succ aleph0 * #PUnit.{u + 1} < D.lam0
        rw [Cardinal.mk_punit, mul_one]; exact hsucc)
      (hrecl.2 _ (max_lt (max_lt hD0.1 hD0.1) (max_lt hlsl hD0.1)))
    let Z : PUnit.{u + 1} → Occurrence K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hm Bo) := fun _ => ⟨PUnit.unit, eB y⟩
    have hι : #PUnit.{u + 1} < D.lam0 := by
      rw [Cardinal.mk_punit]; exact Cardinal.one_lt_aleph0.trans hD0.1
    obtain ⟨Z0, hmv⟩ := infra_78_move_query_mixed f trivial hlμ.le seq Z hι
    have hd := hT seq Z Z0 (by
        rw [hτ, hκ, Cardinal.add_eq_self le_rfl]; exact Order.lt_succ aleph0)
      (by rw [hτ]; exact Cardinal.mk_le_aleph0) hι hmv
    have h2 : #(PUnit.{u + 1} ⊕ PUnit.{u + 1}) < D.lam0 := by
      rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one]
      exact (Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 Cardinal.one_lt_aleph0).trans hD0.1
    have hd' := (SingleModelData.diagramEq_iff_sameD hl hm No host _ _ h2 (h2.trans hlμ)).mp hd
    obtain ⟨hM1, hN1, hMc1, hNc1, hs⟩ := hd'
    have hat := ((singleModelDataOfCategorical K).D.preserves_atomic _ _ _ _ _ _ _ hs
      (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1})
      (Sum.inr PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1})).mpr (by
        change host.val (val (eq PUnit.unit)) = incl.onVertex PUnit.unit (eB y)
        exact hy.symm)
    change eN a = eN (gN (eA.symm (Z0 PUnit.unit).2)) at hat
    exact ha _ (eN.injective hat).symm
  · -- the restriction of the lift to `A` has the joint diagrams of `tp(a/A)` below λ₀
    intro β hβ Z'
    let Zo : β → Occurrence K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hl Ao) := fun z => ⟨PUnit.unit,
          eA (Z' z)⟩
    have hd := hDg Zo hβ
    have hsz : #(PUnit.{u + 1} ⊕ β) < D.lam0 := by
      rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hD0.1.le (Cardinal.one_lt_aleph0.trans hD0.1) hβ
    have hd' := (SingleModelData.diagramEq_iff_sameD hl hm No host _ _ hsz (hsz.trans hlμ)).mp hd
    have J1 := infra_10_6_jointAgree_of_sameD (singleModelDataOfCategorical K).D D.lam0 hlsl
      (fun _ : Fin 1 => eN a) (fun _ : Fin 1 => host.val (val (eq PUnit.unit)))
      (eN ∘ gN ∘ Z') (g ∘ sA ∘ Z') _ _ (Sum.map (fun _ => PUnit.unit) id)
      (by
        rintro (i | z)
        · rfl
        · change eN (gN (eA.symm (eA (Z' z)))) = eN (gN (Z' z))
          rw [FirstOrder.Language.Equiv.symm_apply_apply])
      (by
        rintro (i | z)
        · rfl
        · change incl.onVertex PUnit.unit (eB (sA (eA.symm (eA (Z' z))))) =
            incl.onVertex PUnit.unit (eB (sA (Z' z)))
          rw [FirstOrder.Language.Equiv.symm_apply_apply])
      hsz
      (fun κ h0 hκ => by rw [No.card]; exact (hD0.closedLevel.t_lt h0 hκ).le)
      (fun κ h0 hκ => by rw [host.card]; exact (hD0.closedLevel.t_lt h0 hκ).le.trans hlμ.le) hd'
    have J0 := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) D.lam0
      eN.toEmbedding heN (fun _ : Fin 1 => a) (fun _ : Fin 1 => eN a) (fun _ => rfl)
      (gN ∘ Z') (eN ∘ gN ∘ Z') (fun _ => rfl)
    exact (J0.trans No.mem
      (fun ρ h0 hρ => by rw [No.card]; exact (hD0.closedLevel.t_lt h0 hρ).le) J1).symm

end
end AEC
