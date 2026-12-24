/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7PrimeAvoid
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTied
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedLevel
public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapFreeOut
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreePoint
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapFreeOut

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:126-127
- step: bridge step (e): a coded tuple `w` with the Galois type of a tied product `t ⊗ p₀`, its
  last coordinate on the p₀ factor, is a configuration of Definition 10.3: the earlier entries lie
  in a size-λ₀ model B ≥ M₀ of an amalgam and the last entry is outside B.
- excerpt: aec.tex 3967 "an identification of two copies of that type is witnessed in an amalgam";
  2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an
  extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x,
  y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."; 3961 "computed in such
  a section"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (e) of `infra_10_3_swap_tail`. Plan: the
  product's free lift is outside its host (b'); the Galois identification gives the amalgam; a
  size-λ₀ section of the host through the copy of M₀ and the earlier entries is B. No paper
  statement changes. REPAIR OF STUB DECOMPOSITION (Dec 15, fill): the stub now also assumes `t.ν =
  λ₀`, `j.ν = λ₀` and `#t.idx ≤ ℵ₀` (all true at its only use in `infra_10_3_swap_tail`, where t
  and j are coded tuples of S); without the levels the Galois identifications cannot be composed
  (transitivity of Galois types is available at the amalgamation level λ₀ only). Proved: a level-λ₀
  product t ⊗ p₀ over the host of t (`infra_612_tied_exists_witness_aux`) is identified with j by
  independence of choices (`infra_612_tied_indep_copies`), composed with the given identification
  (`SameGaloisType.trans_via`); B is the host of t, the amalgam is the top of that identification,
  and the last entry is outside B by (b′).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_realize (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (iS : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
      K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq)
        m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
    ∀ (k : ℕ) (w : Fin (k + 1) → S.carrier),
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) =
        (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (t j : TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hD0.2.1
      (SMObject.ofModel D.M0 D.inM0 D.card_eq))
      (E : t.idx ⊕ PUnit.{u+1} ≃ j.idx) (r : ULift.{u} (Fin (k + 1)) ≃ j.idx),
      t.ν = D.lam0 → j.ν = D.lam0 → #t.idx ≤ ℵ₀ →
      IsProductTied t (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ =>
        (SMObject.ofModelEquiv H hH hHc) b)) j E → r ⟨Fin.last k⟩ = E (Sum.inr PUnit.unit) →
      SameGaloisType (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i =>
        (SMObject.ofModelEquiv S hS hSc) (w i.down))) j r (Equiv.refl _) →
      (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ i : Fin (k), ∃ d, dW d = h ((fun i => w i.castSucc) i)) ∧ ∀ d,
          dW d ≠ h (w (Fin.last k))) := by
  classical
  intro S hS hSc fS iS hfS hiS k w H hH hHc fH b iH hfH hb hiH t j E r htν hjν htσ hprod hrE hsg
  have hμ : D.lam0 ∈ (singleModelDataOfCategorical K).eligible := hD0.2.1
  have hrec : D.lam0 ∈ recursionClosedLevels (singleModelDataOfCategorical K) ℵ₀ :=
    lamClosed_rec0 K D hD0
  have hσμ : Order.succ ℵ₀ ≤ D.lam0 := Order.succ_le_of_lt hD0.1
  have hqσ : #(PUnit.{u+1}) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  let q : TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hD0.2.1
      (SMObject.ofModel D.M0 D.inM0 D.card_eq) :=
    pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b)
  have hqν : q.ν = D.lam0 := rfl
  -- a product t ⊗ p₀ realized at level λ₀ over the host of t
  obtain ⟨y, ey, hyν, hT, hP⟩ := infra_612_tied_exists_witness_aux
    (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec hσμ htν t.hν t.host t.incl
    t.incl_arrow t.idx t.val q hqν hqσ
  let eJ : t.idx ⊕ PUnit.{u+1} ≃ (t.join y).idx := Equiv.sumCongr (Equiv.refl t.idx) ey
  have hP' : IsProductTied t q (t.join y) eJ := hP
  have hprod' : IsProductTied t q j E := hprod
  -- independence of choices (Proposition 6.12) identifies j with it
  have hI := infra_612_tied_indep_copies (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec hσμ
    t q hqν htσ hqσ j (t.join y) E eJ hprod' hP' j (t.join y) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) hjν hyν
  have hI2 := infra_612_sameGalois_trans_equiv hI E
  simp only [Equiv.refl_trans] at hI2
  have hI3 : SameGaloisType j (t.join y) (Equiv.refl _) (eJ.symm.trans E) := by
    convert hI2 using 2 <;> first | rfl | (ext a; exact (E.apply_symm_apply a).symm)
  have G := SameGaloisType.trans_via hsg hI3 ℵ₀ le_rfl hD0.1
    (Cardinal.mk_le_aleph0 (α := ULift.{u} (Fin (k + 1)))) hrec rfl hjν (show (t.join y).ν =
      D.lam0 from hyν)
  have hout := infra_10_3_swap_free_out K D hD0 hreal H hH hHc fH b iH hfH hb hiH t.ν t.hν t.host
    t.incl y ey hT
  rcases G with ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩
  let e0 := SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq
  let eS := SMObject.ofModelEquiv S hS hSc
  have hval : ∀ a : (t.join y).idx,
      f1.onVertex PUnit.unit (eS (w ((r.trans (eJ.symm.trans E).symm).symm a).down)) =
        f2.onVertex PUnit.unit ((t.join y).val a).2 := by
    intro a
    have h1 := congrArg (fun o : Occurrence K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hρ top) => o.2) (hv a)
    exact h1
  have hcm : ∀ m', f1.onVertex PUnit.unit (iS.onVertex PUnit.unit m') =
      f2.onVertex PUnit.unit (y.incl.onVertex PUnit.unit (t.incl.onVertex PUnit.unit m')) := by
    intro m'
    exact DFunLike.congr_fun (hcomm PUnit.unit) m'
  refine ⟨top.model, (f1.onVertex PUnit.unit).comp eS.toEmbedding, t.host.model,
    (t.incl.onVertex PUnit.unit).comp e0.toEmbedding,
    (f2.onVertex PUnit.unit).comp (y.incl.onVertex PUnit.unit), top.mem, t.host.mem,
    K.strong_trans _ _ (strong_of_equiv K eS hS) (f1.onVertex_strong PUnit.unit),
    K.strong_trans _ _ (strong_of_equiv K e0 D.inM0) (t.incl.onVertex_strong PUnit.unit),
    K.strong_trans _ _ (y.incl.onVertex_strong PUnit.unit) (f2.onVertex_strong PUnit.unit),
    t.host.card.trans htν, ?_, ?_, ?_⟩
  · ext m
    change f1.onVertex PUnit.unit (eS (fS m)) =
      f2.onVertex PUnit.unit (y.incl.onVertex PUnit.unit (t.incl.onVertex PUnit.unit (e0 m)))
    rw [← hiS m]
    exact hcm (e0 m)
  · intro i
    have hne : E.symm (r ⟨i.castSucc⟩) ≠ Sum.inr PUnit.unit := by
      intro h
      have h2 : r ⟨i.castSucc⟩ = r ⟨Fin.last k⟩ := by
        rw [hrE, ← h, Equiv.apply_symm_apply]
      exact (Fin.castSucc_lt_last i).ne (congrArg ULift.down (r.injective h2))
    obtain ⟨c, hc⟩ : ∃ c, E.symm (r ⟨i.castSucc⟩) = Sum.inl c := by
      rcases hE : E.symm (r ⟨i.castSucc⟩) with c | ⟨⟩
      · exact ⟨c, rfl⟩
      · exact absurd hE hne
    refine ⟨(t.val c).2, ?_⟩
    have h3 := hval (Sum.inl c)
    have hidx : (r.trans (eJ.symm.trans E).symm).symm (Sum.inl c) = ⟨i.castSucc⟩ := by
      have hE1 : E (Sum.inl c) = r ⟨i.castSucc⟩ := (E.symm_apply_eq.mp hc).symm
      change r.symm (E (eJ.symm (Sum.inl c))) = _
      have hJ1 : eJ.symm (Sum.inl c) = Sum.inl c := rfl
      rw [hJ1, hE1, Equiv.symm_apply_apply]
    rw [hidx] at h3
    exact h3.symm
  · intro d hd
    have h3 := hval (Sum.inr (ey PUnit.unit))
    have hidx : (r.trans (eJ.symm.trans E).symm).symm (Sum.inr (ey PUnit.unit)) = ⟨Fin.last k⟩ := by
      change r.symm (E (eJ.symm (Sum.inr (ey PUnit.unit)))) = _
      have hJ1 : eJ.symm (Sum.inr (ey PUnit.unit)) = Sum.inr PUnit.unit := by
        exact congrArg Sum.inr (Subsingleton.elim (α := PUnit.{u+1}) _ _)
      rw [hJ1, ← hrE, Equiv.symm_apply_apply]
    rw [hidx] at h3
    have h4 : f2.onVertex PUnit.unit (y.incl.onVertex PUnit.unit d) =
        f2.onVertex PUnit.unit (y.val (ey PUnit.unit)).2 := hd.trans h3
    exact hout d ((f2.onVertex PUnit.unit).injective h4)

end
end AEC
