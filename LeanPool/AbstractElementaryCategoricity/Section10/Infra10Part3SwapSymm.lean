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
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreePoint

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/06-calculus.tex:573-578
- step: bridge step (d): for tied products `(tp(v) ⊗ p) ⊗ p` of coded tuples at level λ₀,
  exchanging the last two coordinates keeps the Galois type over the coded copy of M₀ (Proposition
  6.12 clauses 2–4 at level λ₀).
- excerpt: aec.tex 2688 (Proposition 6.12) "The joint type of $ (x, y) $ over $ A $, denoted $ p
  \otimes q $, is independent of all choices. Binary products are symmetric, with the indicated
  permutation of coordinates. Finite products associate, are permutation invariant, and commute
  with coordinate projections."; 3963 "These definitions do not depend on the section. ... Products
  are permutation invariant, so independence is a property of the underlying finite set."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (d) of `infra_10_3_swap_tail`. Plan:
  `(tp(v) ⊗ p) ⊗ p = tp(v) ⊗ (p ⊗ p)` (clause 4), `p ⊗ p` symmetric (clause 3), independence of
  choices (clause 2). `proposition_6_12` hides its tail; λ₀ lies in the tail of its proof for σ =
  ℵ₀ (`lamClosed_wide_lt`), so the fill uses the level form behind it. No paper statement changes.
  Proved (Dec 15): `p ⊗ p` at level λ₀ (`infra_612_tied_exists_witness_aux`), its symmetry
  (`infra_612_tied_symm_copies`) makes it a product also for the swapped coordinate map
  (`infra_612_isProductTied_copy`); associativity (`infra_612_tied_assoc_copies`) once per
  coordinate map identifies `(tp(v) ⊗ p) ⊗ p` with the same `tp(v) ⊗ (p ⊗ p)`, and
  `SameGaloisType.trans_via` gives the swap; σ = ℵ₀, `lamClosed_rec0`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_symm (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (iS : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
      K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq)
        m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
    ∀ (k : ℕ) (v : Fin k → S.carrier) (y z : S.carrier)
      (p : TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hD0.2.1
        (SMObject.ofModel D.M0 D.inM0 D.card_eq)), p.ν = D.lam0 → #p.idx ≤ ℵ₀ →
    ∀ (E1 : ULift.{u} (Fin k) ⊕ p.idx ≃ ULift.{u} (Fin (k + 1)))
      (E2 : ULift.{u} (Fin (k + 1)) ⊕ p.idx ≃ ULift.{u} (Fin (k + 1 + 1))),
      (∀ i, E1 (Sum.inl i) = ⟨i.down.castSucc⟩) → (∀ j, E1 (Sum.inr j) = ⟨Fin.last k⟩) →
      (∀ i, E2 (Sum.inl i) = ⟨i.down.castSucc⟩) → (∀ j, E2 (Sum.inr j) = ⟨Fin.last (k + 1)⟩) →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i =>
        (SMObject.ofModelEquiv S hS hSc) (v i.down))) p (pointsOver K D hD0 iS trivial (idx :=
        ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α :=
        fun _ => S.carrier) v y) i.down))) E1 →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i =>
        (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ =>
        S.carrier) v y) i.down))) p (pointsOver K D hD0 iS trivial (idx :=
        ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α :=
          fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v y) z) i.down))) E2 →
      SameGaloisType (pointsOver K D hD0 iS trivial (idx :=
        ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α :=
          fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v z) y) i.down))) (pointsOver K
            D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i =>
            (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α :=
            fun _ => S.carrier) v y) z) i.down)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  intro S hS hSc fS iS hfS hiS k v y z p hpν hpσ E1 E2 hE1l hE1r hE2l hE2r h1 h2
  have hμ : D.lam0 ∈ (singleModelDataOfCategorical K).eligible := hD0.2.1
  have hrec : D.lam0 ∈ recursionClosedLevels (singleModelDataOfCategorical K) ℵ₀ :=
    lamClosed_rec0 K D hD0
  have hσμ : Order.succ ℵ₀ ≤ D.lam0 := Order.succ_le_of_lt hD0.1
  have hfin : ∀ n : ℕ, #(ULift.{u} (Fin n)) ≤ ℵ₀ := fun n => Cardinal.mk_le_aleph0
  -- p ⊗ p at level λ₀
  obtain ⟨yy, ey, hyν, -, hpp⟩ := infra_612_tied_exists_witness_aux
    (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec hσμ hpν p.hν p.host p.incl
    p.incl_arrow p.idx p.val p hpν hpσ
  let ep : p.idx ⊕ p.idx ≃ (p.join yy).idx := Equiv.sumCongr (Equiv.refl p.idx) ey
  have hpp' : IsProductTied p p (p.join yy) ep := hpp
  have hppσ : #(p.join yy).idx ≤ ℵ₀ := by
    change #(p.idx ⊕ yy.idx) ≤ ℵ₀
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le le_rfl hpσ ((Cardinal.mk_congr ey).symm.trans_le hpσ)
  -- symmetry of p ⊗ p (Proposition 6.12, binary symmetry)
  have hSym := infra_612_tied_symm_copies (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec
    hσμ p p hpν hpν hpσ hpσ _ _ _ _ hpp' hpp' (p.join yy) (p.join yy) (Equiv.refl _)
    (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hyν hyν
  have hSym2 := infra_612_sameGalois_trans_equiv hSym ep
  simp only [Equiv.refl_trans, Equiv.symm_trans_self] at hSym2
  have hpp2 := infra_612_isProductTied_copy (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec
    hσμ p p hpν hpν hpσ hpσ _ _ hpp' (p.join yy) _ hSym2 hyν
  obtain ⟨yJ, eyJ, hyJν, -, hJ⟩ := infra_612_tied_exists_witness_aux
    (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec hσμ (rfl : D.lam0 = D.lam0) hμ
    (SMObject.ofModel S hS hSc) iS trivial (ULift.{u} (Fin k))
    (fun i => (SMObject.ofModel S hS hSc).occ ((SMObject.ofModelEquiv S hS hSc) (v i.down)))
    (p.join yy) hyν hppσ
  let t1 := (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i =>
    (SMObject.ofModelEquiv S hS hSc) (v i.down)))
  let t2 := (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i =>
    (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v y) i.down)))
  let t3 := (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i =>
    (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α :=
    fun _ => S.carrier) v y) z) i.down)))
  let J := t1.join yJ
  let eJ : t1.idx ⊕ (p.join yy).idx ≃ J.idx := Equiv.sumCongr (Equiv.refl _) eyJ
  have hJ' : IsProductTied t1 (p.join yy) J eJ := hJ
  have h1' : IsProductTied t1 p t2 E1 := h1
  have h2' : IsProductTied t2 p t3 E2 := h2
  have A1 := infra_612_tied_assoc_copies (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec
    hσμ t1 p p rfl hpν hpν (hfin k) hpσ hpσ t2 (p.join yy) t3 J E1 ep E2 eJ h1' h2' hpp' hJ' rfl
      hyν t3 J
    (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyJν
  have A2 := infra_612_tied_assoc_copies (singleModelDataOfCategorical K) ℵ₀ le_rfl hμ hrec
    hσμ t1 p p rfl hpν hpν (hfin k) hpσ hpσ t2 (p.join yy) t3 J E1 _ E2 eJ h1' h2' hpp2 hJ' rfl
      hyν t3 J
    (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyJν
  simp only [Equiv.refl_trans] at A1 A2
  let α : t3.idx ≃ t1.idx ⊕ (p.idx ⊕ p.idx) :=
    E2.symm.trans ((E1.symm.sumCongr (Equiv.refl p.idx)).trans (Equiv.sumAssoc t1.idx p.idx p.idx))
  let β1 : J.idx ≃ t1.idx ⊕ (p.idx ⊕ p.idx) := eJ.symm.trans ((Equiv.refl t1.idx).sumCongr ep.symm)
  let sw : t1.idx ⊕ (p.idx ⊕ p.idx) ≃ t1.idx ⊕ (p.idx ⊕ p.idx) :=
    (Equiv.refl t1.idx).sumCongr (Equiv.sumComm p.idx p.idx)
  have A1' : SameGaloisType t3 J α β1 := A1
  have hβ2 : eJ.symm.trans
      ((Equiv.refl t1.idx).sumCongr (ep.trans ((ep.symm.trans (Equiv.sumComm p.idx p.idx)).trans
        ep).symm).symm)
      = β1.trans sw := by
    ext x
    simp [β1, sw, Function.comp_def]
  rw [hβ2] at A2
  have A2' : SameGaloisType t3 J α (β1.trans sw) := A2
  have B1 := infra_612_sameGalois_trans_equiv
    (infra_612_sameGalois_trans_equiv A1' sw) (β1.trans sw).symm
  have B2 := infra_612_sameGalois_trans_equiv A2' (β1.trans sw).symm
  simp only [Equiv.self_trans_symm] at B1 B2
  have G := SameGaloisType.trans_via B1 B2.symm ℵ₀ le_rfl hD0.1 (hfin _) hrec rfl hyJν rfl
  -- the swap of the last two coordinates
  let σs : t3.idx ≃ t3.idx :=
    Equiv.swap (⟨(Fin.last k).castSucc⟩ : ULift.{u} (Fin (k + 1 + 1))) ⟨Fin.last (k + 1)⟩
  have f1l : ∀ j : Fin k, E1.symm ⟨j.castSucc⟩ = Sum.inl ⟨j⟩ := fun j => by
    rw [Equiv.symm_apply_eq, hE1l]
  have f1r : ∀ j0 : p.idx, E1.symm ⟨Fin.last k⟩ = Sum.inr j0 := fun j0 => by
    rw [Equiv.symm_apply_eq, hE1r]
  have f2l : ∀ j : Fin (k + 1), E2.symm ⟨j.castSucc⟩ = Sum.inl ⟨j⟩ := fun j => by
    rw [Equiv.symm_apply_eq, hE2l]
  have f2r : ∀ j0 : p.idx, E2.symm ⟨Fin.last (k + 1)⟩ = Sum.inr j0 := fun j0 => by
    rw [Equiv.symm_apply_eq, hE2r]
  obtain ⟨j0⟩ : Nonempty p.idx := by
    rcases hc : E1.symm ⟨Fin.last k⟩ with a | j0
    · exfalso
      have h := E1.apply_symm_apply ⟨Fin.last k⟩
      rw [hc, hE1l] at h
      exact (Fin.castSucc_lt_last a.down).ne (congrArg ULift.down h)
    · exact ⟨j0⟩
  have hαs : ∀ i, α (σs i) = sw (α i) := by
    rintro ⟨i⟩
    refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j => ?_) i') i
    · have hs : σs ⟨Fin.last (k + 1)⟩ = ⟨(Fin.last k).castSucc⟩ := Equiv.swap_apply_right _ _
      rw [hs]
      change Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx)
        (E2.symm _)) =
        Sum.map id Sum.swap (Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm
          (Equiv.refl p.idx) (E2.symm _)))
      simp [f2l, f2r j0, f1r j0]
      rfl
    · have hs : σs ⟨(Fin.last k).castSucc⟩ = ⟨Fin.last (k + 1)⟩ := Equiv.swap_apply_left _ _
      rw [hs]
      change Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx)
        (E2.symm _)) =
        Sum.map id Sum.swap (Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm
          (Equiv.refl p.idx) (E2.symm _)))
      simp [f2l, f2r j0, f1r j0]
      rfl
    · have hs : σs ⟨j.castSucc.castSucc⟩ = ⟨j.castSucc.castSucc⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          exact (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ (congrArg ULift.down h))
        · intro h
          exact (Fin.castSucc_lt_last j.castSucc).ne (congrArg ULift.down h)
      rw [hs]
      change Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx)
        (E2.symm _)) =
        Sum.map id Sum.swap (Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm
          (Equiv.refl p.idx) (E2.symm _)))
      simp [f2l, f1l]
      rfl
  have G' : SameGaloisType t3 t3 σs.symm (Equiv.refl _) := by
    convert G using 2
    ext i
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
    rw [Equiv.eq_symm_apply]
    have hss : σs.symm i = σs i := rfl
    rw [hss]
    exact hαs i
  have hval : ∀ i, t3.val (σs.symm.symm i) = ((pointsOver K D hD0 iS trivial (idx :=
    ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α :=
    fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v z) y) i.down)))).val i := by
    rintro ⟨i⟩
    simp only [Equiv.symm_symm]
    change (SMObject.ofModel S hS hSc).occ _ = (SMObject.ofModel S hS hSc).occ _
    congr 2
    refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j => ?_) i') i
    · have hs : σs ⟨Fin.last (k + 1)⟩ = ⟨(Fin.last k).castSucc⟩ := Equiv.swap_apply_right _ _
      rw [hs]
      simp
    · have hs : σs ⟨(Fin.last k).castSucc⟩ = ⟨Fin.last (k + 1)⟩ := Equiv.swap_apply_left _ _
      rw [hs]
      simp
    · have hs : σs ⟨j.castSucc.castSucc⟩ = ⟨j.castSucc.castSucc⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          exact (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ (congrArg ULift.down h))
        · intro h
          exact (Fin.castSucc_lt_last j.castSucc).ne (congrArg ULift.down h)
      rw [hs]
      simp
  rcases G' with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
  have h := hv i
  rw [hval i] at h
  exact h

end
end AEC
