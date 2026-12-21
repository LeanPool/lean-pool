/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sBaseChange

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: base change of level finite products at one level: tied free lifts of the factors and of
  the joint form a level finite product over the receiving base
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types."; aec.tex 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B."
- note: piece of `infra_713s_lift_proj`; any-scheme port of `infra_713_finite_base_change` /
  `infra_713_productTied_base_change` (`AEC/Section7/Theorem713Products.lean`): induction on the
  number of factors, Theorem 6.10 (`infra_610s_exist`) for the lifts of the partial products and of
  the last factor over the lifted partial product, Proposition 6.12 base change
  (`infra_612s_base_change`) for the binary step. Label: interpretation (not a REPAIR OF ENGLISH
  PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Rewrite both identifications of a Galois equality. -/
theorem infra_713s_sg_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {f f' : t1.idx ≃ ι} {g g' : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 f g) (hf : f = f') (hg : g = g') : SameGaloisType t1 t2 f' g' := by
  subst hf hg; exact h

/-- **Binary base change at one level (any scheme).** -/
theorem infra_713s_product_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ B))
        (_hf : W.permitted (X := X) (Y := B) f)
        (p q j : TupleOver K S W hμ X) (e : p.idx ⊕ q.idx ≃ j.idx),
        p.ν = μ → q.ν = μ → j.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsProductTied p q j e →
        ∀ (pB qB jB : TupleOver K S W hμ B) (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx)
          (eJ : j.idx ≃ jB.idx),
          pB.ν = μ → qB.ν = μ → jB.ν = μ →
          General.IsTiedFree f p pB eP → General.IsTiedFree f q qB eQ →
          General.IsTiedFree f j jB eJ →
          General.IsProductTied pB qB jB ((Equiv.sumCongr eP eQ).symm.trans (e.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbc⟩ := infra_612s_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X B f hf p q j e hp hq hj hpμ hqμ hP pB qB jB eP eQ eJ hpB hqB hjB
    hTP hTQ hTJ
  have hpBT : pB.ν ∈ T1 := by rw [hpB]; exact m1
  have hqBμ : #qB.idx < μ := (Cardinal.mk_congr eQ).symm.trans_lt hqμ
  obtain ⟨y, ey, hyν, -, hTy⟩ :=
    Hex μ pB.ν m1 hpBT hμ pB.hν hpB.ge pB.incl pB.incl_arrow qB hqB hqBμ
  have hyμ : y.ν = μ := hyν.trans hpB
  have hP' : General.IsProductTied pB qB (pB.join y) (Equiv.sumCongr (Equiv.refl pB.idx) ey) := by
    refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hTy, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl pB.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pB.idx) ey) = Equiv.refl (pB.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (pB.join y)
  have H := Hbc μ m2 hμ X p q hp hq hpμ hqμ μ m2 hμ le_rfl B f hf j e pB qB jB (pB.join y)
    eP eQ eJ (Equiv.sumCongr (Equiv.refl pB.idx) ey) hP hTP hTQ hTJ hP' hj hpB hqB
    jB (pB.join y) (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _)
    hjB hyμ
  have H2 := infra_612s_sameGalois_trans_equiv H
    ((Equiv.sumCongr eP eQ).trans (Equiv.sumCongr (Equiv.refl pB.idx) ey))
  refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hTy, ?_⟩
  refine infra_713s_sg_congr H2 (Equiv.ext fun k => rfl) (Equiv.ext fun k => ?_)
  · change _ = k
    rcases k with a | b
    · exact congrArg Sum.inl (eP.apply_symm_apply a)
    · change Sum.inr (ey (eQ (eQ.symm (ey.symm b)))) = Sum.inr b
      rw [eQ.apply_symm_apply, ey.apply_symm_apply]

/-- **Base change of level finite products at one level (any scheme).** -/
theorem infra_713s_finite_base_change {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ B))
        (_hf : W.permitted (X := X) (Y := B) f)
        (n : ℕ) (b : Fin n → TupleOver K S W hμ X), (∀ i, (b i).ν = μ ∧ Finite (b i).idx) →
        ∀ (j : TupleOver K S W hμ X) (E : (Σ i, (b i).idx) ≃ j.idx),
        j.ν = μ → General.IsFiniteProductTiedLevel n b j E →
        ∀ (bB : Fin n → TupleOver K S W hμ B) (eB : ∀ i, (b i).idx ≃ (bB i).idx),
          (∀ i, (bB i).ν = μ) → (∀ i, General.IsTiedFree f (b i) (bB i) (eB i)) →
          ∀ (jB : TupleOver K S W hμ B) (eJ : j.idx ≃ jB.idx),
          jB.ν = μ → General.IsTiedFree f j jB eJ →
          General.IsFiniteProductTiedLevel n bB jB
            ((Equiv.sigmaCongrRight eB).symm.trans (E.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbin⟩ := infra_713s_product_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X B f hf n
  have hfinlt : ∀ (α : Type u), Finite α → #α < μ := fun α _ =>
    (Cardinal.lt_aleph0_of_finite α).trans_le (W.eligible_infinite _ hμ)
  induction n with
  | zero =>
    intro b hb j E hj h bB eB hbB hT jB eJ hjB hJ
    have : IsEmpty j.idx := h
    exact eJ.symm.isEmpty
  | succ n ih =>
    intro b hb j E hj h bB eB hbB hT jB eJ hjB hJ
    obtain ⟨left, El, hlν, hL, e, hP, h1, h2⟩ := h
    have hfinL : Finite left.idx := by
      have : Finite (Σ i : Fin n, (b i.castSucc).idx) := by
        have := fun i : Fin n => (hb i.castSucc).2
        exact inferInstance
      exact Finite.of_equiv _ El
    obtain ⟨leftB, eL, hLν, -, hTL⟩ :=
      Hex μ μ m1 m1 hμ hμ le_rfl f hf left hlν (hfinlt _ hfinL)
    have IH := ih (fun i => b i.castSucc) (fun i => hb _) left El hlν hL
      (fun i => bB i.castSucc) (fun i => eB i.castSucc) (fun i => hbB _) (fun i => hT _)
      leftB eL hLν hTL
    have hlast := hb (Fin.last n)
    have := hlast.2
    have hPB := Hbin μ m2 hμ f hf left (b (Fin.last n)) j e hlν hlast.1 hj (hfinlt _ hfinL)
      (hfinlt _ inferInstance) hP leftB (bB (Fin.last n)) jB eL (eB _) eJ hLν (hbB _) hjB
      hTL (hT _) hJ
    refine ⟨leftB, _, hLν, IH, _, hPB, fun i k => ?_, fun k => ?_⟩
    · change eJ (E ⟨i.castSucc, (eB i.castSucc).symm k⟩) =
        eJ (e (Sum.inl (eL.symm (eL (El ⟨i, (eB i.castSucc).symm k⟩)))))
      exact congrArg eJ ((h1 i _).trans (by rw [eL.symm_apply_apply]))
    · exact congrArg eJ (h2 ((eB (Fin.last n)).symm k))

end
end AEC
