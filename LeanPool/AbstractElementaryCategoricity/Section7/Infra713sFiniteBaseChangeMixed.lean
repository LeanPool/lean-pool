/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sFiniteBaseChange

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: base change of level finite products across levels: tied free lifts from level `ν` to a
  larger level `μ` of the factors and of a level finite product form a level finite product over
  the receiving base
- excerpt: aec.tex 2733 "(p ⊗ q)^B = p_B ⊗ q^B"; aec.tex 3075 "Applying witnessed uniqueness at the
  receiving base proves the first assertion, including its mixed-level interpretation."
- proof: the binary case is `infra_612s_base_change` (Proposition 6.12, already stated across
  levels `ν ≤ μ`) as in `infra_713s_product_base_change`; the finite case by induction on the
  number of factors, the partial product lifted by Theorem 6.10 (`infra_610s_exist`, across
  levels).
- note: interpretation (not a repair): the mixed-level form of `infra_713s_finite_base_change`,
  piece of `infra_713s_lift_proj_mixed`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Binary base change across levels `ν ≤ μ` (port of `infra_713s_product_base_change`). -/
theorem infra_713s_product_base_change_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {X : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
        (_hf : W.permitted (X := X) (Y := B) f)
        (p q j : TupleOver K S W hν X) (e : p.idx ⊕ q.idx ≃ j.idx),
        p.ν = ν → q.ν = ν → j.ν = ν → #p.idx < ν → #q.idx < ν →
        General.IsProductTied p q j e →
        ∀ (pB qB jB : TupleOver K S W hμ B) (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx)
          (eJ : j.idx ≃ jB.idx),
          pB.ν = μ → qB.ν = μ → jB.ν = μ →
          General.IsTiedFreeMixed f p pB eP → General.IsTiedFreeMixed f q qB eQ →
          General.IsTiedFreeMixed f j jB eJ →
          General.IsProductTied pB qB jB ((Equiv.sumCongr eP eQ).symm.trans (e.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbc⟩ := infra_612s_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν μ ⟨n1, n2⟩ ⟨m1, m2⟩ hν hμ hνμ X B f hf p q j e hp hq hj hpν hqν hP pB qB jB eP eQ eJ
    hpB hqB hjB hTP hTQ hTJ
  have hpBT : pB.ν ∈ T1 := by rw [hpB]; exact m1
  have hqBμ : #qB.idx < μ := (Cardinal.mk_congr eQ).symm.trans_lt (hqν.trans_le hνμ)
  obtain ⟨y, ey, hyν, -, hTy⟩ :=
    Hex μ pB.ν m1 hpBT hμ pB.hν hpB.ge pB.incl pB.incl_arrow qB hqB hqBμ
  have hyμ : y.ν = μ := hyν.trans hpB
  have hP' : General.IsProductTied pB qB (pB.join y) (Equiv.sumCongr (Equiv.refl pB.idx) ey) := by
    refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hTy, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl pB.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pB.idx) ey) = Equiv.refl (pB.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (pB.join y)
  have H := Hbc ν n2 hν X p q hp hq hpν hqν μ m2 hμ hνμ B f hf j e pB qB jB (pB.join y)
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

/-- **Base change of level finite products across levels `ν ≤ μ` (any scheme).** -/
theorem infra_713s_finite_base_change_mixed {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {X : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
        (_hf : W.permitted (X := X) (Y := B) f)
        (n : ℕ) (b : Fin n → TupleOver K S W hν X), (∀ i, (b i).ν = ν ∧ Finite (b i).idx) →
        ∀ (j : TupleOver K S W hν X) (E : (Σ i, (b i).idx) ≃ j.idx),
        j.ν = ν → General.IsFiniteProductTiedLevel n b j E →
        ∀ (bB : Fin n → TupleOver K S W hμ B) (eB : ∀ i, (b i).idx ≃ (bB i).idx),
          (∀ i, (bB i).ν = μ) → (∀ i, General.IsTiedFreeMixed f (b i) (bB i) (eB i)) →
          ∀ (jB : TupleOver K S W hμ B) (eJ : j.idx ≃ jB.idx),
          jB.ν = μ → General.IsTiedFreeMixed f j jB eJ →
          General.IsFiniteProductTiedLevel n bB jB
            ((Equiv.sigmaCongrRight eB).symm.trans (E.trans eJ)) := by
  obtain ⟨T1, h1, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbin⟩ := infra_713s_product_base_change_mixed W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν μ ⟨n1, n2⟩ ⟨m1, m2⟩ hν hμ hνμ X B f hf n
  have hfinlt : ∀ (α : Type u), Finite α → #α < ν := fun α _ =>
    (Cardinal.lt_aleph0_of_finite α).trans_le (W.eligible_infinite _ hν)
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
      Hex ν μ n1 m1 hν hμ hνμ f hf left hlν (hfinlt _ hfinL)
    have IH := ih (fun i => b i.castSucc) (fun i => hb _) left El hlν hL
      (fun i => bB i.castSucc) (fun i => eB i.castSucc) (fun i => hbB _) (fun i => hT _)
      leftB eL hLν hTL
    have hlast := hb (Fin.last n)
    have := hlast.2
    have hPB := Hbin ν μ n2 m2 hν hμ hνμ f hf left (b (Fin.last n)) j e hlν hlast.1 hj
      (hfinlt _ hfinL) (hfinlt _ inferInstance) hP leftB (bB (Fin.last n)) jB eL (eB _) eJ hLν
      (hbB _) hjB hTL (hT _) hJ
    refine ⟨leftB, _, hLν, IH, _, hPB, fun i k => ?_, fun k => ?_⟩
    · change eJ (E ⟨i.castSucc, (eB i.castSucc).symm k⟩) =
        eJ (e (Sum.inl (eL.symm (eL (El ⟨i, (eB i.castSucc).symm k⟩)))))
      exact congrArg eJ ((h1 i _).trans (by rw [eL.symm_apply_apply]))
    · exact congrArg eJ (h2 ((eB (Fin.last n)).symm k))

end
end AEC
