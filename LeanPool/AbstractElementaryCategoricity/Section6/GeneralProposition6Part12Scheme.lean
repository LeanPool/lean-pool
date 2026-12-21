/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sIndep
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sSymm
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sAssoc
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sPerm
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sProj
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sBaseChange

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme, across eligible
  levels
- step: Proposition 6.12 for every working scheme: existence, independence, symmetry,
  associativity, permutation invariance, projections, base change of tied products
- excerpt: aec.tex 2733 "Proposition 6.12 (Products of bounded types). For bounded types p(x), q(y)
  over A, realize p in an extension B ≥ A and then realize q^B in a further extension. The joint
  type of (x, y) over A, denoted p ⊗ q, is independent of all choices. Binary products are
  symmetric, with the indicated permutation of coordinates. Finite products associate, are
  permutation invariant, and commute with coordinate projections. Furthermore (p ⊗ q)^B = p_B ⊗
  q^B. These assertions hold across eligible levels when all originating arities and uniform
  testing costs are bounded at the smallest level."
- note: "realize q^B" = tied free lift (`General.IsTiedFreeMixed`, Theorem 6.10); products
  `General.IsProductTied` allow the realization of p and the free lift of q at any eligible levels;
  "the joint type over A" is the actual µ-type, compared on level-µ copies (2664, Cor 6.7: "Types
  of tuples of length less than ν over A obtained in a larger object are actual ν-types").
  Interpretation, not a repair; same reading as the single-model `proposition_6_12`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 6.12 (arbitrary working scheme).** -/
theorem general_proposition_6_12_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∃ (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
          General.IsProductTied p q joint e) ∧
        (∀ (j₁ j₂ : TupleOver K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx)
          (e₂ : p.idx ⊕ q.idx ≃ j₂.idx),
          General.IsProductTied p q j₁ e₁ → General.IsProductTied p q j₂ e₂ →
          ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm) (r₂.trans e₂.symm)) ∧
        (∀ (j₁ j₂ : TupleOver K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx)
          (e₂ : q.idx ⊕ p.idx ≃ j₂.idx),
          General.IsProductTied p q j₁ e₁ → General.IsProductTied q p j₂ e₂ →
          ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm)
              ((r₂.trans e₂.symm).trans (Equiv.sumComm _ _))) ∧
        (∀ (r : TupleOver K S W hμ A), r.ν = μ → #r.idx < μ →
          ∀ (pq qr j₁ j₂ : TupleOver K S W hμ A) (epq : p.idx ⊕ q.idx ≃ pq.idx)
            (eqr : q.idx ⊕ r.idx ≃ qr.idx)
            (e₁ : pq.idx ⊕ r.idx ≃ j₁.idx) (e₂ : p.idx ⊕ qr.idx ≃ j₂.idx),
            General.IsProductTied p q pq epq → General.IsProductTied pq r j₁ e₁ →
            General.IsProductTied q r qr eqr → General.IsProductTied p qr j₂ e₂ →
            pq.ν = μ → qr.ν = μ →
            ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂
              ((r₁.trans e₁.symm).trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
                (Equiv.sumAssoc _ _ _)))
              ((r₂.trans e₂.symm).trans (Equiv.sumCongr (Equiv.refl _) eqr.symm))) ∧
        (∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A), (∀ i, (b i).ν = μ ∧ #(b i).idx < μ) →
          ∀ (π : Equiv.Perm (Fin n)) (j₁ j₂ : TupleOver K S W hμ A)
            (E₁ : (Σ i, (b i).idx) ≃ j₁.idx) (E₂ : (Σ i, (b (π i)).idx) ≃ j₂.idx),
            General.IsFiniteProductTiedLevel n b j₁ E₁ →
            General.IsFiniteProductTiedLevel n (fun i => b (π i)) j₂ E₂ →
            ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans E₁.symm)
              ((r₂.trans E₂.symm).trans (Equiv.sigmaCongrLeft (β := fun i => (b i).idx) π))) ∧
        (∀ (n m : ℕ) (b : Fin n → TupleOver K S W hμ A), (∀ i, (b i).ν = μ ∧ #(b i).idx < μ) →
          ∀ (s : Fin m ↪ Fin n) (j j' : TupleOver K S W hμ A)
            (E : (Σ i, (b i).idx) ≃ j.idx) (E' : (Σ i, (b (s i)).idx) ≃ j'.idx),
            General.IsFiniteProductTiedLevel n b j E →
            General.IsFiniteProductTiedLevel m (fun i => b (s i)) j' E' →
            ∀ (jc jc' : TupleOver K S W hμ A) (r : jc.idx ≃ j.idx) (r' : jc'.idx ≃ j'.idx),
            SameGaloisType j jc (Equiv.refl j.idx) r →
            SameGaloisType j' jc' (Equiv.refl j'.idx) r' → jc.ν = μ → jc'.ν = μ →
            SameGaloisType
              (jc.reindex (fun t : (Σ i, (b (s i)).idx) => r.symm (E ⟨s t.1, t.2⟩))) jc'
              (Equiv.refl _) (r'.trans E'.symm)) ∧
        (∀ μ', μ' ∈ T → ∀ (hμ' : μ' ∈ W.eligible), μ ≤ μ' →
          ∀ (B : W.Object μ' hμ')
            (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ' B))
            (_hf : W.permitted (X := A) (Y := B) f)
            (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
            (pB qB jB jB' : TupleOver K S W hμ' B)
            (eP : p.idx ≃ pB.idx) (eQ : q.idx ≃ qB.idx) (eJ : joint.idx ≃ jB.idx)
            (e' : pB.idx ⊕ qB.idx ≃ jB'.idx),
            General.IsProductTied p q joint e →
            General.IsTiedFreeMixed f p pB eP → General.IsTiedFreeMixed f q qB eQ →
            General.IsTiedFreeMixed f joint jB eJ →
            General.IsProductTied pB qB jB' e' →
            joint.ν = μ → pB.ν = μ' → qB.ν = μ' →
            ∀ (jC jC' : TupleOver K S W hμ' B)
              (rC : jC.idx ≃ jB.idx) (rC' : jC'.idx ≃ jB'.idx),
            SameGaloisType jB jC (Equiv.refl jB.idx) rC →
            SameGaloisType jB' jC' (Equiv.refl jB'.idx) rC' → jC.ν = μ' → jC'.ν = μ' →
            SameGaloisType jC jC' ((rC.trans eJ.symm).trans e.symm)
              ((rC'.trans e'.symm).trans (Equiv.sumCongr eP.symm eQ.symm))) := by
  obtain ⟨U1, h1, H1⟩ := infra_612s_exist W hW T5 hT5
  obtain ⟨U2, h2, H2⟩ := infra_612s_indep W hW T5 hT5
  obtain ⟨U3, h3, H3⟩ := infra_612s_symm W hW T5 hT5
  obtain ⟨U4, h4, H4⟩ := infra_612s_assoc W hW T5 hT5
  obtain ⟨U5, h5, H5⟩ := infra_612s_perm W hW T5 hT5
  obtain ⟨U6, h6, H6⟩ := infra_612s_proj W hW T5 hT5
  obtain ⟨U7, h7, H7⟩ := infra_612s_base_change W hW T5 hT5
  refine ⟨U1 ∩ U2 ∩ U3 ∩ U4 ∩ U5 ∩ U6 ∩ U7,
    h1.inter h2 |>.inter h3 |>.inter h4 |>.inter h5 |>.inter h6 |>.inter h7, ?_⟩
  intro μ hμT hμ A p q hp hq hpμ hqμ
  obtain ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩ := hμT
  refine ⟨H1 μ m1 hμ A p q hp hq hpμ hqμ, H2 μ m2 hμ A p q hp hq hpμ hqμ,
    H3 μ m3 hμ A p q hp hq hpμ hqμ, H4 μ m4 hμ A p q hp hq hpμ hqμ,
    H5 μ m5 hμ A p q hp hq hpμ hqμ, H6 μ m6 hμ A p q hp hq hpμ hqμ, ?_⟩
  intro μ' hμ'T
  exact H7 μ m7 hμ A p q hp hq hpμ hqμ μ' hμ'T.2

end
end AEC
