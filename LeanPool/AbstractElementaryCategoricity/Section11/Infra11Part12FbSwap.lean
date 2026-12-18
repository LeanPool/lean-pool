/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralTheorem6Part10Scheme
public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralProposition6Part12Scheme

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/06-calculus.tex:576-577
- step: symmetry of tied products: if p and q have product joint over A, then q and p have the same
  joint with the coordinates swapped.
- excerpt: aec.tex 2688 "Binary products are symmetric, with the indicated permutation of
  coordinates."; 4478 "gives that a_n and d have product over X"
- note: proved (Dec 15): realize q by itself, take the free lift of p over its host
  (general_theorem_6_10_scheme), and compare with the given joint by the symmetry clause of
  general_proposition_6_12_scheme.
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along
  aec.tex 4470-4478. REPAIR OF ENGLISH PROOF (with fb_descend): the paper cites the base-change
  rule (p ⊗ q)^B = p_B ⊗ q^B; as formalized (`infra_612s_base_change`) it needs both factors to be
  free lifts over B, and tp(d/V_n) is not one. The descent from V_n to X instead swaps the factors
  (this node), restricts the base along X → V_n using that a_n is tied free over V_n from X
  (fb_descend), and swaps back.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem fbs_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} {I J : Type u}
    {t1 t2 : TupleOver K S W hμ A} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) (σ : I ≃ J) :
    SameGaloisType t1 t2 (e1.trans σ) (e2.trans σ) := by
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, h3, h4⟩ := h
  exact ⟨ρ, hρ, top, f1, f2, h1, h2, h3, fun j => h4 (σ.symm j)⟩

theorem fbs_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} {I : Type u}
    {t1 t2 : TupleOver K S W hμ A} {e1 e1' : t1.idx ≃ I} {e2 e2' : t2.idx ≃ I}
    (h1 : e1 = e1') (h2 : e2 = e2') (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType t1 t2 e1' e2' := by
  subst h1; subst h2; exact h

/-- Symmetry of tied binary products for a fixed joint (aec.tex 2688). -/
theorem infra_11_12_fb_swap {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsProductTied p q joint e →
        General.IsProductTied q p joint ((Equiv.sumComm _ _).trans e) := by
  obtain ⟨T6, h6, H6, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T12, h12, H12⟩ := general_proposition_6_12_scheme W hW T5 hT5
  refine ⟨T6 ∩ T12, EligibleSubclass.inter h6 h12, ?_⟩
  intro μ hμT hμ A p q joint e hp hq hj hpi hqi hprod
  -- a free lift of p over the host of q
  have hqT : q.ν ∈ T6 := by rw [hq]; exact hμT.1
  obtain ⟨qB, eB, hqB, -, hfree⟩ :=
    H6 μ q.ν hμT.1 hqT hμ q.hν hq.symm.le q.incl q.incl_arrow p hp hpi
  have hprod2 : General.IsProductTied q p (q.join qB) (Equiv.sumCongr (Equiv.refl _) eB) := by
    refine ⟨q, Equiv.refl _, SameGaloisType.refl q, qB, eB, hfree, ?_⟩
    refine fbs_congr ?_ rfl (SameGaloisType.refl (q.join qB))
    exact (Equiv.symm_trans_self _).symm
  obtain ⟨-, -, Hsym, -⟩ := H12 μ hμT.2 hμ A p q hp hq hpi hqi
  have S0 := Hsym joint (q.join qB) e (Equiv.sumCongr (Equiv.refl _) eB) hprod hprod2 joint
    (q.join qB) (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hj
    (hqB.trans hq)
  refine ⟨q, Equiv.refl _, SameGaloisType.refl q, qB, eB, hfree, ?_⟩
  have S1 := fbs_reindex S0
    ((((Equiv.refl _).trans (Equiv.sumCongr (Equiv.refl q.idx) eB).symm).trans
      (Equiv.sumComm _ _)).symm)
  refine fbs_congr ?_ ?_ S1
  · ext x
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.refl_apply, Equiv.refl_symm,
      Equiv.symm_symm, Equiv.sumComm_symm]
  · exact Equiv.self_trans_symm _

end
end AEC
