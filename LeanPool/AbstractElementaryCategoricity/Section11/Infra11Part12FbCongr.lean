/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbSourceCongr
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbSwap

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/06-calculus.tex:574-576
- step: a tied product depends only on the Galois types of its factors and of the joint.
- excerpt: aec.tex 2688 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all
  choices."; 4470 "the tuple d and every a_i retain their actual positions in U. Equivalently, the
  witnessing-chain amalgamation may retain all of these data in a common extension."
- note: proved (Dec 15): free lift y2 of q' over the host of p (general_theorem_6_10_scheme); y2 is
  a tied free lift of q too (infra_11_12_fb_source_congr), so p.join y2 is a product of p and q;
  the uniqueness clause of general_proposition_6_12_scheme identifies it with joint', and the
  product of p', q' is witnessed by the realization p and the lift y2. REPAIR OF STUB
  DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. Used to read the
  product computed in the common extension of the witnessing chain back on the tuples hosted in U.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Tied products are invariant under Galois-type equality of the factors and the joint
(aec.tex 2688, 4470). -/
theorem infra_11_12_fb_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q joint p' q' joint' : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
        (e' : p'.idx ⊕ q'.idx ≃ joint'.idx) (ep : p.idx ≃ p'.idx) (eq : q.idx ≃ q'.idx)
        (ej : joint.idx ≃ joint'.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → p'.ν = μ → q'.ν = μ → joint'.ν = μ →
        #p.idx < μ → #q.idx < μ →
        SameGaloisType p p' ep (Equiv.refl _) → SameGaloisType q q' eq (Equiv.refl _) →
        SameGaloisType joint joint' ej (Equiv.refl _) →
        e.trans ej = (Equiv.sumCongr ep eq).trans e' →
        General.IsProductTied p q joint e → General.IsProductTied p' q' joint' e' := by
  obtain ⟨T6, h6, H6, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T12, h12, H12⟩ := general_proposition_6_12_scheme W hW T5 hT5
  refine ⟨T6 ∩ T12, EligibleSubclass.inter h6 h12, ?_⟩
  intro μ hμT hμ A p q joint p' q' joint' e e' ep eq ej hp hq hj hp' hq' hj' hpi hqi hgp hgq hgj
    hcomp hprod
  -- (a) a free lift y2 of q' over the host of p (Theorem 6.10, level μ)
  have hpT : p.ν ∈ T6 := by rw [hp]; exact hμT.1
  have hq'i : #q'.idx < μ := (Cardinal.mk_congr eq).symm.trans_lt hqi
  obtain ⟨y2, ey2, hy2, -, hfree⟩ :=
    H6 μ p.ν hμT.1 hpT hμ p.hν hp.symm.le p.incl p.incl_arrow q' hq' hq'i
  -- (b) y2 is also a tied free lift of q (same Galois type)
  have hfreeq : General.IsTiedFreeMixed p.incl q y2 (eq.trans ey2) :=
    infra_11_12_fb_source_congr p.incl q q' y2 eq ey2 hqi hgq hfree
  -- (c) p.join y2 is a product of p and q; uniqueness of products (Proposition 6.12)
  have hprod2 : General.IsProductTied p q (p.join y2)
      (Equiv.sumCongr (Equiv.refl _) (eq.trans ey2)) := by
    refine ⟨p, Equiv.refl _, SameGaloisType.refl p, y2, eq.trans ey2, hfreeq, ?_⟩
    refine fbs_congr ?_ rfl (SameGaloisType.refl (p.join y2))
    exact (Equiv.symm_trans_self _).symm
  obtain ⟨-, Huniq, -⟩ := H12 μ hμT.2 hμ A p q hp hq hpi hqi
  have S0 := Huniq joint (p.join y2) e (Equiv.sumCongr (Equiv.refl _) (eq.trans ey2)) hprod hprod2
    joint' (p.join y2) ej.symm (Equiv.refl _) hgj.swap_refl (SameGaloisType.refl _) hj'
    (hy2.trans hp)
  -- (d) read the product on p', q': realization p, free lift y2
  refine ⟨p, ep.symm, hgp.swap_refl.symm, y2, ey2, hfree, ?_⟩
  have S1 := fbs_reindex S0 (Equiv.sumCongr (Equiv.refl p.idx) (eq.trans ey2))
  refine fbs_congr ?_ ?_ S1
  · ext z
    have h1 := congrArg (fun φ : p.idx ⊕ q.idx ≃ joint'.idx => φ.symm z) hcomp
    simp only [Equiv.symm_trans_apply] at h1
    simp only [Equiv.trans_apply]
    rw [h1]
    rcases e'.symm z with a | b
    · simp
    · simp
  · rw [Equiv.refl_trans]
    exact Equiv.symm_trans_self _

end
end AEC
