/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedTrans

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:792-795
- step: restricting the base of a tied product along g : X → A, when the second factor over A is
  tied free from X.
- excerpt: aec.tex 4478 "The base-change rule of Proposition 6.12, together with the freeness of
  a_n over V_n from X, gives that a_n and d have product over X."
- note: proved (Dec 15): restrict the realization x of p along g (Galois equality restricts, by
  associativity of composition); the free factor is free over X by infra_79s_tied_trans. REPAIR OF
  STUB DECOMPOSITION: the hypothesis Nonempty S.Vertex (so that the level of the host of x is at
  least μ, W.vertex_card) is discharged in the assembly by the scheme face of G_L (a vertex for the
  empty label).
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along
  aec.tex 4470-4478. REPAIR OF ENGLISH PROOF: see infra_11_12_fb_swap; this is the restriction
  step, by transitivity of tied free lifts (`infra_79s_tied_trans`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A tied product over A restricts to a tied product over X when the second factor is tied
free over A from X (aec.tex 4478). -/
theorem infra_11_12_fb_descend {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) (hS : Nonempty S.Vertex) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X A : W.Object μ hμ)
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
        (hg : W.permitted (X := X) (Y := A) g)
        (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsTiedFreeMixed g (q.restrict g hg) q (Equiv.refl _) →
        General.IsProductTied p q joint e →
        General.IsProductTied (p.restrict g hg) (q.restrict g hg) (joint.restrict g hg) e := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro μ hμT hμ X A g hg p q joint e hp hq hj hpi hqi hqfree hprod
  obtain ⟨x, ex, hpx, y, ey, hfree, hjx⟩ := hprod
  have hres : ∀ {I : Type u} (t1 t2 : TupleOver K S W hμ A) (e1 : t1.idx ≃ I) (e2 : t2.idx ≃ I),
      SameGaloisType t1 t2 e1 e2 → SameGaloisType (t1.restrict g hg) (t2.restrict g hg) e1 e2 := by
    rintro I t1 t2 e1 e2 ⟨ρ, hρ, top, f1, f2, h1, h2, h3, h4⟩
    refine ⟨ρ, hρ, top, f1, f2, h1, h2, fun v => ?_, h4⟩
    change (f1.onVertex v).comp ((t1.incl.onVertex v).comp (g.onVertex v)) =
      (f2.onVertex v).comp ((t2.incl.onVertex v).comp (g.onVertex v))
    rw [← FirstOrder.Language.Embedding.comp_assoc, h3 v, FirstOrder.Language.Embedding.comp_assoc]
  have hle : μ ≤ x.ν := by
    obtain ⟨v⟩ := hS
    have a := W.vertex_card hμ A v
    have b := W.vertex_card x.hν x.host v
    have h1 := Cardinal.mk_le_of_injective (x.incl.onVertex v).injective
    exact (a.symm.trans_le h1).trans_eq b
  refine ⟨x.restrict g hg, ex, hres p x ex (Equiv.refl _) hpx, y, ey, ?_, ?_⟩
  · exact infra_79s_tied_trans hW g hg x.incl x.incl_arrow (q.restrict g hg) q y (Equiv.refl _) ey
      le_rfl hle hqfree hfree
  · obtain ⟨ρ, hρ, top, f1, f2, h1, h2, h3, h4⟩ := hjx
    refine ⟨ρ, hρ, top, f1, f2, h1, h2, fun v => ?_, fun i => by rcases i with i | i <;> exact h4 _⟩
    change (f1.onVertex v).comp ((joint.incl.onVertex v).comp (g.onVertex v)) =
      (f2.onVertex v).comp ((y.incl.onVertex v).comp ((x.incl.onVertex v).comp (g.onVertex v)))
    have h3v : (f1.onVertex v).comp (joint.incl.onVertex v) =
        (f2.onVertex v).comp ((y.incl.onVertex v).comp (x.incl.onVertex v)) := h3 v
    rw [← FirstOrder.Language.Embedding.comp_assoc, h3v]
    rfl

end
end AEC
