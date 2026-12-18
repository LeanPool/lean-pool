/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sRestrictFixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sTiedOfFixed
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: the second alternative from the block restriction
- excerpt: aec.tex 2878 "Transport the inclusion A_* ≤ A along f, viewing its larger object as an
  extension B of the original base A. Transport q^1 as well. Its restriction is q because the two
  restrictions to A_* agree. Its marginal is the free lift of p. Its joint type is not free, since
  the
  unique free lift before transport was q^0, distinct from q^1. This is the second alternative."
- note: piece of `infra_73s_alt2_exists`; port of `infra_73_alt2_tied` (AltTwoTied.lean). The block
  restriction is the arrow g: A → A (A_* ≤ A composed with f: A_* ≃ A); B := A, f := g, q_B := q^1.
  Uses `infra_73s_restrict_fixed`, `infra_73s_tied_of_fixed` (for q and for its marginal p), Galois
  transitivity (`infra_79s_galois_trans`), the congruence `infra_79s_tiedFreeMixed_right_congr` and
  the
  uniqueness half of Theorem 6.10 (`infra_610s_unique`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The `u`-copies of an approximation list approximate the `u`-marginal (any scheme; port of
`ApproximationSequence.marginalSeq`, Lemma 6.9 (S3) `ApproximationSequence.subtuple_uniform`). -/
def infra73sMarginalSeq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {q : TupleOver K S W hμ A} {uIdx cIdx : Type u}
    (e : q.idx ≃ uIdx ⊕ cIdx) (seq : ApproximationSequence q) :
    ApproximationSequence (q.marginal e) where
  τ := seq.τ
  κIndex := seq.κIndex
  family i k := seq.family i (e.symm (Sum.inl k))
  concat_bounded := by
    have hρ : Function.Injective (fun k : uIdx => e.symm (Sum.inl k)) :=
      fun a b h => Sum.inl_injective (e.symm.injective h)
    exact lt_of_le_of_lt
      (mk_le_of_injective (Function.Injective.prodMap (f := id) Function.injective_id hρ))
      seq.concat_bounded
  few_exceptions := fun Z hι =>
    seq.subtuple_uniform (fun k => e.symm (Sum.inl k))
      (fun a b h => Sum.inl_injective (e.symm.injective h)) Z hι

theorem infra_73s_sgt_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι ι' : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) (k : ι ≃ ι') :
    SameGaloisType t1 t2 (e1.trans k) (e2.trans k) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun i => hval (k.symm i)⟩

theorem infra_73s_sgt_symm {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) : SameGaloisType t2 t1 e2 e1 := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  exact ⟨ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hcomm v).symm, fun i => (hval i).symm⟩

theorem infra_73s_sgt_congr_right {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {e1 : t1.idx ≃ ι} {e2 e2' : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) (h' : e2 = e2') : SameGaloisType t1 t2 e1 e2' := h' ▸ h

/-- **Prop 7.3, the second alternative from a block arrow (any scheme).** -/
theorem infra_73s_alt2_of_block {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (q' : TupleOver K S W hμ A) (e' : q'.idx ≃ uIdx ⊕ cIdx), q'.ν = μ →
          SameGaloisType (q.marginal e) (q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) →
          ¬ SameGaloisType q q' e e' →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
              Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          SameGaloisType (q.restrict g hg) (q'.restrict g hg) e e' →
        (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : TupleOver K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  classical
  obtain ⟨c1, T1, h1, H1⟩ := infra_73s_restrict_fixed W hW T5 hT5
  obtain ⟨c2, hc2, T2, h2, H2⟩ := infra_73s_tied_of_fixed W hW T5 hT5
  obtain ⟨T3, h3, H3⟩ := infra_610s_unique W hW T5 hT5
  obtain ⟨T4, h4, H4⟩ := infra_79s_galois_trans W hW T5 hT5
  refine ⟨fun σ => max (c1 σ) (c2 σ), T1 ∩ T2 ∩ T3 ∩ T4, ((h1.inter h2).inter h3).inter h4, ?_⟩
  rintro μ ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ hμ A q uIdx cIdx e hq hidx seq hc hτμ hlong q' e' hq'ν hMarg
    hneq g hg hfix hres
  have hc1 : c1 (#q.idx + ℵ₀) ≤ seq.τ := (le_max_left _ _).trans hc
  have hc2' : c2 (#q.idx + ℵ₀) ≤ seq.τ := (le_max_right _ _).trans hc
  have hρ : Function.Injective (fun k : uIdx => e.symm (Sum.inl k)) :=
    fun a b h => Sum.inl_injective (e.symm.injective h)
  have hpidx : #uIdx ≤ #q.idx := mk_le_of_injective hρ
  let eB : q.idx ≃ q'.idx := e.trans e'.symm
  have heB : eB.symm.trans e = e' := by
    ext k
    simp [eB]
  have hI : #(uIdx ⊕ cIdx) < μ := by rw [← Cardinal.mk_congr e]; exact hidx
  refine ⟨A, g, hg, q', eB, hq'ν, ?_, ?_, ?_⟩
  · -- the restriction of q^1 is q (aec.tex 2878 "Its restriction is q because the two restrictions
    -- to A_* agree")
    have h12 := H1 μ m1 hμ q hq hidx seq hc1 hτμ hlong g hg hfix
    have h12' := infra_73s_sgt_reindex h12 e
    have h13 := H4 μ μ m4 m4 hμ hμ le_rfl A q (q.restrict g hg) (q'.restrict g hg) e e e'
      hq (le_of_eq hq) (le_of_eq hq'ν) hI h12' hres
    exact infra_73s_sgt_congr_right (infra_73s_sgt_reindex h13 e'.symm) (Equiv.self_trans_symm e')
  · -- its marginal is the free lift of p (aec.tex 2878 "Its marginal is the free lift of p")
    rw [heB]
    have hTp := H2 μ m2 hμ (q.marginal e) hq (hpidx.trans_lt hidx) (infra73sMarginalSeq e seq)
      ((hc2 (add_le_add hpidx le_rfl)).trans hc2') hτμ hlong g hg
      (fun i k => hfix i (e.symm (Sum.inl k)))
    have H := infra_79s_tiedFreeMixed_right_congr g (q := q.marginal e) (qB := q.marginal e)
      (qB' := q'.marginal e') (Equiv.refl uIdx) (Equiv.refl uIdx) hTp hMarg
      (hpidx.trans_lt hidx) (le_of_eq hq.symm) (le_of_eq hq'ν.symm)
    exact H
  · -- its joint type is not free
    -- (aec.tex 2878 "since the unique free lift before transport was q^0,
    -- distinct from q^1")
    intro hT
    have hTq := H2 μ m2 hμ q hq hidx seq hc2' hτμ hlong g hg hfix
    have hU := H3 μ μ m3 m3 hμ hμ le_rfl g hg q q' q eB (Equiv.refl q.idx) hq hidx hq'ν hq hT hTq
    apply hneq
    have h1 := infra_73s_sgt_reindex (infra_73s_sgt_symm hU) e
    have hl : (Equiv.refl q.idx).symm.trans e = e := by
      ext k
      rfl
    rw [hl, heB] at h1
    exact h1

end
end AEC
