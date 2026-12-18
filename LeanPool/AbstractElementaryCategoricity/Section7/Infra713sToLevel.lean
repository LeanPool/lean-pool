/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: a plain finite tied product of finite factors, read on a level-`μ` copy, is a level
  product (every partial product at the level of the base)
- excerpt: aec.tex 3075 "The finite projections of a free lift are the free lifts of the finite
  projections, by Proposition 6.12. They are therefore the required products of the lifted marginal
  types." (Proposition 6.12 applies to the level products; aec.tex 2664, Cor 6.7: "Types of tuples
  of length less than ν over A obtained in a larger object are actual ν-types".)
- note: piece of `infra_713s_lift_proj`; any-scheme port of `infra_712_finiteProduct_toLevel`
  (`AEC/Section7/Lemma712Products.lean`). Every partial product is replaced by a level-`μ` copy
  with an arrow back to its host (mixed downward closure, Definition 5.2(2)); Galois
  identifications pull back along that arrow inside the same amalgam, so no cross-level
  transitivity is used. Label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB
  DECOMPOSITION).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace General

/-- `h` carries the host of `p₁` into the host of `p₂` over the base, matching the tuples
along `e` (any scheme; the single-model form is `infra78HostRel`). -/
def HostRel713 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {B : W.Object μ hμ}
    (p₁ p₂ : TupleOver K S W hμ B)
    (h : SystemArrow K S (W.asSystem p₁.hν p₁.host) (W.asSystem p₂.hν p₂.host))
    (e : p₁.idx ≃ p₂.idx) : Prop :=
  (∀ v x, h.onVertex v (p₁.incl.onVertex v x) = p₂.incl.onVertex v x) ∧
  ∀ k, p₂.val (e k) = h.mapOcc (p₁.val k)

end General

/-- Galois identifications pull back along a host relation (one amalgam, no transitivity;
any scheme). -/
theorem infra_713s_sameGalois_pull {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t' t s : TupleOver K S W hμ A}
    {r : SystemArrow K S (W.asSystem t'.hν t'.host) (W.asSystem t.hν t.host)}
    (hr : W.permitted (X := t'.host) (Y := t.host) r)
    {e : t'.idx ≃ t.idx} (hR : General.HostRel713 t' t r e) {ι : Type u}
    {e1 : t.idx ≃ ι} {e2 : s.idx ≃ ι} (h : SameGaloisType t s e1 e2) :
    SameGaloisType t' s (e.trans e1) e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := h
  refine ⟨ρ, hρ, top, SystemArrow.comp r f1, f2, W.comp r f1 hr hf1, hf2, fun v => ?_,
    fun i => ?_⟩
  · rw [← hc v]
    ext x
    change f1.onVertex v (r.onVertex v (t'.incl.onVertex v x)) = _
    rw [hR.1 v x]; rfl
  · rw [← hv i]
    have hk := hR.2 (e.symm (e1.symm i))
    rw [Equiv.apply_symm_apply] at hk
    change (⟨(t'.val (e.symm (e1.symm i))).1, f1.onVertex _ (r.onVertex _
      (t'.val (e.symm (e1.symm i))).2)⟩ : Occurrence K S _) = _
    rw [hk]; rfl

/-- A level-`μ` copy with an arrow back to the host (mixed downward closure; any scheme). -/
theorem infra_713s_level_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} (t : TupleOver K S W hμ A) (hidx : #t.idx ≤ μ) :
    ∃ (t' : TupleOver K S W hμ A) (e : t'.idx ≃ t.idx)
      (r : SystemArrow K S (W.asSystem t'.hν t'.host) (W.asSystem t.hν t.host)),
      t'.ν = μ ∧ W.permitted (X := t'.host) (Y := t.host) r ∧ General.HostRel713 t' t r e := by
  classical
  have hdown : HasMixedDownward W := hW.2.1
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : μ ≤ t.ν := by
      have a := W.vertex_card hμ A v
      have b := W.vertex_card t.hν t.host v
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (t.incl.onVertex v).injective).trans b.le)
    have hb : #(Occurrence K S (W.asSystem hμ A) ⊕ t.idx) ≤ μ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add (General.cardOcc A) hidx).trans
        (add_eq_self (W.eligible_infinite _ hμ)).le
    obtain ⟨Y, j, hj, hjr⟩ :=
      hdown.downward t.hν hμ t.host _ (Sum.elim t.incl.mapOcc t.val) hle hb
    obtain ⟨f, hf, hfj⟩ := General.factorImage t.incl j t.incl_arrow hj (fun a => hjr (.inl a))
    choose b hb using fun i => hjr (.inr i)
    refine ⟨⟨μ, hμ, Y, f, hf, t.idx, b⟩, Equiv.refl _, j, rfl, hj, fun w x => ?_, fun k => ?_⟩
    · rw [← hfj]; rfl
    · exact hb k
  · refine ⟨⟨μ, hμ, A, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), t.idx,
      fun i => (hv ⟨(t.val i).1⟩).elim⟩, Equiv.refl _, t.incl, rfl, t.incl_arrow,
      fun w => (hv ⟨w⟩).elim, fun k => (hv ⟨(t.val k).1⟩).elim⟩

/-- Tied products pull back along a host relation of the joint (any scheme). -/
theorem infra_713s_productTied_pull_joint {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p q j j' : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ j.idx}
    {r : SystemArrow K S (W.asSystem j'.hν j'.host) (W.asSystem j.hν j.host)}
    (hr : W.permitted (X := j'.host) (Y := j.host) r)
    {eJ : j'.idx ≃ j.idx} (hR : General.HostRel713 j' j r eJ) (h : General.IsProductTied p q j e) :
    General.IsProductTied p q j' (e.trans eJ.symm) := by
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h
  refine ⟨x, ex, hS, y, ey, hT, ?_⟩
  exact infra_713s_sameGalois_pull hr hR hJ

/-- Tied products pull back along a host relation of the first factor (any scheme). -/
theorem infra_713s_productTied_pull_left {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p p' q j : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ j.idx}
    {r : SystemArrow K S (W.asSystem p'.hν p'.host) (W.asSystem p.hν p.host)}
    (hr : W.permitted (X := p'.host) (Y := p.host) r)
    {ep : p'.idx ≃ p.idx} (hR : General.HostRel713 p' p r ep) (h : General.IsProductTied p q j e) :
    General.IsProductTied p' q j ((Equiv.sumCongr ep (Equiv.refl _)).trans e) := by
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h
  refine ⟨x, ep.trans ex, infra_713s_sameGalois_pull hr hR hS, y, ey, hT, ?_⟩
  have heq : ((Equiv.sumCongr ep (Equiv.refl q.idx)).trans e).symm.trans
      (Equiv.sumCongr (ep.trans ex) ey) = e.symm.trans (Equiv.sumCongr ex ey) := by
    ext k
    rcases hk : e.symm k with a | b <;> simp [hk]
  rw [heq]
  exact hJ

/-- **Plain finite tied products of finite factors are level products on level copies (any
scheme).** -/
theorem infra_713s_finite_to_level {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} :
    ∀ (n : ℕ) (b : Fin n → TupleOver K S W hμ A),
      (∀ i, Finite (b i).idx) →
      ∀ (j : TupleOver K S W hμ A) (E : (Σ i, (b i).idx) ≃ j.idx),
      General.IsFiniteProductTied n b j E →
      ∀ (j' : TupleOver K S W hμ A) (eJ : j'.idx ≃ j.idx)
        (r : SystemArrow K S (W.asSystem j'.hν j'.host) (W.asSystem j.hν j.host)),
        W.permitted (X := j'.host) (Y := j.host) r → General.HostRel713 j' j r eJ →
        General.IsFiniteProductTiedLevel n b j' (E.trans eJ.symm)
  | 0, _, _, _, _, h, _, eJ, _, _, _ => ⟨fun k => h.false (eJ k)⟩
  | n + 1, b, hb, j, E, h, j', eJ, r, hr, hR => by
    obtain ⟨left, El, hL, e, hP, h1, h2⟩ := h
    have hfin : Finite left.idx := by
      have : Finite (Σ i : Fin n, (b i.castSucc).idx) := by
        have := fun i : Fin n => hb i.castSucc
        exact inferInstance
      exact Finite.of_equiv _ El
    obtain ⟨left', eL, rL, hν, hrL, hRL⟩ := infra_713s_level_copy hW left
      ((Cardinal.lt_aleph0_of_finite _).le.trans (W.eligible_infinite _ hμ))
    have hIH : General.IsFiniteProductTiedLevel n (fun i => b i.castSucc) left'
        (El.trans eL.symm) :=
      infra_713s_finite_to_level hW n (fun i => b i.castSucc) (fun i => hb _) left El hL left'
        eL rL hrL hRL
    have hP1 : General.IsProductTied left' (b (Fin.last n)) j
        ((Equiv.sumCongr eL (Equiv.refl _)).trans e) :=
      infra_713s_productTied_pull_left (p := left) (p' := left') (q := b (Fin.last n)) (j := j)
        (e := e) hrL hRL hP
    have hP2 : General.IsProductTied left' (b (Fin.last n)) j'
        (((Equiv.sumCongr eL (Equiv.refl _)).trans e).trans eJ.symm) :=
      infra_713s_productTied_pull_joint (p := left') (q := b (Fin.last n)) (j := j) (j' := j')
        (e := (Equiv.sumCongr eL (Equiv.refl _)).trans e) hr hR hP1
    refine ⟨left', El.trans eL.symm, hν, hIH,
      ((Equiv.sumCongr eL (Equiv.refl _)).trans e).trans eJ.symm, hP2, fun i k => ?_, fun k => ?_⟩
    · change eJ.symm (E ⟨i.castSucc, k⟩) = eJ.symm (e (Sum.inl (eL (eL.symm (El ⟨i, k⟩)))))
      rw [Equiv.apply_symm_apply, h1]
    · change eJ.symm (E ⟨Fin.last n, k⟩) = eJ.symm (e (Sum.inr k))
      rw [h2]

end
end AEC
