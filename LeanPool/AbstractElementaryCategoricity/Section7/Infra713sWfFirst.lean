/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfDefs
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sTiedRestrict

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, first stage: the claim at the first stage M_0 = A
- excerpt: aec.tex 3060 "Induct on the stage."; 3053 "A witnessing chain is a continuous chain
  (M_i)_{i ≤ δ} of objects, with M_0 = A"
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `claim_first`
  (`infra_711_tiedFree_of_bijective`). Proved (Dec 8): the single-model proof is scheme-generic and
  is ported verbatim as `infra_713s_tiedFree_of_bijective` (any scheme). Not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Tied freeness along a vertexwise bijective arrow (any scheme).** Port of
`infra_711_tiedFree_of_bijective`: read the query through the inverse of the arrow. -/
theorem infra_713s_tiedFree_of_bijective {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hbij : ∀ v, Function.Bijective (f.onVertex v))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B) :
    General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  intro seq ι Z Z0 hκI hι hιμ hmove
  let Z' : ι → Occurrence K S (W.asSystem hμ A) :=
    fun t => ⟨(Z t).1, Function.surjInv (hbij (Z t).1).2 (Z t).2⟩
  have hZ' : ∀ t, (⟨(Z' t).1, f.onVertex (Z' t).1 (Z' t).2⟩ :
      Occurrence K S (W.asSystem hμ B)) = Z t := by
    intro t
    change (⟨(Z t).1, f.onVertex (Z t).1 (Function.surjInv (hbij (Z t).1).2 (Z t).2)⟩ :
      Occurrence K S (W.asSystem hμ B)) = Z t
    exact Sigma.ext rfl (heq_of_eq (Function.surjInv_eq (hbij (Z t).1).2 (Z t).2))
  have hb0 := seq.few_exceptions Z0 hι
  have hb1 := seq.few_exceptions Z' hι
  have hex : ∃ i, W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0) ∧
      W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z') (seqJoint (seq.family i) Z') := by
    by_contra hno
    have hsub : (Set.univ : Set seq.κIndex) ⊆
        {i | ¬ W.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0)} ∪
        {i | ¬ W.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q.restrict f hf) Z') (seqJoint (seq.family i) Z')} := by
      intro i _
      by_cases h0 : W.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0)
      · exact Or.inr fun h1 => hno ⟨i, h0, h1⟩
      · exact Or.inl h0
    have hc := (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
    rw [Cardinal.mk_univ] at hc
    have hτ : #ι + ℵ₀ ≤ seq.τ + ℵ₀ := add_le_add hι le_rfl
    have h2 : #seq.κIndex ≤ seq.τ + ℵ₀ :=
      hc.trans ((add_le_add (hb0.trans hτ) (hb1.trans hτ)).trans
        (Cardinal.add_eq_self ((le_add_left le_rfl : ℵ₀ ≤ seq.τ + ℵ₀))).le)
    exact absurd hκI (not_lt.2 h2)
  obtain ⟨i, h0, h1⟩ := hex
  have hmv := hmove i
  have hidx : #q.idx < μ := infra_78s_idx_lt_of_seq (q := q.restrict f hf) seq hκI
  have hsum : #(q.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let ys := seqJoint (seq.family i) Z'
  have h2 := W.diagram_preserved A B f hf ys hsum hsum
  have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
      Occurrence K S (W.asSystem hμ B))) =
      seqJoint (fun j => (⟨(seq.family i j).1,
        f.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem hμ B))) Z := by
    funext t
    cases t with
    | inl a => rfl
    | inr t => exact hZ' t
  rw [hpush] at h2
  have hJ : typeJoint (p := q.restrict f hf) Z' =
      General.infra612Anchored (Equiv.refl (q.restrict f hf).idx) q.incl q.val Z := by
    funext t
    cases t with
    | inl a => rfl
    | inr t =>
      change (⟨(Z' t).1, q.incl.onVertex (Z' t).1 (f.onVertex (Z' t).1 (Z' t).2)⟩ :
        Occurrence K S _) = ⟨(Z t).1, q.incl.onVertex (Z t).1 (Z t).2⟩
      have := hZ' t
      rw [← this]
  have key := W.diagram_trans _ _ _ _ _ _ h0
    (W.diagram_trans _ _ _ _ _ _ hmv
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ h2)
        (W.diagram_symm _ _ _ _ h1)))
  exact hJ ▸ key

/-- **Lemma 7.11, first stage (scheme).** -/
theorem infra_713s_wf_first {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {L : TupleList W hμ X} [LinearOrder L.δ]
    (C : General.TiedListPreChain L) (j : WithTop L.δ) (hmin : ∀ k, j ≤ k) : C.Claim j :=
  fun _ _ _ _ => infra_713s_tiedFree_of_bijective (C.into j) (C.first j hmin) (C.into_arrow j) _

end
end AEC
