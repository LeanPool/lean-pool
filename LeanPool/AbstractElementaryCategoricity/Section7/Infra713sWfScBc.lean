/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfScPair
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sBaseChange

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor: free base change of the product x ⊗ b_i from A to M_i
- excerpt: aec.tex 3060 "The induction hypothesis applied to this tuple says that its joint type
  over M_i is free from A. Products lift freely by Proposition 6.12; hence x and b_i still have
  product over M_i."; 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B."
- note: piece of `infra_713s_wf_sc_prod`; general-scheme counterpart of
  `infra_711_succ_base_change` (`infra_612s_base_change`). Proved (Dec 8): verbatim port; freeness
  of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt i0`; free lift by Theorem 6.10
  `infra_610s_exist`; Proposition 6.12 base change `infra_612s_base_change` (joints taken as their
  own copies); `infra_711_tiedFree_base_equiv` is `infra_79s_tiedFreeMixed_left_congr`. Not a
  repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Products are insensitive to a propositional change of the two inclusions (any scheme; port
of `infra_711_isProductTied_incl_congr`). -/
theorem infra_713s_isProductTied_incl_congr {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {H : W.Object ν hν}
    {incl incl' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν H)}
    {hi : W.permitted (X := A) (Y := H) incl}
    {hi' : W.permitted (X := A) (Y := H) incl'} {idx : Type u}
    {val : idx → Occurrence K S (W.asSystem hν H)}
    (q : TupleOver K S W hμ A)
    {val2 : idx ⊕ q.idx → Occurrence K S (W.asSystem hν H)}
    (h1 : incl = incl')
    (h : General.IsProductTied (⟨ν, hν, H, incl, hi, idx, val⟩ : TupleOver K S W hμ A)
      q (⟨ν, hν, H, incl, hi, idx ⊕ q.idx, val2⟩ : TupleOver K S W hμ A) (Equiv.refl _)) :
    General.IsProductTied (⟨ν, hν, H, incl', hi', idx, val⟩ : TupleOver K S W hμ A)
      q (⟨ν, hν, H, incl', hi', idx ⊕ q.idx, val2⟩ : TupleOver K S W hμ A)
      (Equiv.refl _) := by
  subst h1; exact h

/-- **Lemma 7.11, successor: free base change (scheme).** -/
theorem infra_713s_wf_sc_bc (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ]
          (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ) (h : (i0 : WithTop L.δ) ⋖ j), C.FreeAt i0 →
          ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            C.freeAt x (i0 : WithTop L.δ) →
            C.freeAt (infra713sPairUp C x i0) (i0 : WithTop L.δ) →
            General.IsProductTied
              ((x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)).restrict
                (C.step h.le) (C.step_arrow h.le))
              (General.infra75MarkOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (General.infra75JointOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hex0⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbc⟩ := infra_612s_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ A L _ _ _ C _ i0 j h hF x hfin hxν hprod hFx hFxb
  have hfinI : Finite (L.indexAt i0) := L.finite_each i0
  have hfinS : Finite (Σ _s : Fin 1, L.indexAt i0) := infra_711_finite_sigma1 hfinI
  rcases x with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  have hfinx : Finite idx := hfin
  have hlt' : ∀ (α : Type u), Finite α → #α < ν := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  set x : TupleOver K S W hμ (C.stage ⊤) := ⟨ν, hν, H, xi, hxi, idx, val⟩
    with hxdef
  let ix1 : Fin 1 → L.δ := fun _ => i0
  have hinj : Function.Injective ix1 := fun a b _ => Subsingleton.elim a b
  have hprodA := hprod 1 ix1 hinj (fun _ => h.lt)
  let s0 := C.step (le_top : (i0 : WithTop L.δ) ≤ ⊤)
  let sj := C.step (le_top : j ≤ ⊤)
  let sij := C.step h.le
  have hs : ∀ v a, sj.onVertex v (sij.onVertex v a) = s0.onVertex v a := fun v a =>
    congrArg (fun e => e a) (C.step_comp h.le le_top v)
  let pB := x.restrict s0 (C.step_arrow _)
  let jB := (infra713sPairUp C x i0).restrict s0 (C.step_arrow _)
  have hIncl : SystemArrow.comp (C.into ⊤) xi = SystemArrow.comp (C.into i0)
    (SystemArrow.comp s0 xi) := by
    apply SystemArrow.ext; intro v; ext a
    change xi.onVertex v ((C.into ⊤).onVertex v a) = xi.onVertex v (s0.onVertex v ((C.into
      i0).onVertex v a))
    rw [← C.into_step (le_top : (i0 : WithTop L.δ) ≤ ⊤) v]; rfl
  have hprodA' : General.IsProductTied (pB.restrict (C.into i0) (C.into_arrow _))
    (C.selectionOver x 1 ix1)
      (jB.restrict (C.into i0) (C.into_arrow _)) (Equiv.refl _) :=
    infra_713s_isProductTied_incl_congr (C.selectionOver x 1 ix1) hIncl hprodA
  -- the mark side: `tp(bᵢ/Mᵢ)` free from `A`, pushed into `x`'s host and reindexed
  let bT := asTuple s0 (C.step_arrow _) (C.mark i0 ⊤ (WithTop.coe_lt_top i0))
  have hfree : General.IsTiedFree (C.into (i0 : WithTop L.δ)) (bT.restrict (C.into i0)
    (C.into_arrow _))
      bT (Equiv.refl _) := hF
  have hIμ : #(L.indexAt i0) < ν := hlt' _ inferInstance
  have hpush := infra_75s_target_push (C.into (i0 : WithTop L.δ))
    (bT.restrict (C.into i0) (C.into_arrow _)) hIμ bT (Equiv.refl _) rfl xi hxi hfree
  let qB0 : TupleOver K S W hμ (C.stage (i0 : WithTop L.δ)) :=
    ⟨ν, hμ, H, SystemArrow.comp s0 xi, W.comp s0 xi (C.step_arrow _) hxi,
      L.indexAt i0, fun k => xi.mapOcc (C.mark i0 ⊤ (WithTop.coe_lt_top i0) k)⟩
  have hpush' : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ))
      (bT.restrict (C.into i0) (C.into_arrow _)) qB0 (Equiv.refl _) := hpush
  let sel := C.selectionOver x 1 ix1
  let φ : sel.idx ≃ L.indexAt i0 :=
    { toFun := fun p => p.2
      invFun := fun k => ⟨0, k⟩
      left_inv := by
        rintro ⟨a, k⟩
        obtain rfl : a = 0 := Subsingleton.elim a 0
        rfl
      right_inv := fun _ => rfl }
  have hα : ∀ {ι : Type u}, #ι < ν → #(L.indexAt i0 ⊕ ι) < ν := fun hι => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) hIμ hι
  have hQ : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ)) sel qB0 (φ.trans (Equiv.refl _))
    := by
    refine infra_79s_tiedFreeMixed_left_congr (C.into (i0 : WithTop L.δ))
      (q := bT.restrict (C.into i0) (C.into_arrow _)) (q' := sel) (qB := qB0) (Equiv.refl _) φ
      hpush' ?_
    intro ι Z hι
    have d := W.diagram_preserved (C.stage ⊤) H xi hxi
      (fun t => typeJoint (p := bT.restrict (C.into i0) (C.into_arrow _)) Z (Sum.map φ id t))
      (by
        have : Finite sel.idx := hfinS
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) (hlt' _ inferInstance) hι)
      (by
        have : Finite sel.idx := hfinS
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) (hlt' _ inferInstance) hι)
    refine W.diagram_symm _ _ _ _ (infra_613s_diagramEq_of_eq d (fun t => rfl) ?_)
    rintro (k | z)
    · rfl
    · change (⟨(Z z).1, xi.onVertex (Z z).1 (s0.onVertex (Z z).1 ((C.into i0).onVertex (Z z).1 (Z
      z).2))⟩ :
          Occurrence K S (W.asSystem hμ H)) =
        ⟨(Z z).1, xi.onVertex (Z z).1 ((C.into ⊤).onVertex (Z z).1 (Z z).2)⟩
      rw [← C.into_step (le_top : (i0 : WithTop L.δ) ≤ ⊤) (Z z).1]
      rfl
  -- the product over `Mᵢ`: a tied free lift of the mark over `x`'s host
  have hselσ : #sel.idx < ν := by
    have : Finite sel.idx := hfinS
    exact hlt' _ inferInstance
  have hxσ : #(pB.restrict (C.into i0) (C.into_arrow _)).idx < ν := hlt' _ hfinx
  obtain ⟨y, ey, hyν, -, hyT⟩ :=
    Hex0 ν ν m1 m1 hμ hμ le_rfl (B := H) pB.incl pB.incl_arrow qB0 rfl hIμ
  have hprodB : General.IsProductTied pB qB0 (pB.join y) (Equiv.sumCongr (Equiv.refl _) ey) := by
    refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hyT, ?_⟩
    have hh : (Equiv.sumCongr (Equiv.refl pB.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pB.idx) ey) = Equiv.refl (pB.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact hh ▸ SameGaloisType.refl (pB.join y)
  have Sbc := Hbc ν m2 hμ A (pB.restrict (C.into i0) (C.into_arrow _)) sel rfl rfl
    hxσ hselσ ν m2 hμ le_rfl (C.stage (i0 : WithTop L.δ)) (C.into i0) (C.into_arrow _)
    (jB.restrict (C.into i0) (C.into_arrow _)) (Equiv.refl _) pB qB0 jB (pB.join y)
    (Equiv.refl _) (φ.trans (Equiv.refl _)) (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) ey)
    hprodA' hFx hQ hFxb hprodB rfl rfl rfl jB (pB.join y) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyν
  rw [Equiv.refl_trans, Equiv.refl_trans] at Sbc
  -- transport to the displayed tuples over `Mᵢ`
  have hinc : ∀ v a, sj.onVertex v (sij.onVertex v a) = s0.onVertex v a := hs
  refine ⟨pB, Equiv.refl _, ?_, y, ey, ?_, ?_⟩
  · have hperm := W.structural_iso H H (SystemArrow.refl _) (W.isStructIso_refl H)
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, ?_, fun _ => rfl⟩
    intro v
    ext a
    change xi.onVertex v (sj.onVertex v (sij.onVertex v a)) = xi.onVertex v (s0.onVertex v a)
    rw [hinc]
  · have hD : ∀ {ι : Type u} (Z : ι → Occurrence K S
        (W.asSystem hμ (C.stage (i0 : WithTop L.δ)))), #ι < ν →
        W.DiagramEq (X := H) (Y := H)
          (typeJoint (p := General.infra75MarkOver sij (C.step_arrow h.le)
            (x.restrict sj (C.step_arrow _)) (C.mark i0 j h.lt)) Z)
          (fun t => typeJoint (p := qB0) Z (Sum.map (Equiv.refl _) id t)) := by
      intro ι Z _
      refine infra_613s_diagramEq_of_eq (W.diagram_refl H
        (fun t => typeJoint (p := qB0) Z (Sum.map (Equiv.refl _) id t))) ?_ (fun t => rfl)
      rintro (k | z)
      · change xi.mapOcc (C.mark i0 ⊤ _ k) = xi.mapOcc (sj.mapOcc (C.mark i0 j h.lt k))
        exact (congrArg xi.mapOcc (C.mark_step i0 h.lt le_top k)).symm
      · change (⟨(Z z).1, xi.onVertex (Z z).1 (s0.onVertex (Z z).1 (Z z).2)⟩ :
            Occurrence K S (W.asSystem hμ H)) =
          ⟨(Z z).1, xi.onVertex (Z z).1 (sj.onVertex (Z z).1 (sij.onVertex (Z z).1 (Z z).2))⟩
        rw [hinc]
    exact infra_79s_tiedFreeMixed_left_congr pB.incl (q := qB0)
      (q' := General.infra75MarkOver sij (C.step_arrow h.le)
        (x.restrict sj (C.step_arrow _)) (C.mark i0 j h.lt)) (qB := y) ey (Equiv.refl _) hyT hD
  · obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := Sbc
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, ?_, ?_⟩
    · intro v
      have hv' := hc v
      have he : (General.infra75JointOver sij (C.step_arrow h.le) (x.restrict sj (C.step_arrow _))
          (C.mark i0 j h.lt)).incl.onVertex v = jB.incl.onVertex v := by
        ext a
        change xi.onVertex v (sj.onVertex v (sij.onVertex v a)) = xi.onVertex v (s0.onVertex v a)
        rw [hinc]
      rw [he]
      exact hv'
    · rintro (k | w)
      · exact hv (Sum.inl k)
      · have hw := hv (Sum.inr ⟨0, ey.symm w⟩)
        have hJv : (General.infra75JointOver sij (C.step_arrow h.le)
          (x.restrict sj (C.step_arrow _))
            (C.mark i0 j h.lt)).val (Sum.inr (ey.symm w)) =
            jB.val (Sum.inr ⟨0, ey.symm w⟩) := by
          change xi.mapOcc (sj.mapOcc (C.mark i0 j h.lt (ey.symm w))) =
            xi.mapOcc (C.mark i0 ⊤ _ (ey.symm w))
          exact congrArg xi.mapOcc (C.mark_step i0 h.lt le_top _)
        have hYv : (Sum.inr (ey (ey.symm w)) : pB.idx ⊕ y.idx) = Sum.inr w := by
          rw [Equiv.apply_symm_apply]
        change (⟨_, f1.onVertex _ ((General.infra75JointOver sij (C.step_arrow h.le)
            (x.restrict sj (C.step_arrow _)) (C.mark i0 j h.lt)).val (Sum.inr (ey.symm w))).2⟩ :
              Occurrence K S (W.asSystem hρ top)) =
          ⟨_, f2.onVertex _ ((pB.join y).val (Sum.inr w)).2⟩
        rw [hJv, ← hYv]
        exact hw

end
end AEC
