/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sTiedOfIsolatedMixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sToLevel
public import LeanPool.AbstractElementaryCategoricity.Section6.GaloisCrossLevel

/-!
- result: Lemma 7.2 (second assertion, "Moreover" clause, mixed-level form), arbitrary working
  scheme: the competitor read over `A`
- source: source/openai-tex/build/sections/07-isolation.tex:41-43
- step: a competitor `q''` over `B` with the prescribed marginal on `u` (`tp(u/B)`) and the same
  diagram over the pushed fragment `f Z` is, read over `A`, the type `q` (2812 "tp(u'/A) = p and
  D(u', c', Z) = D(u, c, Z) ⇒ q' = q", applied over `A`).
- plan (steps (a)-(c) of the single-model `infra_72_mixed_level`): (a) the marginal over `A`:
  restrict the marginal identity over `B` along `f` and chain with `hExt` (cross-level
  transitivity `infra_79s_galois_trans`); (b) the diagram over `Z`: `hExt` and the hypothesis on
  `f Z`; (c) a level-`ν` copy of the read competitor (`infra_713s_level_copy`) is identified with
  `q` by the isolation of `q`, and the identification is carried to the read competitor by the
  testing theorem across levels (`infra_79s_id_testing`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Marginals of a Galois identification (any scheme; single-model `infra_72_sgt_marginal`). -/
theorem infra_72s_sgt_marginal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {A : W.Object ν hν}
    {t1 t2 : TupleOver K S W hν A} {ι : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) {uIdx cIdx : Type u} (E : ι ≃ uIdx ⊕ cIdx) :
    SameGaloisType (t1.marginal (e1.trans E)) (t2.marginal (e2.trans E))
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun k => hv (E.symm (Sum.inl k))⟩

/-- Restriction of a Galois identification along a base arrow (any scheme). -/
theorem infra_72s_sgt_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    {t1 t2 : TupleOver K S W hν B} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict f hf) (t2.restrict f hf) e1 e2 := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  exact congrArg (fun φ => φ.comp (f.onVertex v)) (hcomm v)

/-- Diagram equality transported along pointwise equal lists (any scheme). -/
theorem infra_72s_dEq_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {α : Type u} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {hν : ν ∈ W.eligible} {X : W.Object μ hμ} {Y : W.Object ν hν}
    {xs xs' : α → Occurrence K S (W.asSystem hμ X)}
    {ys ys' : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (hx : ∀ t, xs t = xs' t)
    (hy : ∀ t, ys t = ys' t) : W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  have e1 : xs = xs' := funext hx
  have e2 : ys = ys' := funext hy
  subst e1
  subst e2
  exact h

theorem infra_72s_mi_over_A {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
        {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
        ν ≤ μ → ν ∈ T → μ ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsIsolatingFragment q e Z →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        ∀ (q'' : TupleOver K S W hμ B) (e'' : q''.idx ≃ uIdx ⊕ cIdx), q''.ν = μ →
          SameGaloisType (qB.marginal (eB.symm.trans e)) (q''.marginal e'')
            (Equiv.refl uIdx) (Equiv.refl uIdx) →
          W.DiagramEq (X := qB.host) (Y := q''.host)
            (alignJoint (eB.symm.trans e) (typeJoint (p := qB) (General.pushParams f Z)))
            (alignJoint e'' (typeJoint (p := q'') (General.pushParams f Z))) →
          SameGaloisType q (q''.restrict f hf) (e.trans e''.symm) (Equiv.refl _) := by
  classical
  obtain ⟨T1, hT1, hGT⟩ := infra_79s_galois_trans W hW R hR
  have hR1 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T2, hT2, hIT⟩ := infra_79s_id_testing W hW T1 hR1
  refine ⟨T2, EligibleSubclass.trans hT2 hT1, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e wι Z hνμ hνT hμT hidx hqν hBν hZ hExt
    q'' e'' hν'' hMargB hDEW
  have hν1 : ν ∈ T1 := hT2.1 hνT
  have hμ1 : μ ∈ T1 := hT2.1 hμT
  let qA : TupleOver K S W hν A := q''.restrict f hf
  have hνinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  have hUC : #(uIdx ⊕ cIdx) < ν := by rw [← Cardinal.mk_congr e]; exact hidx
  have huν : #uIdx < ν := by
    refine lt_of_le_of_lt ?_ hUC
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact le_self_add
  have hqAidx : #qA.idx < ν := by
    change #q''.idx < ν
    rw [Cardinal.mk_congr e'']
    exact hUC
  have hqBidx : #qB.idx < ν := by rw [← Cardinal.mk_congr eB]; exact hidx
  have hbnd : ∀ {β : Type u}, #β < ν → #((uIdx ⊕ cIdx) ⊕ β) < ν := fun hβ => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hνinf hUC hβ
  -- (a) the marginal over `A`
  have m1 : SameGaloisType (q.marginal e) ((qB.restrict f hf).marginal (eB.symm.trans e))
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
    have h := infra_72s_sgt_marginal hExt (eB.symm.trans e)
    have hE : eB.trans (eB.symm.trans e) = e := by
      ext k
      simp
    rw [hE] at h
    exact h
  have m2 : SameGaloisType ((qB.restrict f hf).marginal (eB.symm.trans e)) (qA.marginal e'')
      (Equiv.refl uIdx) (Equiv.refl uIdx) :=
    infra_72s_sgt_restrict f hf hMargB
  have hMargA : SameGaloisType (q.marginal e) (qA.marginal e'')
      (Equiv.refl uIdx) (Equiv.refl uIdx) :=
    hGT ν μ hν1 hμ1 hν hμ hνμ A (q.marginal e) ((qB.restrict f hf).marginal (eB.symm.trans e))
      (qA.marginal e'') (Equiv.refl uIdx) (Equiv.refl uIdx) (Equiv.refl uIdx) hBν
      (by change q.ν ≤ μ; rw [hqν]; exact hνμ) hν''.le huν m1 m2
  -- (b) the diagram over `Z`
  have hWA : W.DiagramEq (X := q.host) (Y := q''.host)
      (alignJoint e (typeJoint (p := q) Z)) (alignJoint e'' (typeJoint (p := qA) Z)) := by
    have hs : #(qB.idx ⊕ wι) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hνinf hqBidx hZ.1
    have d0 := infra_79s_diagramEq_of_sameGalois hExt Z (by rw [hqν]; exact hs)
      (by change #(qB.idx ⊕ wι) < qB.ν; rw [hBν]; exact hs.trans_le hνμ)
    let E : qB.idx ⊕ wι ≃ (uIdx ⊕ cIdx) ⊕ wι :=
      Equiv.sumCongr (eB.symm.trans e) (Equiv.refl wι)
    have d1 := (W.diagram_reindex q.host qB.host E _ _).mp d0
    have d2 := infra_72s_dEq_congr d1
      (xs' := alignJoint e (typeJoint (p := q) Z))
      (ys' := alignJoint (eB.symm.trans e) (typeJoint (p := qB) (General.pushParams f Z)))
      (fun b => by
        cases b with
        | inl k =>
          simp only [E, alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
        | inr j => rfl)
      (fun b => by cases b <;> rfl)
    have d3 := W.diagram_trans _ _ _ _ _ _ d2 hDEW
    exact infra_72s_dEq_congr d3 (fun _ => rfl) (fun b => by cases b <;> rfl)
  -- (c) a level-`ν` copy of the read competitor
  obtain ⟨r', er, rr, hr'ν, hrr, hRel⟩ := infra_713s_level_copy hW qA hqAidx.le
  have hTr : ∀ {β : Type u} (Y : β → Occurrence K S (W.asSystem hν A)), #β < ν →
      W.DiagramEq (X := r'.host) (Y := q''.host)
        (alignJoint (er.trans e'') (typeJoint (p := r') Y))
        (alignJoint e'' (typeJoint (p := qA) Y)) := by
    intro β Y hβ
    have hb := hbnd hβ
    have d := W.diagram_preserved r'.host qA.host rr hrr
      (alignJoint (er.trans e'') (typeJoint (p := r') Y)) (by rw [hr'ν]; exact hb)
      (by change _ < q''.ν; rw [hν'']; exact hb.trans_le hνμ)
    refine infra_72s_dEq_congr d (fun _ => rfl) (fun b => ?_)
    rcases b with k | j
    · have h2 := hRel.2 (er.symm (e''.symm k))
      have h3 : qA.val (er (er.symm (e''.symm k))) = qA.val (e''.symm k) :=
        congrArg qA.val (Equiv.apply_symm_apply er _)
      exact (h3.symm.trans h2).symm
    · have h1 := hRel.1 (Y j).1 (Y j).2
      exact congrArg (Sigma.mk (Y j).1) h1
  have hRq : SameGaloisType r' qA er (Equiv.refl qA.idx) := by
    have h := infra_713s_sameGalois_pull hrr hRel (SameGaloisType.refl qA)
    exact h
  have hMr : SameGaloisType (q.marginal e) (r'.marginal (er.trans e''))
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
    have h := infra_72s_sgt_marginal (SameGaloisType.symm hRq) e''
    exact hGT ν μ hν1 hμ1 hν hμ hνμ A (q.marginal e) (qA.marginal e'')
      (r'.marginal (er.trans e'')) (Equiv.refl uIdx) (Equiv.refl uIdx) (Equiv.refl uIdx) hν''
      (by change q.ν ≤ μ; rw [hqν]; exact hνμ) (by change r'.ν ≤ μ; rw [hr'ν]; exact hνμ)
      huν hMargA h
  have hWr : W.DiagramEq (X := q.host) (Y := r'.host)
      (alignJoint e (typeJoint (p := q) Z)) (alignJoint (er.trans e'') (typeJoint (p := r') Z)) :=
    W.diagram_trans _ _ _ _ _ _ hWA (W.diagram_symm _ _ _ _ (hTr Z hZ.1))
  have hSameR := hZ.2 r' (er.trans e'') hr'ν hMr hWr
  -- the identification carried to the read competitor (testing theorem across levels)
  obtain ⟨τ0, hτ0, hTest⟩ := hIT ν μ hνT hμT hν hμ hνμ (#qA.idx) hqAidx
  let E : qA.idx ≃ q.idx := e''.trans e.symm
  have hQ := hTest A qA q E hν'' hqν le_rfl (fun {β} Y hβ => by
    have hβν : #β < ν := hβ.trans_lt hτ0
    have hb := hbnd hβν
    have dS := infra_79s_diagramEq_of_sameGalois hSameR Y
      (by rw [hqν]; exact hb)
      (by rw [hr'ν]; exact hb)
    have dQ := W.diagram_trans _ _ _ _ _ _ dS (hTr Y hβν)
    let G : (uIdx ⊕ cIdx) ⊕ β ≃ q.idx ⊕ β := Equiv.sumCongr e.symm (Equiv.refl β)
    have dR := W.diagram_symm _ _ _ _ ((W.diagram_reindex q.host q''.host G _ _).mp dQ)
    refine infra_72s_dEq_congr dR (fun b => ?_) (fun b => ?_)
    · rcases b with k | j
      · rfl
      · rfl
    · rcases b with k | j
      · simp only [G, alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.symm_symm, Equiv.symm_apply_apply]
      · rfl)
  exact SameGaloisType.unswap_refl (SameGaloisType.symm hQ)

end
end AEC
