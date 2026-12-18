/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralTheorem6Part10Scheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sSymm
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaMove
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sPfProduct

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: symmetry and projection give the free evaluation of x on every bounded test from Y
- excerpt: aec.tex 2904 "Symmetry and projection give the free evaluation of x on every bounded
  test c from Y."
- proof: port of `infra_75_eval_one`. Symmetry of the level-joint product (Proposition 6.12,
  `infra_612s_symm`) against `x ↾ X ⊗ (b, c)` built from a tied free lift `y` of `x ↾ X` into the
  host of `x` (Theorem 6.10, `general_theorem_6_10_scheme`) makes `x` the free side; on one
  sequence-move of the test (`infra_69s_exists_seq`, `infra_610s_ta_move`) `y` and the given lift
  `qB` answer alike.
- note: piece of `general_proposition_7_5_scheme_product_free`; general form of
  `infra_75_eval_project`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Step (iv) of Proposition 7.5(3) (any scheme).** -/
theorem infra_75s_pf_project {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X Y : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)),
        #bIdx < μ → AllDominated f hf bIdx b →
      ∀ x : TupleOver K S W hμ Y, x.ν = μ → #x.idx < μ →
        General.IsProductTied (x.restrict f hf) (General.infra75MarkOver f hf x b)
          (General.infra75JointOver f hf x b) (Equiv.refl _) →
        (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ Y)), #β < μ →
          General.IsProductTied (x.restrict f hf) (General.infra75MarkOver f hf x (Sum.elim b Z))
            (General.infra75JointOver f hf x (Sum.elim b Z)) (Equiv.refl _)) →
        (∀ (qB : TupleOver K S W hμ Y) (eB : (x.restrict f hf).idx ≃ qB.idx), qB.ν = μ →
          General.IsTiedFreeMixed f (x.restrict f hf) qB eB →
          ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ Y)), #β < μ →
            W.DiagramEq (X := qB.host) (Y := x.host)
              (General.infra612Anchored eB qB.incl qB.val Z)
              (General.infra612Anchored (Equiv.refl x.idx) x.incl x.val Z)) := by
  classical
  obtain ⟨T1, h1, H610, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T2, h2, Hsym⟩ := infra_612s_symm W hW T5 hT5
  obtain ⟨T3, h3, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨m1, m2⟩, m3⟩ hμ X Y f hf bIdx b hb hAll x0 hxν hxμ hprodb hprodZ qB eB hqBν hqB
    β Z hβ
  rcases x0 with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  let x : TupleOver K S W hμ Y := ⟨ν, hν, H, xi, hxi, idx, val⟩
  let q := x.restrict f hf
  let pc := General.infra75MarkOver f hf x (Sum.elim b Z)
  have hcμ : #(bIdx ⊕ β) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hb hβ
  obtain ⟨y, ey, hyν, -, hyT⟩ :=
    H610 ν ν m1 m1 hμ hν le_rfl (A := X) (B := H) pc.incl pc.incl_arrow q rfl hxμ
  have hprod2 : General.IsProductTied pc q (pc.join y) (Equiv.sumCongr (Equiv.refl _) ey) := by
    refine ⟨pc, Equiv.refl _, SameGaloisType.refl pc, y, ey, hyT, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl pc.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pc.idx) ey) = Equiv.refl (pc.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (pc.join y)
  have S0 := Hsym ν m2 hμ X q pc rfl rfl hxμ hcμ
    (General.infra75JointOver f hf x (Sum.elim b Z)) (pc.join y) (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) ey) (hprodZ Z hβ) hprod2
    (General.infra75JointOver f hf x (Sum.elim b Z)) (pc.join y) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyν
  have hιE : #(idx ⊕ (bIdx ⊕ β)) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hxμ hcμ
  have hE0 : #PEmpty.{u + 1} < ν := by
    rw [Cardinal.mk_eq_zero]; exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite ν hμ)
  have D := infra_612s_dEq_of_sameGalois S0 (fun e : PEmpty.{u + 1} => e.elim) hιE hE0
  let ρ : idx ⊕ β → (idx ⊕ (bIdx ⊕ β)) ⊕ PEmpty.{u + 1}
    | Sum.inl k => Sum.inl (Sum.inl k)
    | Sum.inr d => Sum.inl (Sum.inr (Sum.inr d))
  have hρ : Function.Injective ρ := by
    rintro (a | a) (c | c) h <;> simp_all [ρ]
  have D' := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ ρ hρ D
  let Z' : β → Occurrence K S (W.asSystem hν H) := fun d => xi.mapOcc (Z d)
  have Dx : W.DiagramEq (X := H) (Y := y.host)
      (General.infra612Anchored (Equiv.refl idx) xi val Z)
      (General.infra612Anchored ey y.incl y.val Z') :=
    infra_75s_deq D' (by funext t; cases t <;> rfl) (by funext t; cases t <;> rfl)
  obtain ⟨seq, hτlo, hlong, -, -⟩ := Hseq ν m3 hμ q rfl hxμ #β hβ
  obtain ⟨Z0, hZ0⟩ := infra_610s_ta_move hW f hf le_rfl seq Z hβ
  have TqB := hqB seq Z Z0 hlong hτlo hβ hZ0
  have hmv : General.infra78IsMoveMixed pc.incl seq Z' Z0 := by
    intro i
    have hα : #(idx ⊕ β) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hxμ hβ
    have hp := W.diagram_preserved Y H xi hxi
      (seqJoint (fun j => (⟨(seq.family i j).1,
        f.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
          Occurrence K S (W.asSystem hμ Y))) Z) hα hα
    exact W.diagram_trans _ _ _ _ _ _ (hZ0 i)
      (infra_75s_deq hp rfl (by funext t; cases t <;> rfl))
  have Ty := hyT seq Z' Z0 hlong hτlo hβ hmv
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ TqB)
    (W.diagram_trans _ _ _ _ _ _ Ty (W.diagram_symm _ _ _ _ Dx))

end
end AEC
