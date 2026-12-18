/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.GeneralTheorem6Part10Scheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sIndep
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sTypeAmalgam
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sTargetPush
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sBaseCongr

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: x has product over X with (b, c) for every bounded c from Y
- excerpt: aec.tex 2904 "use symmetry and the definition of product to choose a model W ≥ X
  containing x over which b is free from X. Type-identifying amalgamation brings W and the actual
  coupling into a common extension, identifying x and b over X. For every bounded c in Y, Lemma 7.2
  says that (b, c)/W is free from X. Hence x and (b, c) have product over X."
- note: piece of `general_proposition_7_5_scheme_product_free`; general form of
  `infra_75_eval_product`. Interpretation, not a repair.
- proof: port of `infra_75_product_extend`. A tied free lift `y_b` of the marks into the host of
  `x` (Theorem 6.10, `general_theorem_6_10_scheme`), independence of products (Proposition 6.12,
  `infra_612s_indep`) identifies `x ⊗ b` with `(x, y_b)`, a level-`µ` type-identifying amalgam
  (`infra_75s_type_amalgam`) carries `c` along, the pushed marginal is tied free
  (`infra_75s_target_push`, `infra_75s_base_congr`), and Lemma 7.2
  (`infra_72_tied_of_isolated_scheme`, all-domination gives relative isolation of `tp(b, c/X)`)
  makes the whole extension tied free.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75s_deq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {α : Type u} {μ1 μ2 : Cardinal.{u}} {h1 : μ1 ∈ W.eligible}
    {h2 : μ2 ∈ W.eligible} {X1 : W.Object μ1 h1} {Y1 : W.Object μ2 h2}
    {xs xs' : α → Occurrence K S (W.asSystem h1 X1)}
    {ys ys' : α → Occurrence K S (W.asSystem h2 Y1)}
    (d : W.DiagramEq (X := X1) (Y := Y1) xs ys) (hx : xs = xs') (hy : ys = ys') :
    W.DiagramEq (X := X1) (Y := Y1) xs' ys' := by
  subst hx hy; exact d

/-- **Steps (i)–(iii) of Proposition 7.5(3) (any scheme).** -/
theorem infra_75s_pf_product {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
            (General.infra75JointOver f hf x (Sum.elim b Z)) (Equiv.refl _)) := by
  classical
  obtain ⟨T1, h1, H610, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T2, h2, Hind⟩ := infra_612s_indep W hW T5 hT5
  obtain ⟨T3, h3, H72⟩ := infra_72_tied_of_isolated_scheme W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3, (h1.inter h2).inter h3, ?_⟩
  rintro μ ⟨⟨m1, m2⟩, m3⟩ hμ X Y f hf bIdx b hb hAll x0 hxν hxμ hprod β Z hβ
  rcases x0 with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  let x : TupleOver K S W hμ Y := ⟨ν, hν, H, xi, hxi, idx, val⟩
  let q := x.restrict f hf
  let pb := General.infra75MarkOver f hf x b
  obtain ⟨yb, eyb, hybν, -, hybT⟩ :=
    H610 ν ν m1 m1 hμ hν le_rfl (A := X) (B := H) pb.incl pb.incl_arrow pb rfl hb
  have hprod2 : General.IsProductTied q pb (q.join yb) (Equiv.sumCongr (Equiv.refl _) eyb) := by
    refine ⟨q, Equiv.refl _, SameGaloisType.refl q, yb, eyb, hybT, ?_⟩
    have h : (Equiv.sumCongr (Equiv.refl q.idx) eyb).symm.trans
        (Equiv.sumCongr (Equiv.refl q.idx) eyb) = Equiv.refl (q.idx ⊕ yb.idx) :=
      Equiv.symm_trans_self _
    exact h ▸ SameGaloisType.refl (q.join yb)
  have S0 := Hind ν m2 hμ X q pb rfl rfl hxμ hb (General.infra75JointOver f hf x b)
    (q.join yb) (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) eyb) hprod hprod2
    (General.infra75JointOver f hf x b) (q.join yb) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hybν
  obtain ⟨T, g1, g2, hg1, hg2, hcomm, hval⟩ :=
    infra_75s_type_amalgam hW (General.infra75JointOver f hf x b) (q.join yb) _ _ rfl hybν S0
  let qB : TupleOver K S W hν H :=
    ⟨ν, hμ, T, SystemArrow.comp yb.incl g2, W.comp yb.incl g2 yb.incl_arrow hg2,
      bIdx ⊕ β, Sum.elim (fun t => g2.mapOcc (yb.val (eyb t)))
        (fun d => g1.mapOcc (xi.mapOcc (Z d)))⟩
  let qL := asTuple f hf (seqJoint b Z)
  have hTT : W.permitted (X := T) (Y := T) (SystemArrow.refl _) :=
    W.structural_iso T T (SystemArrow.refl _) (W.isStructIso_refl T)
  have hExt : SameGaloisType qL (qB.restrict pb.incl pb.incl_arrow)
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨ν, hμ, T, SystemArrow.comp xi g1, SystemArrow.refl _,
      W.comp xi g1 hxi hg1, hTT, ?_, ?_⟩
    · intro v
      ext a
      exact DFunLike.congr_fun (hcomm v) a
    · rintro (t | d)
      · exact hval (Sum.inr t)
      · rfl
  have hc' : #(bIdx ⊕ β) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hb hβ
  have hα : ∀ {ι : Type u}, #ι < ν → #(bIdx ⊕ ι) < ν := fun hι => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hb hι
  have hα' : ∀ {ι : Type u}, #ι < ν → #((bIdx ⊕ β) ⊕ ι) < ν := fun hι => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hμ) hc' hι
  have hM1 := infra_75s_target_push pb.incl pb hb yb eyb hybν g2 hg2 hybT
  have hDm : ∀ {ι : Type u} (Z' : ι → Occurrence K S (W.asSystem hμ X)),
      #ι < ν → W.DiagramEq (X := Y) (Y := H)
        (typeJoint (p := (⟨ν, hμ, Y, f, hf, bIdx, fun t => b t⟩ :
          TupleOver K S W hμ X)) Z') (typeJoint (p := pb) Z') := by
    intro ι Z' hι
    have d := W.diagram_preserved Y H xi hxi
      (typeJoint (p := (⟨ν, hμ, Y, f, hf, bIdx, fun t => b t⟩ :
          TupleOver K S W hμ X)) Z') (hα hι) (hα hι)
    exact infra_75s_deq d rfl (by funext t; cases t <;> rfl)
  let ybT : TupleOver K S W hν H :=
    ⟨ν, hμ, T, SystemArrow.comp yb.incl g2, W.comp yb.incl g2 yb.incl_arrow hg2, bIdx,
      fun k => g2.mapOcc (yb.val (eyb k))⟩
  have hM1' : General.IsTiedFreeMixed pb.incl pb ybT (Equiv.refl _) := hM1
  have hMarg := infra_75s_base_congr (A := X) (B := H) (p := pb) pb.incl hf (fun t => b t) ybT
    (Equiv.refl _) hDm hM1'
  have hTL := H72 (A := X) (B := H) pb.incl pb.incl_arrow qL qB (Equiv.refl _) (Equiv.refl _) rfl
    m3 hc' rfl rfl (hAll β Z hβ) hExt hMarg
  have hDc : ∀ {ι : Type u} (Z' : ι → Occurrence K S (W.asSystem hμ X)),
      #ι < ν → W.DiagramEq (X := H) (Y := Y)
        (typeJoint (p := (⟨ν, hν, H, pb.incl, pb.incl_arrow, bIdx ⊕ β,
          fun t => xi.mapOcc (Sum.elim b Z t)⟩ : TupleOver K S W hμ X)) Z')
        (typeJoint (p := qL) Z') := by
    intro ι Z' hι
    have d := W.diagram_preserved Y H xi hxi (typeJoint (p := qL) Z') (hα' hι) (hα' hι)
    exact W.diagram_symm _ _ _ _
      (infra_75s_deq d rfl (by funext t; rcases t with (t | t) | t <;> rfl))
  have hTc := infra_75s_base_congr (p := qL) pb.incl pb.incl_arrow
    (fun t => xi.mapOcc (Sum.elim b Z t)) qB (Equiv.refl _) hDc hTL
  refine ⟨q, Equiv.refl _, SameGaloisType.refl q, qB, Equiv.refl _, hTc, ?_⟩
  refine ⟨ν, hμ, T, g1, SystemArrow.refl _, hg1, hTT, ?_, ?_⟩
  · intro v
    ext a
    exact DFunLike.congr_fun (hcomm v) a
  · rintro (k | t | d)
    · exact hval (Sum.inl k)
    · exact hval (Sum.inr t)
    · rfl

end
end AEC
