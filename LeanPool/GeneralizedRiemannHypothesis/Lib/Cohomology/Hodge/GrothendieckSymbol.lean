/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Hodge.Kunneth

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Grothendieck symbols [dT/T]: definition, transformation law, multiplicativity, degree-one
form. -/

@[expose] public section

namespace GRH

noncomputable section


open CategoryTheory Function MonoidalCategory TensorProduct Finset Abelian Ext RingHom TrivSqZeroExt
  Matrix exteriorPower Set Ideal Fin ULift witnessed HodgeTest Comparison H TotalH freeAb

variable {k} [Field k] {d V} (f : V ⟶ sqZeroExt ⋙ affineSpace k d)

/-- For f from V to d-tuples in A ⊕ M, the subfunctor of pairs (v, l), l ∈ A^d, with l · fBar(v) =
1, where fBar is the A-component of f. -/
def jouanolouRel : Subfunctor (V ⊗ .mk (·.baseAlg) (·.1) ⋙ affineSpace k d) :=
  ⟨fun c ↦ {(v, l) | l.down ⬝ᵥ fst ∘ (f.app c v).down = 1}, fun φ _ h ↦ congr(_ ⬝ᵥ
  _ ∘ $(f.naturality_apply ..).down).trans (by simpa [dotProduct] using! congr(φ.1 $h))⟩

lemma exists_jouanolouRel_of_unimodular c v (h : v ∈ ((@unimodular k _ d).whisker _).obj c) : ∃ l,
  (v, l) ∈ (jouanolouRel (𝟙 _)).obj c :=
  «exists».2 (mem_span_range_iff_exists_fun.1 ((unimodular.map c.baseProj h).ge ⟨⟩))

variable {R} (ω : freeAb.obj V ⟶ hodgeCoeff) (h : R ≤ jouanolouRel f) {c : HodgeTest k}

instance : Module c.baseAlg (hodgeCoeff.obj c) := module' (M := ExteriorAlgebra ..)

/-- The map (v, l_1, …, l_d) ↦ det(l_1, …, l_d)·ω(v) from the free abelian group on points v
with d witnesses l_i ∈ A^d to ⋀_A M. -/
@[simp] def detCochain := desc (Y := witnessed R d) (fun c t ↦ det (t.val.2 · |>.down) • ω.app c
  (.of t.val.1)) fun _ _ _ _ ↦ congrArg ULift.up (.symm ((exteriorMap_smul ..).trans
  (congrArg₂ _ (map_det ..) congr($(ω.naturality_apply ..).down).symm)))

private lemma detCochain_apply_generator (c : HodgeTest k) (t : (witnessed R d).obj c) :
    (detCochain ω).app c (.of t) = det (t.val.2 · |>.down) • ω.app c (.of t.val.1) :=
  freeAb.desc_of ..

lemma sum_minor_eq_mul_det (t : Matrix _ _ c.baseAlg) f i (h : ∀ j, t j ⬝ᵥ f = 1) :
    ∑ j : Fin d.succ, (-1) ^ (j.val + i.val) • (t.submatrix j.succAbove i.succAbove).det =
    f i * t.det := by simpa [det_succ_column' _ i, ← dotProduct.eq_1, dotProduct_comm f, h]
    using (open Calc in t.det_updateCol_sum i f)

/-- The map (v, l_1, …, l_d) ↦ det(l_i)·ω(v), on points with d witnesses l_i·fBar(v) = 1, kills
boundaries; this is the induced map on the cokernel of the boundary. -/
def detCocycle : abCoker (boundary (jouanolouRel f) d) ⟶ hodgeCoeff :=
  abCoker.desc (detCochain ω) <|
    freeAb.hom_ext fun c ⟨⟨v, l⟩, hl_one⟩ ↦ by
      -- The boundary of `(v, l)` goes to the alternating sum of the `d × d` minors of `l`. Border
      -- `l` with a zero column and apply `sum_minor_eq_mul_det` there: the right side is `0`.
      have h_rows (j : Fin (d + 1)) :
          vecCons 0 (l j).down ⬝ᵥ vecCons 0 (TrivSqZeroExt.fst ∘ (f.app c v).down) = 1 := by
        have h_row : (l j).down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c v).down = 1 := hl_one j
        simpa using h_row
      -- The minors of the bordered matrix without its new column are the minors of `l`.
      have h_minor (j : Fin (d + 1)) :
          (submatrix (fun j ↦ vecCons 0 (l j).down) j.succAbove succ).det =
            det fun i ↦ (l (j.succAbove i)).down :=
        rfl
      have h_sum :
          ∑ j : Fin (d + 1), (-1) ^ (j : ℕ) * (det fun i ↦ (l (j.succAbove i)).down) = 0 := by
        simpa [h_minor] using sum_minor_eq_mul_det (fun j ↦ vecCons 0 (l j).down) _ 0 h_rows
      -- `NatTrans.app_sum` is left out so that `sum_app_apply` evaluates the sum at the generator
      let t : (witnessed (jouanolouRel f) (d + 1)).obj c := ⟨(v, l), hl_one⟩
      change (detCochain ω).app c ((boundary (jouanolouRel f) d).app c (.of t)) = 0
      erw [boundary, sum_app_apply, map_sum]
      calc
        _ = ∑ j : Fin (d + 1), ((-1 : c.baseAlg) ^ j.val *
            (det fun i ↦ (l (j.succAbove i)).down)) • ω.app c (.of v) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [NatTrans.app_zsmul]
          change (detCochain ω).app c (((-1 : ℤ) ^ j.val) •
            (freeAb.map (reindexWitness (jouanolouRel f) j.succAbove)).app c (.of t)) = _
          rw [map_zsmul, freeAb.map_of, detCochain_apply_generator]
          simp [reindexWitness, t, mul_smul, ← Int.cast_smul_eq_zsmul c.baseAlg]
          rfl
        _ = 0 := by rw [← sum_smul, h_sum, zero_smul]

@[simp]
lemma pi_comp_detCocycle :
    abCoker.π (boundary (jouanolouRel f) d) ≫ detCocycle f ω = detCochain ω :=
  rfl

private lemma detCocycle_apply_generator (A : HodgeTest k)
    (t : (witnessed (jouanolouRel f) d).obj A) :
    (abCoker.π (boundary (jouanolouRel f) d) ≫ detCocycle f ω).app A (.of t) =
      det (fun i ↦ (t.val.2 i).down) • ω.app A (.of t.val.1) :=
  detCochain_apply_generator ω A t

private lemma detCochain_add (ω₁ ω₂ : freeAb.obj V ⟶ hodgeCoeff) :
    detCochain (R := R) (ω₁ + ω₂) = detCochain ω₁ + detCochain ω₂ := by
  apply freeAb.hom_ext
  intro A t
  rw [detCochain_apply_generator]
  rw [NatTrans.app_add, NatTrans.app_add]
  erw [AddCommGrpCat.hom_add_apply, AddCommGrpCat.hom_add_apply,
    detCochain_apply_generator, detCochain_apply_generator, smul_add]

private lemma detCocycle_add (ω₁ ω₂ : freeAb.obj V ⟶ hodgeCoeff) :
    detCocycle f (ω₁ + ω₂) = detCocycle f ω₁ + detCocycle f ω₂ := by
  apply (cancel_epi (abCoker.π (boundary (jouanolouRel f) d))).1
  rw [Preadditive.comp_add]
  erw [pi_comp_detCocycle, pi_comp_detCocycle, pi_comp_detCocycle]
  exact detCochain_add ω₁ ω₂

/-- The natural map from the free abelian group on (A⊕M)^d to ⋀_A M sending a tuple (a_i,m_i) to
m_1∧…∧m_d. -/
def volumeForm : freeAb.obj (sqZeroExt ⋙ affineSpace k d) ⟶ hodgeCoeff := desc (fun _ v ↦
  ⟨(ιMulti _ d (snd ∘ v.down)).val⟩) fun _ _ _ _ ↦ congrArg _ (exteriorMap_iotaMulti ..).symm

/-- The class [dT/T] ∈ Hdg^d(𝔸^d, 𝔸^d ∖ 0) of the cocycle det(l_1, …, l_d)·dT_1 ∧ … ∧ dT_d on
tuples of linear forms with l_j(T) = 1. -/
def symbolClass : HodgeH (_root_.GRH.relFreeAb (@unimodular k _ d)) d :=
  cocycleClass exists_jouanolouRel_of_unimodular (detCocycle _ volumeForm)

attribute [-simp] map_smul zsmul_eq_mul

/-- For c = (A, M) and f ∈ (A ⊕ M)^d: α sends the class of each σ: c → C modulo D(v) to that of
σ(f) modulo 𝔸^d∖0. -/
abbrev IsInducedByCoords (v : Fin d → c.baseAlg) (f : Fin d → TrivSqZeroExt c.baseAlg _) (α :
  _root_.GRH.relFreeAb (someUnitLocus v) ⟶ _) := ∀ C σ,
  α.app C (relFreeAb.mk _ σ) = relFreeAb.mk (unimodular.whisker _) ⟨sqZeroExt.map σ.down ∘ f⟩

private lemma map_zero_ext_class {A B F : AbFunctor (HodgeTest k)} {n : ℕ}
    (x : H B F n) : H.map F (0 : A ⟶ B) n x = 0 :=
  ((H.mapHom F A B n).flip x).map_zero

private lemma exteriorMap_iotaMulti_coe {a b : HodgeTest k} (ψ : a ⟶ b)
    (v : Fin d → a.Index → a.baseAlg) :
    exteriorMap (a := ψ.1.hom) ψ.2 (ιMulti a.baseAlg d v).val =
      (ιMulti b.baseAlg d (ψ.2 ∘ v)).val :=
  exteriorMap_iotaMulti ψ.2 v

seal Finset.univ Finset.sum Finset.prod in
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- Transformation law for Grothendieck symbols: let f = (fBar, ω), g = (gBar, η) be d-tuples in the
square-zero extension, I = (fBar), fBar = MgBar, ω ≡ Nη and det N ≡ a·det M mod I, a ∈ k. Then
[ω/fBar] = a[η/gBar] with supports in V(I). -/
lemma symbolClass_transformation {v : Fin d → c.baseAlg}
  {f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)} {α β}
  (hα : IsInducedByCoords v f α) (hβ :
  IsInducedByCoords v g β) (hf : fst ∘ f = v) (M N : Matrix (Fin d) _ _) (a : k)
    (hM : v = M *ᵥ fst ∘ g)
  (hN : ∀ i j, (f i).snd j - ∑ l, N i l * (g l).snd j ∈ span (.range v)) (ha : N.det - algebraMap k
  _ a * M.det ∈ span (.range v)) : H.map _ α d symbolClass = a • H.map _ β d symbolClass := by
  let form : (⋀[c.baseAlg]^d (c.Index → c.baseAlg)) →+
      (freeAb.obj (reprBy c) ⟶ hodgeCoeff) :=
    ((homReprEquiv c hodgeCoeff).trans .ulift).symm.toAddMonoidHom.comp
      (Submodule.subtype _).toAddMonoidHom
  let points : reprBy c ⟶ sqZeroExt ⋙ affineSpace k d := pointMap ⟨f⟩
  have add_cocycle (x y : ⋀[c.baseAlg]^d (c.Index → c.baseAlg)) :
      detCocycle points (form (x + y)) =
        detCocycle points (form x) + detCocycle points (form y) := by
    rw [map_add, detCocycle_add]
  let S : ⋀[c.baseAlg]^d _ →+ _ := (cocycleClass (U := someUnitLocus v) (hf ▸ fun _ _ ⟨i, h⟩ ↦
    ⟨⟨Pi.single i _⟩, (single_dotProduct ..).trans h.val_inv_mul⟩)).comp
    (.mk' (detCocycle points ∘ form) add_cocycle)
  have T {g a} M (e : v = M *ᵥ fst ∘ g) {α} (h : IsInducedByCoords v g α) :
    a • H.map _ α d symbolClass = S ((algebraMap k _ a * M.det) • ιMulti _ d (snd ∘ g)) := by
    erw [smul_eq_push, ← pull_id_eq_push, ← map_pull_eq_pull_map rfl, H.map_id]
    refine pull_cocycleClass (R' := jouanolouRel (pointMap ⟨f⟩)) exists_jouanolouRel_of_unimodular _
      _ (pointMap _) ⟨fun C ↦ ↾fun x ↦ ⟨x.2.down ᵥ* M.map x.1.down.1⟩, by
          intros; ext; congrm ⟨fun _ ↦
      $(.symm (map_vecMul ..))⟩⟩ (fun _ x ↦ (dotProduct_mulVec x.2.down ..).symm.trans ∘ congr(_ ⬝ᵥ
      $(congr(_ ∘ $(hf.trans e)).trans (funext (map_mulVec _ _ _)))).symm.trans) ?_ h
    intro A t
    change (CoeffAction.act a).asHom.app A
      ((abCoker.π (boundary (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) d) ≫
        detCocycle (𝟙 _) volumeForm).app A (.of _)) =
      (abCoker.π (boundary (jouanolouRel points) d) ≫
        detCocycle points (form ((algebraMap k _ a * M.det) • ιMulti _ d (snd ∘ g)))).app A (.of t)
    rw [detCocycle_apply_generator]
    erw [detCocycle_apply_generator]
    have volume_eval (x : (sqZeroExt ⋙ affineSpace k d).obj A) :
        volumeForm.app A (.of x) = ⟨(ιMulti _ d (snd ∘ x.down)).val⟩ := freeAb.desc_of ..
    erw [volume_eval]
    simp only [form, points]
    let rows : Matrix (Fin d) (Fin d) A.baseAlg := fun i ↦ (t.val.2 i).down
    have rows_eq : (fun i ↦ rows i ᵥ* M.map t.val.1.down.1) = rows * M.map t.val.1.down.1 := rfl
    erw [rows_eq, det_mul, ← map_det]
    refine congrArg ULift.up (.trans ?_
      congr(_ • $((add_zero _).trans (exteriorMap_smul ..))).symm)
    let point := pointMap (Y := sqZeroExt ⋙ affineSpace k d) ⟨g⟩
    change a • ((rows.det * t.val.1.down.1 M.det) •
      (ιMulti A.baseAlg d (snd ∘ (point.app A t.val.1).down)).val) = _
    let ψ : c ⟶ A := t.val.1.down
    have image : snd ∘ ((pointMap (Y := sqZeroExt ⋙ affineSpace k d) ⟨g⟩).app A t.val.1).down =
        ψ.2.toAddHom ∘ snd ∘ g := rfl
    have wedge := exteriorMap_iotaMulti_coe ψ (snd ∘ g)
    have scalar : ψ.1.hom' (algebraMap k c.baseAlg a * M.det) =
        algebraMap k A.baseAlg a * ψ.1.hom' M.det := by simp
    change a • ((rows.det * ψ.1.hom' M.det) • _) = rows.det • ψ.1.hom' _ • _
    rw [image, scalar, wedge, ← IsScalarTower.algebraMap_smul A.baseAlg a]
    simp only [mul_smul]
    exact smul_comm _ _ _
  let unitTuple (i : Fin d) (r : c.baseAlg) (m : Fin d → c.Index → c.baseAlg)
      (j : Fin d) : TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg) :=
    (if j = i then 1 else 0, update m i (r • m i) j)
  have K i (r : c.baseAlg) (m : Fin d → c.Index → c.baseAlg) :
      S ((r * v i) • ιMulti c.baseAlg d m) = 0 := by
    have solve : v = updateCol 1 i v *ᵥ fst ∘ unitTuple i r m := by
      funext j
      change v j = ∑ l, updateCol 1 i v j l * (if l = i then 1 else 0)
      simp [Matrix.updateCol_apply, Finset.sum_ite_eq']
    have unitPoint (A : HodgeTest k) (φ : (reprBy c).obj A) :
        IsUnit (sqZeroExt.map φ.down (unitTuple i r m i)) := by
      apply TrivSqZeroExt.isUnit_iff_isUnit_fst.2
      change IsUnit (φ.down.1.hom' (if i = i then 1 else 0))
      rw [ite_eq_left rfl, map_one]
      exact isUnit_one
    have vanishes : IsInducedByCoords v (unitTuple i r m) 0 := fun A φ ↦ by
      change 0 = _
      exact (relFreeAb.mk_eq_zero (projSpace.span_eq_top_of_isUnit i (unitPoint A φ))).symm
    have determinant : (updateCol (1 : Matrix _ _ c.baseAlg) i v).det = v i := by
      rw [← cramer_apply, cramer_one]
      rfl
    have vanishing_pull :
        H.map hodgeCoeff (0 : relFreeAb (someUnitLocus v) ⟶
          relFreeAb (unimodular.whisker sqZeroExt)) d symbolClass = 0 :=
      map_zero_ext_class symbolClass
    have identity := (T (a := 1) (updateCol 1 i v) solve vanishes).symm
    simp only [vanishing_pull, determinant, map_one, one_mul, smul_zero] at identity
    change S (v i • ιMulti c.baseAlg d (update m i (r • m i))) = 0 at identity
    rwa [AlternatingMap.map_update_smul, update_eq_self, smul_smul, mul_comm (v i)] at identity
  rw [(one_smul ..).symm.trans (T 1 (by simp [hf]) hα), T M hM hβ, ← sub_eq_zero,
    ← map_sub, ← ((Pi.basisFun ..).exteriorPower d).sum_repr (_ - _)]
  simpa [basis_repr_apply, ιMulti_family] using sum_eq_zero fun s _ ↦
    (mem_span_range_iff_exists_fun.1 (show _ ∈ span (range v) by
    simp_rw [← Ideal.Quotient.eq] at *; simp [← ha, ← det_mul, map_det, Matrix.map,
      hN]; rfl)).elim fun t e ↦ congr(S ($e • _)).symm.trans (by
      simp only [sum_smul, map_sum]
      exact sum_eq_zero fun i _ ↦ K i _ _)

variable (k d)

private lemma exterior_one_scalar (c : HodgeTest k) (a : c.baseAlg)
    (v : Fin 1 → c.Index → c.baseAlg) :
    a • (ιMulti c.baseAlg 1 v).val = ExteriorAlgebra.ι _ (a • v 0) := by
  change a • ExteriorAlgebra.ιMulti _ 1 v = _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one, map_smul]

private lemma symbolClass_one_witness (c : HodgeTest k)
    (t : (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k 1))) 1).obj c) :
    (abCoker.π _ ≫ detCocycle (𝟙 (sqZeroExt ⋙ affineSpace k 1)) volumeForm).app c (.of t) =
      ⟨ExteriorAlgebra.ι _ ((t.val.2 0).down 0 • snd (t.val.1.down 0))⟩ := by
  let row : Matrix (Fin 1) (Fin 1) c.baseAlg := fun i ↦ (t.val.2 i).down
  let coordinates : Fin 1 → c.Index → c.baseAlg := snd ∘ t.val.1.down
  have det_one : row.det = row 0 0 := by convert! Matrix.det_fin_one row
  let vol : hodgeCoeff.obj c := ⟨(ιMulti c.baseAlg 1 coordinates).val⟩
  have volume_eval : volumeForm.app c (.of t.val.1) = vol := freeAb.desc_of ..
  refine (detCocycle_apply_generator (𝟙 _) volumeForm c t).trans ?_
  have first := congrArg (fun x : (hodgeCoeff.obj c) ↦ row.det • x) volume_eval
  have second := congrArg (fun x : c.baseAlg ↦ x • vol) det_one
  have third := congrArg ULift.up (exterior_one_scalar k c (row 0 0) coordinates)
  exact first.trans (second.trans third)

lemma symbolClass_one : ∃ ω : _ ⋙ freeAb.obj unimodular.toFunctor ⟶ hodgeCoeff, (∀ c v, ∃ w,
  (v.val.down 0).fst • w = (v.val.down 0).snd ∧ ω.app c (.of v) = ⟨.ι _ w⟩) ∧ @symbolClass k _ 1 =
  (relFreeAb.shortExact (unimodular.whisker _)).2.extClass.comp (.mk₀ ω) rfl := by
  obtain ⟨ω, hω, differentials⟩ := exists_map_extClass_comp (relFreeAb.shortExact _).2
    shortExact_cokerBoundary.2 (detCocycle (𝟙 (sqZeroExt ⋙ affineSpace k 1)) volumeForm)
    (.mk₀ (𝟙 _)) _ (fromRel exists_jouanolouRel_of_unimodular) rfl
  refine ⟨ω, fun c v ↦ ?_, by
    change cocycleClass _ _ = _
    simpa [cocycleClass, push] using differentials⟩
  obtain ⟨l, hl⟩ := exists_jouanolouRel_of_unimodular c v.val v.property
  have hl_one : l.down 0 * (v.val.down 0).fst = 1 := (Fin.sum_univ_one _).symm.trans hl
  let t : (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k 1))) 1).obj c :=
    ⟨(v.val, fun _ ↦ l), fun _ ↦ hl⟩
  refine ⟨l.down 0 • (v.val.down 0).snd, ?_,
    .symm (hω c _ _ ⟨⟦.of t⟧, ?_, ?_⟩)⟩
  · rw [smul_smul, mul_comm, hl_one, one_smul]
  · with_unfolding_all congrm .of ⟨⟨_, $(funext nofun)⟩, _⟩
  · exact symbolClass_one_witness k c t

/-- The natural map 𝔸^d × 𝔸^1 → 𝔸^{d+1} appending a last coordinate. -/
@[simp] def affineSpace.snoc : affineSpace k d ⊗ affineSpace k 1 ⟶ affineSpace k d.succ :=
  ⟨fun _ ↦ ↾fun v ↦ ⟨Fin.snoc v.1.down (v.2.down 0)⟩, by
      aesop_cat (add simp [affineSpace, comp_snoc])⟩

section

/-- The subfunctor of 𝔸^d × 𝔸^1 of the pairs (v, x) in which v or x is unimodular, that is, has
entries that generate the unit ideal. -/
private abbrev unimodularSup : Subfunctor (affineSpace k d ⊗ affineSpace k 1) :=
  (unimodular (d := d)).preimage
      (CartesianMonoidalCategory.fst (affineSpace k d) (affineSpace k 1)) ⊔
    (unimodular (d := 1)).preimage
      (CartesianMonoidalCategory.snd (affineSpace k d) (affineSpace k 1))

/-- If v or x is unimodular, then so is the tuple (v, x) ∈ 𝔸^(d+1) obtained by appending x to v:
the entries of v, and the entry of x, are among its entries. -/
private lemma unimodularSup_le_preimage_snoc :
    unimodularSup k d ≤ unimodular.preimage (affineSpace.snoc k d) := by
  rintro A ⟨v, x⟩ (hv | hx)
  · refine eq_top_mono (span_mono ?_) hv
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, snoc_castSucc (α := fun _ ↦ A) (x.down 0) v.down i⟩
  · refine eq_top_mono (span_mono ?_) hx
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨last d, snoc_last (α := fun _ ↦ A) (x.down 0) v.down⟩

/-- For a test (A, M) and a pair (v, x) ∈ 𝔸^d × 𝔸^1 with entries in A ⊕ M, the subfunctor of the
pairs ((v, x), l) in which l ∈ A^(d+1) has dot product 1 with the A-part of the tuple (v, x) and
the last entry of l is 0 unless x is unimodular. -/
private abbrev snocRel :
    Subfunctor ((sqZeroExt ⋙ (affineSpace k d ⊗ affineSpace k 1 : CommAlg k ⥤ Type 1)) ⊗
      ((.mk (·.baseAlg) (·.fst) : HodgeTest k ⥤ CommAlg k) ⋙ affineSpace k d.succ)) :=
  jouanolouRel (sqZeroExt.whiskerLeft (affineSpace.snoc k d)) ⊓
    { obj c := {p | p.fst.snd ∈ (unimodular.whisker sqZeroExt).obj c ∨ p.snd.down (last d) = 0}
      map φ _ hx := hx.imp ((unimodular.whisker sqZeroExt).map φ ·) fun h_last ↦ by
        simpa using! congrArg φ.fst h_last }

end

section

variable {k : Type} [Field k] {d : ℕ} {c : HodgeTest k}

/-- Every pair x = (v, x₁) over a test c = (A, M) in which v or x₁ is unimodular has a witness
l ∈ A^(d+1) for `snocRel`: a witness of v followed by 0 if v is unimodular, a witness of the tuple
(v, x₁) if x₁ is. -/
private lemma exists_snocRel (c : HodgeTest k) :
    ∀ x : (sqZeroExt ⋙ (affineSpace k d ⊗ affineSpace k 1)).obj c,
      x ∈ ((unimodularSup k d).whisker sqZeroExt).obj c → ∃ l, (x, l) ∈ (snocRel k d).obj c := by
  rintro x (hv | hx)
  · -- a witness `l` of `v`, followed by `0`
    obtain ⟨l, hl⟩ := exists_jouanolouRel_of_unimodular _ _ hv
    refine ⟨⟨snoc l.down 0⟩, ?_, ?_⟩
    · let tuple := snoc
          (α := fun _ ↦ TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) x.1.down (x.2.down 0)
      change (∑ i, snoc (α := fun _ ↦ c.baseAlg) l.down 0 i * (tuple i).fst) = 1
      have entry (i : Fin d) : tuple i.castSucc = x.1.down i :=
        @Fin.snoc_castSucc d (fun _ ↦ TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
          (x.2.down 0) x.1.down i
      rw [sum_univ_castSucc]
      simpa only [entry, snoc_castSucc, snoc_last, zero_mul, add_zero] using
        (show (∑ i, l.down i * TrivSqZeroExt.fst (x.1.down i)) = 1 from hl)
    · apply Or.inr
      change snoc (α := fun _ ↦ c.baseAlg) l.down 0 (last d) = 0
      exact snoc_last _ _
  · -- a witness of the unimodular tuple `(v, x₁)`
    obtain ⟨l, hl⟩ :=
      exists_jouanolouRel_of_unimodular _ _ (unimodularSup_le_preimage_snoc k d _ (.inr hx))
    exact ⟨l, hl, .inl hx⟩

/-- Let V be a functor from tests to sets, G a subfunctor, x a point of V over the test c, and [x]
its class in ℤ[V]/ℤ[G]. For a and b in an abelian group B, a ⊗ [x] = b ⊗ [x] as soon as x ∉ G
implies a = b, since [x] = 0 when x ∈ G. -/
private lemma relFreeAb.tmul_mk_congr {V : HodgeTest k ⥤ Type 1} {c : HodgeTest k}
    {G : Subfunctor V} {B : Ab.{1}} {x : V.obj c} {a b : B} (h_eq : x ∉ G.obj c → a = b) :
    a ⊗ₜ[ℤ] relFreeAb.mk G x = b ⊗ₜ[ℤ] relFreeAb.mk G x := by
  by_cases hx_mem : x ∈ G.obj c
  · simp [relFreeAb.mk_eq_zero hx_mem]
  · rw [h_eq hx_mem]

/-- The first d coordinates v of a point (v, x) ∈ 𝔸^d × 𝔸^1 with m witnesses for `snocRel`. -/
private abbrev snocRel.firstPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k d).obj c :=
  t.val.fst.fst

/-- The last coordinate x of a point (v, x) ∈ 𝔸^d × 𝔸^1 with m witnesses for `snocRel`. -/
private abbrev snocRel.lastPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k 1).obj c :=
  t.val.fst.snd

/-- Let t be a point (v, x) with m witnesses for `snocRel`. If x is not unimodular, the last entry
of each witness is 0, and dropping it gives m witnesses for v. -/
private def snocRel.dropLast {m : ℕ} (t : (witnessed (snocRel k d) m).obj c)
    (hx : lastPoint t ∉ (unimodular.whisker sqZeroExt).obj c) :
    (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m).obj c :=
  ⟨(firstPoint t, fun i ↦ ⟨init (t.val.snd i).down⟩), fun i ↦ by
    have h_last : (t.val.snd i).down (last d) = 0 := (t.property i).right.resolve_left hx
    let tuple := snoc
      (α := fun _ ↦ TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) t.val.1.1.down (t.val.1.2.down 0)
    have value : ∑ j, (t.val.2 i).down j * (tuple j).fst = 1 := (t.property i).1
    have entry (j : Fin d) : tuple j.castSucc = t.val.1.1.down j :=
      @Fin.snoc_castSucc d (fun _ ↦ TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
        (t.val.1.2.down 0) t.val.1.1.down j
    rw [sum_univ_castSucc] at value
    simp only [entry, h_last, zero_mul, add_zero] at value
    change (∑ j, (t.val.2 i).down j.castSucc * (t.val.1.1.down j).fst) = 1
    exact value⟩

end

section

variable (k : Type) [Field k] (d : ℕ)

open scoped Classical in
/-- The map of chains that sends a point (v, x) with m witnesses l for `snocRel` to
(v, init l) ⊗ [x], where init l drops the last entry of each witness and [x] is the class of x in
ℤ[𝔸^1]/ℤ[unimodular points]. It is 0 when x is unimodular. -/
private def snocRel.split (m : ℕ) : freeAb.obj (witnessed (snocRel k d) m) ⟶
    (abTensor.flip.obj (relFreeAb ((unimodular (d := 1)).whisker sqZeroExt))).obj
      (freeAb.obj (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m)) :=
  desc
    (fun c t ↦
      (if hx : lastPoint t ∈ (unimodular.whisker sqZeroExt).obj c then 0 else .of (dropLast t hx))
        ⊗ₜ relFreeAb.mk (unimodular.whisker sqZeroExt) (lastPoint t))
    fun _ _ φ t ↦ relFreeAb.tmul_mk_congr fun hx ↦ by
      erw [dite_eq_right hx, dite_eq_right fun h ↦ hx ((unimodular.whisker sqZeroExt).map φ h)]
      rfl

/-- The maps `snocRel.split` commute with reindexing the witnesses along g : Fin m → Fin n. -/
private lemma snocRel.reindexWitness_comp_split (m n : ℕ) (g : Fin m → Fin n) :
    freeAb.map (reindexWitness (snocRel k d) g) ≫ split k d m =
      split k d n ≫ (abTensor.flip.obj (relFreeAb (unimodular.whisker sqZeroExt))).map
        (freeAb.map (reindexWitness (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) g)) := by
  refine hom_ext fun c t ↦ relFreeAb.tmul_mk_congr fun hx ↦ ?_
  -- For `x` not unimodular, both sides are `dropLast` of the reindexed point.
  have transformed : lastPoint ((reindexWitness (snocRel k d) g).app c t) ∉
      (unimodular.whisker sqZeroExt).obj c := hx
  erw [dite_eq_right transformed, dite_eq_right hx]
  rfl

/-- The cochain on points (v, x) with d witnesses l for `snocRel` that sends ((v, x), l) to
((-1)^d det(init l) · dT(v)) ⊗ [x]. Here init l drops the last entry of each witness, dT(v) is
`volumeForm` at v, and [x] is the generator of ℤ[𝔸^1] at x. -/
private def snocRel.detTensor : freeAb.obj (witnessed (snocRel k d) d) ⟶
    (abTensor.obj hodgeCoeff).obj (freeAb.obj (sqZeroExt ⋙ affineSpace k 1)) :=
  desc
    (fun c ⟨⟨⟨v, x⟩, l⟩, _⟩ ↦ ((-1) ^ d • (detCochain (R := ⊤) volumeForm).app c
      (.of ⟨(v, fun i ↦ ⟨init (l i).down⟩), fun _ ↦ Set.mem_univ _⟩)) ⊗ₜ .of x)
    fun _ _ _ _ ↦ .symm congr($(((_ : ℤ) • detCochain _).naturality_apply ..) ⊗ₜ _).symm

private lemma snocRel.detTensor_apply (c : HodgeTest k)
    (t : (witnessed (snocRel k d) d).obj c) :
    (snocRel.detTensor k d).app c (.of t) =
      ((-1 : ℤ) ^ d • det (fun i ↦ init (t.val.2 i).down) •
        volumeForm.app c (.of t.val.1.1)) ⊗ₜ[ℤ] .of t.val.1.2 := by
  let reduced : (witnessed (⊤ : Subfunctor
      ((sqZeroExt ⋙ affineSpace k d) ⊗ ((.mk (·.baseAlg) (·.fst) : HodgeTest k ⥤ CommAlg k) ⋙
        affineSpace k d))) d).obj c :=
    ⟨(t.val.1.1, fun i ↦ ⟨init (t.val.2 i).down⟩), fun _ ↦ Set.mem_univ _⟩
  have evaluation : (snocRel.detTensor k d).app c (.of t) =
      ((-1 : ℤ) ^ d • (detCochain (R := ⊤) volumeForm).app c (.of reduced)) ⊗ₜ[ℤ]
        .of t.val.1.2 := by
    rcases t with ⟨⟨⟨_, _⟩, _⟩, _⟩
    exact freeAb.desc_of ..
  exact evaluation.trans <| congrArg
    (fun value : hodgeCoeff.obj c ↦
      ((-1 : ℤ) ^ d • value) ⊗ₜ[ℤ] FreeAddCommGroup.of t.val.1.2)
    (detCochain_apply_generator volumeForm c reduced)

end

section

variable {k : Type} [Field k] {d : ℕ} {c : HodgeTest k}

/-- Work over tests `(A, M)` and let ω be a form on the unimodular points x = a + m of 𝔸^1 with
ω(x) = w for some w with a • w = m, that is, the form dT/T. Let t be a point (v, x) ∈ 𝔸^d × 𝔸^1
with d + 1 witnesses l for `snocRel`: each l ∈ A^(d+1) has dot product 1 with the A-part of (v, x),
and its last entry is 0 unless x is unimodular. Apply `detTensor`, the cochain
((v, x), l) ↦ ((-1)^d det(init l) · dT(v)) ⊗ [x], to the boundary of t, the alternating sum over
dropping one witness. The result is the image of a tensor s in ⋀_A M ⊗ ℤ[unimodular points of 𝔸^1],
and applying ω to the second factor of s and multiplying in ⋀_A M gives det l · dT(v, x), with dT
the `volumeForm` on 𝔸^(d+1). -/
private lemma snocRel.exists_detTensor_boundary_eq
    {ω : freeAb.obj ((unimodular (d := 1)).whisker sqZeroExt).toFunctor ⟶ hodgeCoeff}
    (hω : ∀ (c : HodgeTest k) (x : ((unimodular (d := 1)).whisker sqZeroExt).toFunctor.obj c),
      ∃ w : c.Index → c.baseAlg, (x.val.down 0).fst • w = (x.val.down 0).snd ∧
        ω.app c (.of x) = ⟨.ι c.baseAlg w⟩)
    (t : (witnessed (snocRel k d) (d + 1)).obj c) :
    ∃ s, ((abTensor.obj hodgeCoeff).map (freeAb.map (unimodular.whisker sqZeroExt).ι)).app c s =
        (detTensor k d).app c ((boundary (snocRel k d) d).app c (.of t)) ∧
      ((abTensor.obj hodgeCoeff).map ω ≫ exteriorAlg.mulPairing).app c s =
        det (fun i ↦ (t.val.snd i).down) • volumeForm.app c
          (.of ((sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c t.val.fst)) := by
  obtain ⟨⟨⟨v, x⟩, l⟩, hl⟩ := t
  -- As all `l i` take the value `1` at `(v, x)`, the signed sum of the minors of `l` without the
  -- last column is `a * det l`, with `a` the ring part of `x`.
  let A : Matrix (Fin d.succ) (Fin d.succ) c.baseAlg := fun i ↦ (l i).down
  let a : c.baseAlg :=
    (fst ∘ ((sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c (v, x)).down) (last d)
  have h_laplace : ∑ j : Fin d.succ, (-1) ^ (j.val + (last d).val) •
      (A.submatrix j.succAbove (last d).succAbove).det = a * A.det :=
    sum_minor_eq_mul_det A _ (last d) fun i ↦ (hl i).left
  -- Expand the boundary as an alternating sum and apply `detTensor` term by term.
  have h_boundary :
      (detTensor k d).app c ((boundary (snocRel k d) d).app c (.of ⟨((v, x), l), hl⟩)) =
        ((a * A.det) • volumeForm.app c (.of v)) ⊗ₜ[ℤ] FreeAddCommGroup.of x := by
    have h_sum := congrArg (fun r ↦ (r • volumeForm.app c (.of v)) ⊗ₜ[ℤ] FreeAddCommGroup.of x)
      h_laplace
    erw [sum_app_apply, map_sum, sum_congr rfl fun _ _ ↦ map_zsmul ..]
    let original : (witnessed (snocRel k d) (d + 1)).obj c := ⟨((v, x), l), hl⟩
    have evaluate (j : Fin (d + 1)) :=
      (congrArg ((snocRel.detTensor k d).app c)
        (freeAb.map_of (reindexWitness (snocRel k d) j.succAbove) c original)).trans
      (snocRel.detTensor_apply k d c ((reindexWitness (snocRel k d) j.succAbove).app c original))
    erw [sum_congr rfl fun j _ ↦ congrArg (((-1 : ℤ) ^ j.val) • ·) (evaluate j)]
    simpa [A, sum_smul, sum_tmul, pow_add, mul_zsmul] using! h_sum
  rw [h_boundary]
  by_cases hx : x ∈ (unimodular.whisker sqZeroExt).obj c
  · -- Here `ω x = ι w` with `a • w` the module part of `x`; hence `volumeForm (v, x)` is
    -- `a • volumeForm v * ι w`.
    obtain ⟨w, hw, hωx⟩ := hω c ⟨x, hx⟩
    refine ⟨_ ⊗ₜ .of ⟨x, hx⟩, rfl, congrArg ULift.up ?_⟩
    let extended : (sqZeroExt ⋙ affineSpace k (d + 1)).obj c :=
      (sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c (v, x)
    let exterior (q : hodgeCoeff.obj c) : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg) :=
      q.down
    change ((a * A.det) • exterior (volumeForm.app c (.of v))) *
      exterior (ω.app c (.of ⟨x, hx⟩)) = A.det • exterior (volumeForm.app c (.of extended))
    have initial (i : Fin d) : extended.down i.castSucc = v.down i :=
      @Fin.snoc_castSucc d (fun _ ↦ TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
        (x.down 0) v.down i
    have lastEntry : extended.down (last d) = x.down 0 :=
      @Fin.snoc_last d (fun _ ↦ TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
        (x.down 0) v.down
    have scalar : a = (x.down 0).fst := congrArg TrivSqZeroExt.fst lastEntry
    have evaluateV : volumeForm.app c (.of v) =
        ⟨(ιMulti c.baseAlg d (snd ∘ v.down)).val⟩ := freeAb.desc_of ..
    have evaluateExtended : volumeForm.app c (.of extended) =
        ⟨(ιMulti c.baseAlg (d + 1) (snd ∘ extended.down)).val⟩ := freeAb.desc_of ..
    have wedge : (ιMulti c.baseAlg (d + 1) (snd ∘ extended.down)).val =
        (ιMulti c.baseAlg d (snd ∘ v.down)).val * ExteriorAlgebra.ι _ (x.down 0).snd := by
      change ExteriorAlgebra.ιMulti _ (d + 1) (snd ∘ extended.down) =
        ExteriorAlgebra.ιMulti _ d (snd ∘ v.down) * ExteriorAlgebra.ι _ (x.down 0).snd
      rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ',
        List.prod_concat]
      let oneForm (z : TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) :=
        ExteriorAlgebra.ι c.baseAlg z.snd
      exact congrArg₂ (· * ·)
        (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ congrArg oneForm (initial i))))
        (congrArg oneForm lastEntry)
    erw [evaluateV, evaluateExtended, hωx]
    simp only [exterior, ULift.down_up]
    rw [wedge, scalar, ← hw, map_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (A.det)]
  · -- Otherwise the last column of `l` vanishes, and so do both sides.
    have h_det : det (fun i ↦ (l i).down) = 0 :=
      det_eq_zero_of_column_eq_zero (last d) fun i ↦ (hl i).right.resolve_left hx
    refine ⟨0, ?_, ?_⟩
    · simp [A, h_det]
      rfl
    · simp [h_det]

end

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
private lemma symbolClass_extension_product [CharZero k]
    (ω : freeAb.obj ((@unimodular k _ 1).whisker sqZeroExt).toFunctor ⟶ hodgeCoeff) :
    let G := (@unimodular k _ 1).whisker sqZeroExt
    let Φ := abTensor.flip.obj (relFreeAb G)
    let s := (relFreeAb.shortExact G).2
    let β := (abTensor.obj hodgeCoeff).map ω ≫ exteriorAlg.mulPairing
    let x := symbolClass (k := k) (d := d)
    let u := H.push _ ((-1 : ℤ) ^ d • 𝟙 (Φ.obj hodgeCoeff)) d (x.mapExactFunctor Φ)
    u.comp ((s.map_of_exact (abTensor.obj hodgeCoeff)).extClass.comp (mk₀ β) rfl) rfl =
      _root_.GRH.cup exteriorAlg.mulPairing x (s.extClass.comp (mk₀ ω) rfl) (add_comm 1 d) := by
  intro G Φ s β x u
  apply DirectSum.of_injective (β := H _ hodgeCoeff)
  erw [← comp_of, ← of_comp_homClass, ← cup_of, ← comp_of _ (mk₀ ω),
    cup_comp_homClass_right, TotalH.cup, ← comp_of]
  have h_sign := extClass_sign_comm (abTensor_shortExact s) x
  have leftMap : TotalH.map Φ x.toTotalH = (x.mapExactFunctor Φ).toTotalH :=
    TotalH.map_of x
  have rightMap : TotalH.map (abTensor.obj (sqZeroExt ⋙ relFreeAb (@unimodular k _ d)))
      s.extClass.toTotalH =
      (abTensor_shortExact s (sqZeroExt ⋙ relFreeAb (@unimodular k _ d))).extClass.toTotalH :=
    TotalH.map_extClass (Φ := abTensor.obj (sqZeroExt ⋙ relFreeAb (@unimodular k _ d))) s
  have middleClass : (abTensor_shortExact s hodgeCoeff).extClass =
      (s.map_of_exact (abTensor.obj hodgeCoeff)).extClass := rfl
  erw [leftMap, middleClass] at h_sign
  erw [rightMap]
  have signed := congrArg ((-1 : ℤ) ^ d • ·)
    (comp_assoc_of_eq h_sign (homClass β))
  rcases neg_one_pow_eq_or ℤ d with parity | parity <;>
    simpa [parity, u, β, TotalH.comp_assoc, -Functor.flip_obj_obj, ← comp_of,
      TotalH.homClass, ← homClass_comp] using! signed

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- In characteristic 0: under 𝔸^d × 𝔸^1 → 𝔸^{d+1}, which
respects the complements of the origin, the class [dT/T] of
degree d + 1 pulls back to the external product of the classes [dT/T] of degrees d and 1. -/
lemma symbolClass_succ [CharZero k] : ∃ h, HodgeH.map (relFreeAb.prod ..)
  (_root_.GRH.cup exteriorAlg.mulPairing (@symbolClass k _ d) symbolClass (add_comm ..) :) =
  HodgeH.map (relFreeAb.map (affineSpace.snoc ..) h) symbolClass := by
  -- Write the class in degree `1` as a connecting class and move it past the class in degree `d`.
  -- With the witnesses `snocRel` the product becomes the class of a cocycle `z` on `d + 1`
  -- witnesses, and Laplace expansion shows that `z` is the pull-back of the determinant cocycle.
  obtain ⟨ω, hω, h_one⟩ := symbolClass_one k
  refine ⟨unimodularSup_le_preimage_snoc k d, ?_⟩
  rw [h_one]
  let G : Subfunctor (sqZeroExt ⋙ affineSpace k 1) := unimodular.whisker sqZeroExt
  -- The maps `split` are compatible with `fromRel` and with reindexing. So
  -- `(-1) ^ d • (symbolClass ⊗ relFreeAb G)` pulls back to the class of a cocycle `y`.
  obtain ⟨y, hy, h_coc⟩ := map_cocycleClass exists_jouanolouRel_of_unimodular exists_snocRel
    (abTensor.flip.obj (relFreeAb G)) ((-1) ^ d • 𝟙 _)
    (α := sqZeroExt.whiskerLeft (relFreeAb.prod unimodular unimodular)) (snocRel.split k d)
    (fun c x ↦ relFreeAb.tmul_mk_congr fun hx ↦
      .symm (congrArg _ ((dite_eq_right hx).trans congr(.of ⟨⟨_, $(funext nofun)⟩, _⟩))))
    (snocRel.reindexWitness_comp_split k d) (detCocycle _ volumeForm)
  -- The cochain `detTensor` lifts `y` to the sequence of `G` tensored with `hodgeCoeff`. So `y`
  -- followed by the connecting class and `β` is the class of a cocycle `z`.
  have hS := (relFreeAb.shortExact G).2.map_of_exact (abTensor.obj hodgeCoeff)
  let β : (abTensor.obj hodgeCoeff).obj (freeAb.obj G.toFunctor) ⟶ hodgeCoeff :=
    (abTensor.obj hodgeCoeff).map ω ≫ exteriorAlg.mulPairing
  have h_lift_y : abCoker.π (boundary (snocRel k d) d) ≫ y =
      snocRel.detTensor k d ≫ (abTensor.obj hodgeCoeff).map (relFreeAb.π G) :=
    hy.trans (hom_ext fun c t ↦ relFreeAb.tmul_mk_congr fun hx ↦
      congrArg _ (congrArg _ (dite_eq_right hx)))
  let universal : ∀ n, H (relFreeAb ((unimodularSup k d).whisker sqZeroExt))
      (abCoker (boundary (snocRel k d) n)) n :=
    Nat.rec (mk₀ (fromRel (exists_snocRel (k := k) (d := d))))
      (fun _ previous ↦ previous.comp shortExact_cokerBoundary.2.extClass rfl)
  obtain ⟨z, hz, h_lift⟩ := exists_map_extClass_comp shortExact_cokerBoundary.2 hS β
    (universal d) (snocRel.detTensor k d) y h_lift_y
  -- The cocycle `z` sends `((v, x), l)` to `det l • volumeForm (v, x)`.
  have hz_val (c : HodgeTest k) (t : (witnessed (snocRel k d) (d + 1)).obj c) :
      det (fun i ↦ (t.val.snd i).down) • volumeForm.app c
          (.of ((sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c t.val.fst)) =
        z.app c ((abCoker.π (boundary (snocRel k d) (d + 1))).app c (.of t)) :=
    hz c _ _ (snocRel.exists_detTensor_boundary_eq hω t)
  have pullback :
      HodgeH.map (relFreeAb.map (affineSpace.snoc k d) (unimodularSup_le_preimage_snoc k d))
        symbolClass = cocycleClass exists_snocRel z := by
    have comparison := pull_cocycleClass (R' := snocRel k d) (y' := z)
      (y := detCocycle (𝟙 (sqZeroExt ⋙ affineSpace k (d + 1))) volumeForm)
      (α := sqZeroExt.whiskerLeft (relFreeAb.map (affineSpace.snoc k d)
        (unimodularSup_le_preimage_snoc k d)))
      exists_jouanolouRel_of_unimodular exists_snocRel (.id hodgeCoeff)
      (sqZeroExt.whiskerLeft (affineSpace.snoc k d)) {app _ := ↾Prod.snd}
      (fun _ _ ↦ And.left)
      (by
        intro c t
        change (abCoker.π _ ≫ detCocycle (𝟙 _) volumeForm).app c (.of _) =
          z.app c ((abCoker.π _).app c (.of t))
        erw [detCocycle_apply_generator]
        exact hz_val c t)
      (by intros; rfl)
    erw [Comparison.id_pull] at comparison
    exact comparison
  let composed := (cocycleClass exists_snocRel y).comp (hS.extClass.comp (.mk₀ β) rfl) rfl
  refine Eq.trans (b := composed) ?_ ?_
  · change _ = (cocycleClass exists_snocRel y).comp (hS.extClass.comp (.mk₀ β) rfl) rfl
    have map_comp {N N' F F' : AbFunctor (HodgeTest k)} (α : N' ⟶ N) (x : H N F d)
        (ε : H F F' 1) :
        (H.map F α d x).comp ε rfl = H.map F' α (d + 1) (x.comp ε rfl) := by
          simp [H.map, Ext.comp_assoc (h₂₃ := rfl)]
    rw [← h_coc]
    erw [map_comp]
    refine congrArg _ (.symm ?_)
    exact symbolClass_extension_product k (d := d) ω
  · refine Eq.trans (b := cocycleClass exists_snocRel z) ?_ pullback.symm
    change _ = H.push _ z _ (universal (d + 1))
    exact h_lift

end

end GRH
