/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.PointClass.LinePointClass
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.PointClass.PointClassProduct

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Hodge–Tate map does not kill the class of a point of projective space. -/

@[expose] public section

namespace GRH

open CategoryTheory Finset CartesianMonoidalCategory CommAlgCat Fin Polynomial


seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- For a field k with an embedding in QBar_p and any k-point z of projective d-space
`projSpace`, the Hodge–Tate map of weight d does not kill the class cl(z) ∈ Hdg^d.

Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles. -/
lemma projSpace.hodgeTateMap_pointClass_ne_zero {p k} [Field k] [EmbeddedInQpBar p k] {d} z :
  hodgeTateMap d (pointClass (X := projSpace k d) d z) ≠ 0
  := exists_hodgeTateMap_pointClass_line.rec fun η ⟨hη, P⟩ ↦ by
  have c {d} : ∀ z, pointClass d z = pointClass d (@affinePoint k _ d _ 0 0) :=
    Quot.ind fun ⟨⟨u⟩, h⟩ ↦ pointClass_eq_of_functions_eq fun g ↦
    have n {B C z} (ψ : B ⟶ C) x (e : z =
      _ := by erw [mk_eq_mk_iff_cross_mul]; simp [forall_fin_succ] at * <;>
     grind) := congr($((congrArg _ e).trans (g.naturality_apply ψ x)).down 0)
    if hj : _ then (eq_C_of_toLaurent_eq _ _ ((n (ofHom toLaurentAlg) (mk (cons X (C ∘ u ∘ succ))
    (Exists.rec span_eq_top_of_isUnit hj))).symm.trans
      (n (ofHom (LaurentPolynomial.invert.toAlgHom.comp toLaurentAlg)) (affinePoint 0
      (monomial 1 ∘ u ∘ succ)) rfl))).rec fun _ e ↦ (n (ofHom (aeval (u 0))) _).trans ((congr(
    aeval _ $(e).1 = aeval _ $(e).2).mpr (by simp)).trans (n (ofHom (aeval 0)) _).symm)
    else n (𝟙 _) _
  have M {d} (z := @affinePoint k _ d _ 0 0) : hodgeTateMap d.succ (.map (freeAb.map (lineProductMap
    k d)) (pointClass d.succ (affinePoint 0 0))) = 0 ↔ hodgeTateMap d (pointClass d z) = 0 := by
    obtain ⟨⟨ξ, hx⟩, δ, h⟩ := IsChartCovered.pairRestrictBijective.exists_hodgeTateMap_eq d
      (pointClass d z), exists_diagonal_local_terms (hasAtlas k _)
    have C : IsCoincidenceSet (𝟙 _) (constMap z) {z} := by simp [IsCoincidenceSet,
      ConstIfCoincident, constMap, @map_map_structureMap k]
    have S t : HodgeH.scale t (.map (freeAb.map (lift (𝟙 _) (constMap z))) δ.baseChange) = _ :=
      (H.map_comp ..).symm.trans (congr(H.map _ $freeAb.hom_ext _ _).trans (h _ _ _ t _ C fun _ _ A
      _ ↦ ⟨.scalar _ t, rfl, fun _ _ γ _ _ c ↦
      A.eq_comp_of_map_point_eq _ (C.1 _ c.symm) ▸ by
        simp only [structureMap, Matrix.scalar_apply, Matrix.diagonal_const_mulVec]
        repeat erw [sub_zero]⟩).2)
    have w l (n : hodgeTateMap l (pointClass d z) ≠ 0) :=
      Nat.pow_right_injective .refl (EmbeddedInQpBar.toCharZero.cast_injective
      (by simpa [smul_left_inj n, hodgeTateMap_scale] using
      congr((2 : k) ^ l • hodgeTateMap l $(S 1) = hodgeTateMap l $(S 2))))
    let W : CommAlg k ⥤ Type 1 := MonoidalCategoryStruct.tensorObj (projSpace k d) (projSpace k 1)
    let y (j : Fin (d + 1)) : W.obj (of k k) := (affinePoint j 0, affinePoint 0 ![j])
    have F {B v u} : lineProductMap k d B (v, u) = (projSpace ..).map structureMap
        (affinePoint 0 0) → ∀ [IsLocalRing B], ∃ j, (v, u) = W.map structureMap (y j) :=
      v.induction_on₂ u fun _ _ e _ ↦
        (exists_eq_single_of_mul_eq_zero _ _ (by simpa using mk_eq_mk_iff_cross_mul.1 e ·.succ 0)).2
    have coincidence : IsCoincidenceSet (constMap (affinePoint 0 0)) (lineProductMap k d)
        (univ.image y) := by
      refine ⟨fun (v, u) e ↦ ?_, forall_mem_image.2 fun j _ ↦ ?_,
        fun _ K _ e ↦ let := K.toField; exists_mem_image.2 ((F e).imp (⟨mem_univ ·, ·⟩))⟩
      · obtain ⟨j, hj⟩ := F e
        rw [hj]
        symm
        erw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      · exact mk_eq_mk_iff_cross_mul.2 (by simp [forall_fin_succ])
    let product : HodgeH (abTensor (freeAb (projSpace k d)) (freeAb (projSpace k 1))) (d + 1) :=
      _root_.GRH.cup exteriorAlg.mulPairing (pointClass d z)
        (pointClass 1 (affinePoint 0 0)) (add_comm 1 d)
    have each (point : W.obj (of k k)) :
        pointClass (d + 1) point = HodgeH.map (freeAb.prod (projSpace k d) (projSpace k 1))
          product := by
      rcases point with ⟨v, u⟩
      refine (IsPointSum.cup_pointClass (X := projSpace k d)
        (Y := projSpace k 1) ⟨v, u⟩).symm.trans ?_
      unfold product
      erw [c v, c u, c z]
    have cardinality : (univ.image y).card ≠ 0 := by simp [Finset.ext_iff]
    have classFormula : HodgeH.map (freeAb.map (lineProductMap k d))
        (pointClass (d + 1) (affinePoint 0 0)) =
      (univ.image y).card • HodgeH.map (freeAb.prod (projSpace k d) (projSpace k 1)) product := by
      rw [(exists_diagonal_pointClass.choose_spec _).2.2 (lineProductMap k d) _ coincidence]
      exact sum_eq_card_nsmul fun pt _ ↦ each pt
    trans PairH.map (freeAb.prod (projSpace k d) (projSpace k 1))
      (HodgeTatePair.cross (restrictToPairs η) (restrictToPairs ξ)) = 0
    · rw [classFormula, map_nsmul, hodgeTateMap_map]
      unfold product
      erw [hodgeTateMap_cup, sum_eq_single d _ (by simp)]
      · simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, add_tsub_cancel_left, mul_one,
          Even.add_self, Even.neg_pow, one_pow, isValue, hη, one_smul, ← Nat.cast_smul_eq_nsmul k,
          Nat.cast_add, Nat.cast_one, hx, LinearMap.smul_apply, isUnit_iff_ne_zero, ne_eq,
          Nat.cast_eq_zero, cardinality, not_false_eq_true, IsUnit.smul_eq_zero]
        erw [(PairH.map (freeAb.prod (projSpace k d) (projSpace k 1))).map_smul]
        exact smul_eq_zero_iff_right (Nat.cast_add_one_ne_zero d)
      · intro l _ notDegree
        simp [Not.imp_symm (w l) notDegree]
    rw [hx]
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [h, map_zero]
      exact (PairH.map (freeAb.prod (projSpace k d) (projSpace k 1))).map_zero⟩
    let x := _root_.GRH.cup (PadicTest.genericAlg ⋙ forget₂ _ (AlgCat ℂ_[p])).mulPairing
      ξ η (add_comm 2 (d + d))
    have restriction : restrictToPairs
        (N := abTensor (freeAb (projSpace k d)) (freeAb (projSpace k 1))) x =
        HodgeTatePair.cross (restrictToPairs η) (restrictToPairs ξ) := by
      let comparison := Comparison.restrict HodgeTatePair.toTest genericCoeff
      let F := HodgeTatePair.toTest ⋙ genericCoeff
      let μ : abTensor F F ⟶ F := HodgeTatePair.toTest.whiskerLeft
        (PadicTest.genericAlg ⋙ forget₂ _ (AlgCat ℂ_[p])).mulPairing
      have equality := comparison.pull_cup (μ' := μ) (η := HodgeTatePair.toGeneric)
        (abTensor_hom_ext fun _ _ _ ↦ rfl) ξ η (add_comm 2 (d + d))
      exact (congrArg Abelian.Ext.toTotalH equality).trans (TotalH.cup_of μ ..).symm
    have productIso :=
      Functor.isIso_whiskerLeft genericOver (freeAb.prod (projSpace k d) (projSpace k 1))
    have zero : x = 0 := by
      refine IsChartCovered.pairRestrictBijective.injective_restrictToPairs.comp
        (IsCohomEquiv.of_isIso
          (genericOver.whiskerLeft (freeAb.prod (projSpace k d) (projSpace k 1))) ..).1
        ((restrictToPairs_map (freeAb.prod (projSpace k d) (projSpace k 1)) x).trans ?_)
      rw [restriction]
      refine h.trans ?_
      let productMap := genericOver.whiskerLeft (freeAb.prod (projSpace k d) (projSpace k 1))
      let pull := H.mapₗ (R := k) genericCoeff productMap (d + d + 2)
      exact ((restrictToPairs (n := d + d + 2)).comp pull).map_zero.symm
    rw [P ξ zero, map_zero]
  refine mt (M z).2 (d.rec (mt (congrArg (PairH.map (freeAb.map (lift (constMap (affinePoint 0 0))
    (𝟙 _))))) fun e ↦ ?_) fun _ ↦ mt (by simp [hodgeTateMap_map, M.1 ·]))
  erw [← hodgeTateMap_map, ← HodgeH.map_comp, ← freeAb.map_comp, show _ ≫ _ = 𝟙
    _ by ext _ ⟨⟩; erw [mk_eq_mk_iff_cross_mul]; simp, freeAb.map_id, H.map_id, hη, map_zero,
    map_eq_zero_iff _ IsChartCovered.pairRestrictBijective.injective_restrictToPairs] at e
  simpa using PadicTest.eq_zero_of_algebraMap_genericRing ⟨Unit, _, Pi.constRingHom ..⟩ 1
    congr(($(show 𝟙 genericCoeff = 0 by simpa [cup, e] using P (.mk₀ _)).app _ ⟨_⟩).down)

end GRH
