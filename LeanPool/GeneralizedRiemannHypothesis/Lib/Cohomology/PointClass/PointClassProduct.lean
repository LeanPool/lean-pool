/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Hodge.FixedPointFormula

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Hodge class of a point of a product is the product of point classes. -/

@[expose] public section

namespace GRH

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

open CommAlgCat CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor relFreeAb


private lemma relativeMap_eq {k : Type} [Field k] {V W : CommAlg k ⥤ Type 1}
    {S : Subfunctor V} {T : Subfunctor W} {f g : V ⟶ W} (e : f = g)
    (hf : S ≤ T.preimage f) (hg : S ≤ T.preimage g) :
    relFreeAb.map f hf = relFreeAb.map g hg := by
  subst g
  rfl

private lemma pull_cup_along_pair {k : Type} [Field k] [CharZero k] {d : ℕ} {R : CommAlg k}
    {X Y : CommAlg k ⥤ Type 1} {U : Subfunctor X} {W : Subfunctor Y} {T S : Subfunctor (reprBy R)}
    (s : X.obj R) (t : Y.obj R) (hT : T ≤ U.preimage (pointMap s))
    (hS : S ≤ W.preimage (pointMap t)) (x : HodgeH (relFreeAb U) d) (y : HodgeH (relFreeAb W) 1) :
    HodgeH.map (relFreeAb.map (pointMap (Y := X ⊗ Y) (A := R) (s, t)) (sup_le_sup hT hS))
        (HodgeH.map (relFreeAb.prod U W) (cup exteriorAlg.mulPairing x y (add_comm 1 d) :)) =
      HodgeH.map (relFreeAb.map (lift (𝟙 (reprBy R)) (𝟙 (reprBy R))) le_rfl ≫ relFreeAb.prod T S)
        (cup exteriorAlg.mulPairing (x.map (relFreeAb.map (pointMap s) hT))
          (y.map (relFreeAb.map (pointMap t) hS)) (add_comm 1 d) :) := by
  refine (HodgeH.map_comp (relFreeAb.map (pointMap (Y := X ⊗ Y) (s, t))
    (sup_le_sup hT hS)) (relFreeAb.prod U W) _).symm.trans ?_
  exact cup_map (γ' := (HodgeTest.sqZeroExt (k := k)).whiskerLeft
    (relFreeAb.map (lift (𝟙 (reprBy R)) (𝟙 (reprBy R))) le_rfl ≫ relFreeAb.prod T S))
    _ x y _ (whiskerLeft _ (relFreeAb.map _ hT)) (whiskerLeft _ (relFreeAb.map _ hS))
    (hom_ext (U := (T ⊔ S).whisker _))

/-- Over a field `k` of characteristic `0`, let `X` and `Y` have atlases of dimensions `d` and `1`.
Let `z` be a `k`-point of `X × Y`. Take the classes of `z.1` and `z.2` and multiply them with the
wedge product of coefficients. Pull the product back along `ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y]`. The result is
the class of `z`, in degree `d + 1` of the Hodge cohomology of `X × Y`. -/
lemma IsPointSum.cup_pointClass {k : Type} [Field k] [CharZero k] {d : ℕ}
    {X Y : CommAlg k ⥤ Type 1} [HasAtlas d X] [HasAtlas 1 Y] (z : (X ⊗ Y).obj (CommAlgCat.of k k)) :
    HodgeH.map (freeAb.prod X Y)
        (cup (exteriorAlg (k := k)).mulPairing (pointClass d z.1) (pointClass 1 z.2)
          (add_comm 1 d)) =
      pointClass (d + 1) z := by
  -- The product of the local classes `x`, `y` of `z.1`, `z.2` is a class relative to
  -- `U = (X ∖ z.1) × Y ∪ X × (Y ∖ z.2)`. By excision we compare it with a local class `ξ` of `z` on
  -- the product chart, where both come from the universal symbol `symbolClass`, by
  -- `symbolClass_succ`. By `exists_diagonal_pointClass` local classes exist, and `pointClass` is
  -- the image of any of them.
  obtain ⟨x, x_pt⟩ : ∃ x : HodgeH (relFreeAb (offPoints {z.1})) d, IsPointSum {z.1} 1 x :=
    (exists_diagonal_pointClass.choose_spec z.1).1
  obtain ⟨y, y_pt⟩ : ∃ y : HodgeH (relFreeAb (offPoints {z.2})) 1, IsPointSum {z.2} 1 y :=
    (exists_diagonal_pointClass.choose_spec z.2).1
  have cl_fst : pointClass d z.1 = .map (π _) x :=
    (x_pt.map_eq_smul_pointClass.trans (one_smul ..)).symm
  have cl_snd : pointClass 1 z.2 = .map (π _) y :=
    (y_pt.map_eq_smul_pointClass.trans (one_smul ..)).symm
  -- Charts `a ∋ z.1`, `b ∋ z.2` and functions `g`, `g'` on them that cut out these points, with
  -- `x = [dg / g]` on `a` and `y = [dg' / g']` on `b`.
  obtain ⟨a, g, ha, hx⟩ := x_pt z.1 rfl
  obtain ⟨b, g', hb, hy⟩ := y_pt z.2 rfl
  let left : a.R ⟶ (a.prod b).R := tensorInl
  let right : b.R ⟶ (a.prod b).R := tensorInr
  let G : Fin (d + 1) → (a.prod b).R :=
    @Fin.snoc d (fun _ ↦ (a.prod b).R) (left ∘ g) (right (g' 0))
  have head_eq (i : Fin d) : G i.castSucc = left (g i) :=
    @Fin.snoc_castSucc d (fun _ ↦ (a.prod b).R) (right (g' 0)) (left ∘ g) i
  have tail_eq : G (Fin.last d) = right (g' 0) :=
    @Fin.snoc_last d (fun _ ↦ (a.prod b).R) (right (g' 0)) (left ∘ g)
  have cut : CutsOutLocus (X ⊗ Y) (ComesFromPoints {z}) (a.prod b).point G := fun C α ↦ by
    have hz₁ := hx.1 C (left ≫ α)
    rw [Ideal.span_le, Set.range_subset_iff, Fin.forall_fin_succ']
    rw [tail_eq]
    simp only [head_eq, SetLike.mem_coe]
    change ((∀ i, g i ∈ RingHom.ker (left ≫ α).hom.toRingHom) ∧
        g' 0 ∈ RingHom.ker (right ≫ α).hom.toRingHom) ↔
      ComesFromPoints {z} C ((X ⊗ Y).map α (X.map left a.point, Y.map right b.point))
    have hr : g' 0 ∈ RingHom.ker (right ≫ α).hom.toRingHom ↔ ComesFromPoints {z.2} C
        (Y.map (right ≫ α) b.point) := by
      simpa only [Ideal.span_le, Set.range_subset_iff, Fin.forall_fin_one,
          SetLike.mem_coe] using hy.1 C (right ≫ α)
    have hl : (∀ i, g i ∈ RingHom.ker (left ≫ α).hom.toRingHom) ↔ ComesFromPoints {z.1} C
        (X.map (left ≫ α) a.point) := by
      simpa only [Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe] using hz₁
    rw [hl, hr]
    simp only [ComesFromPoints, Set.mem_singleton_iff, exists_eq_left]
    refine (Prod.ext_iff.trans ?_).symm
    change (X.map α (X.map left a.point) = X.map structureMap z.1 ∧
      Y.map α (Y.map right b.point) = Y.map structureMap z.2) ↔ _
    rw [← X.map_comp_apply, ← Y.map_comp_apply]
  obtain ⟨ξ, ξ_local, ξ_pt⟩ :=
    (a.prod b).exists_isLocalSymbol cut ((range_pointMap_prod ..).ge _ ⟨ha, hb⟩)
  let U : Subfunctor (X ⊗ Y) :=
    (offPoints {z.1}).preimage (fst X Y) ⊔ (offPoints {z.2}).preimage (snd X Y)
  -- A point that avoids `z.1` or `z.2` in its coordinate avoids `z`.
  have hU : U ≤ (offPoints (X := X ⊗ Y) {z}).preimage (𝟙 _) := by
    rintro _ _ (h | h) _ _ hK ⟨_, ⟨⟩, e⟩ <;> exact h _ _ hK ⟨_, rfl, by injections⟩
  let η : HodgeH (relFreeAb U) (d + 1) :=
    HodgeH.map (relFreeAb.prod ..) (cup exteriorAlg.mulPairing x y (add_comm 1 d) :)
  have η_eq : η = ξ.map (relFreeAb.map (𝟙 _) hU) := by
    -- A point off the product chart is off `a` or off `b`, so it has a neighbourhood in `U`.
    have near (K) (hK : IsField K.carrier) (q) (hq : q ∉ (a.prod b).locus.obj K) :
        ∃ O, IsOpenSub O ∧ q ∈ O.obj K ∧ O ≤ U := by
      obtain hq | hq := not_and_or.1 fun h ↦ hq ((range_pointMap_prod a b).ge K h)
      · obtain ⟨O, hO_open, hqO, hO_le⟩ := exists_isOpenSub_le_offPoints ha hK hq
        exact ⟨_, hO_open.preimage _, hqO, fun _ _ h ↦ .inl (hO_le _ h)⟩
      · obtain ⟨O, hO_open, hqO, hO_le⟩ := exists_isOpenSub_le_offPoints hb hK hq
        exact ⟨_, hO_open.preimage _, hqO, fun _ _ h ↦ .inr (hO_le _ h)⟩
    -- By excision it suffices to compare pull-backs to the product chart. That of `η` is the
    -- product of the symbols of `g ⊗ 1` and `1 ⊗ g'` (`pull_cup_along_pair`, `hx`, `hy`).
    refine (hodge_excision (a.prod b).isOpenSub near (by rfl) _).1
      ((pull_cup_along_pair ..).trans
        ((congrArg _ (congrArg₂ (fun u v ↦ cup _ u v _) (hx.map _).2.2 (hy.map _).2.2)).trans ?_))
    change _ =
      (ξ.map (relFreeAb.map (𝟙 _) hU)).map (relFreeAb.map (pointMap (a.prod b).point) le_rfl)
    -- Read `pull_cup_along_pair` backwards: this is the pull-back, along `(g ⊗ 1, 1 ⊗ g')`, of the
    -- product of the universal symbols on `𝔸^d × 𝔸^1`.
    erw [one_smul, one_smul, ← pull_cup_along_pair]
    -- `symbolClass_succ` turns the product into `[dG / G]`, the pull-back of `ξ` by `ξ_local`.
    obtain ⟨symbol_le, symbol_eq⟩ := symbolClass_succ (k := k) (d := d)
    let A := (a.prod b).R
    let V := U.preimage (pointMap (a.prod b).point)
    let V' := (offPoints (X := X ⊗ Y) {z}).preimage (pointMap (a.prod b).point)
    let pairs := pointMap (Y := affineSpace k d ⊗ affineSpace k 1) (A := A)
      (⟨left ∘ g⟩, ⟨right ∘ g'⟩)
    have v_le : V ≤ V' := fun K q h ↦ hU K h
    have pairs_le : V ≤
        ((unimodular (k := k) (d := d)).preimage (fst ..) ⊔
          (unimodular (k := k) (d := 1)).preimage (snd ..)).preimage pairs := by
      intro K q h
      rcases h with h | h
      · exact Or.inl ((hx.map left).1.preimage_fieldLocus_not.le K h)
      · exact Or.inr ((hy.map right).1.preimage_fieldLocus_not.le K h)
    let pairMap := relFreeAb.map pairs pairs_le
    let snocMap := relFreeAb.map (affineSpace.snoc ..) symbol_le
    let coords := pointMap (Y := affineSpace k (d + 1)) (A := A) ⟨G⟩
    let pointChart : relFreeAb V' ⟶ relFreeAb (offPoints (X := X ⊗ Y) {z}) :=
      relFreeAb.map (pointMap (a.prod b).point) le_rfl
    let forgotten := relFreeAb.map (U' := V) (U := V') (𝟙 _) v_le
    let symbolMap : relFreeAb V' ⟶ relFreeAb (unimodular (k := k) (d := d + 1)) :=
      relFreeAb.map coords cut.preimage_fieldLocus_not.le
    have pulled : HodgeH.map pointChart ξ = HodgeH.map symbolMap symbolClass :=
      ξ_local.2.2.trans (one_smul ..)
    refine (congrArg (HodgeH.map pairMap) symbol_eq).trans ((HodgeH.map_comp ..).symm.trans ?_)
    have diag : pairMap ≫ snocMap = forgotten ≫ symbolMap := by
      have same : pairs ≫ affineSpace.snoc k d = (𝟙 (reprBy A)) ≫ coords := by
        dsimp only [pairs, coords]
        rw [Category.id_comp]
        exact pointMap_comp (A := A) (⟨left ∘ g⟩, ⟨right ∘ g'⟩)
          (affineSpace.snoc k d)
      dsimp only [pairMap, snocMap, forgotten, symbolMap]
      exact (relFreeAb.map_comp ..).trans
        ((relativeMap_eq same _ _).trans (relFreeAb.map_comp ..).symm)
    let Vmap : relFreeAb V ⟶ relFreeAb U := relFreeAb.map (pointMap (a.prod b).point) le_rfl
    let forgetMap := relFreeAb.map (𝟙 _) hU
    have diag' : forgotten ≫ pointChart = Vmap ≫ forgetMap :=
      relFreeAb.hom_ext (fun K σ ↦ by rfl)
    calc
      _ = HodgeH.map (forgotten ≫ symbolMap) symbolClass := congrArg (fun m ↦ HodgeH.map m _) diag
      _ = HodgeH.map forgotten (HodgeH.map symbolMap symbolClass) := HodgeH.map_comp ..
      _ = HodgeH.map forgotten (HodgeH.map pointChart ξ) := congrArg _ pulled.symm
      _ = HodgeH.map (forgotten ≫ pointChart) ξ := (HodgeH.map_comp ..).symm
      _ = HodgeH.map (Vmap ≫ forgetMap) ξ := congrArg (fun m ↦ HodgeH.map m ξ) diag'
      _ = _ := HodgeH.map_comp ..
  rw [cl_fst, cl_snd]
  -- The left side is the image of `η`, hence of `ξ`, in the cohomology of `X ⊗ Y`.
  refine (cup_map _ _ _ _ (whiskerLeft _ (π _)) (whiskerLeft _ (π _)) rfl).symm.trans
    ((HodgeH.map_comp (π U) (relFreeAb.prod ..) _).trans ((congrArg _ η_eq).trans ?_))
  simp only [← HodgeH.map_comp, π_map]
  have freeId : freeAb.map (𝟙 (X ⊗ Y)) = 𝟙 (freeAb.obj (X ⊗ Y)) :=
    freeAb.map_id _
  erw [freeId, Category.id_comp]
  exact ξ_pt.map_eq_smul_pointClass.trans (one_smul ..)

end GRH
