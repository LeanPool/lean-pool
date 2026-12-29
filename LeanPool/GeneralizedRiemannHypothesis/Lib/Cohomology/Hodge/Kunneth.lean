/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Duality.Contraction
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Hodge.DepthVanishing

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Künneth formula in Hodge cohomology, surjectivity of the cross product. -/

@[expose] public section

namespace GRH

open Algebra.TensorProduct AddSubmonoid CategoryTheory Comparison CommAlgCat IsCohomEquiv Finset
  Finsupp TotalH TensorProduct CartesianMonoidalCategory MonoidalCategory Module.Basis Abelian.Ext

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
private lemma isLerayHirschBasis_forms {k : Type} [Field k] (c c' : HodgeTest k) :
    let b := (ofVectorSpace k c.baseAlg).smulTower c.formBasis
    IsLerayHirschBasis (Φ := abTensor.flip (freeAb (reprBy c)))
      (fun j ↦ mk₀ ((abTensor _).map ((homReprEquiv c hodgeCoeff).symm ⟨b j⟩) ≫
        exteriorAlg.mulPairing)) (freeAb (reprBy c')) := by
  let b := (ofVectorSpace k c.baseAlg).smulTower c.formBasis
  change IsLerayHirschBasis _ _
  let product : HodgeTest k := ⟨c'.baseAlg ⊗ c.baseAlg, c'.Index ⊕ₗ c.Index⟩
  let left : c' ⟶ product := ⟨ofHom includeLeft, semilinearOfBasis _ fun i ↦ Pi.single (.inl i) 1⟩
  let right : c ⟶ product := ⟨ofHom includeRight, semilinearOfBasis _ fun i ↦ Pi.single (.inr i) 1⟩
  have atLeft (i : c'.Index) : left.snd (Pi.single i 1) = Pi.single (Sum.inl i) 1 :=
    semilinearOfBasis_single ..
  have atRight (i : c.Index) : right.snd (Pi.single i 1) = Pi.single (Sum.inr i) 1 :=
    semilinearOfBasis_single ..
  let z : (reprBy c' ⊗ reprBy c) product := (⟨left⟩, ⟨right⟩)
  let s {c I} g (ε : I → ℤˣ) := ((HodgeTest.formBasis.reindex g).groupSMul
    ε).repr.symm.toAddEquiv.trans (.trans (.symm .ulift) (sectionEquiv (@hodgeCoeff k _) c))
  have representable (B : HodgeTest k) : Function.Bijective (pointMap z B) := by
    refine .of_existsUnique _ fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ?_
    obtain ⟨χ, ⟨hχleft, hχright⟩, unique⟩ := existsUnique_tensor_desc f.1 g.1
    let v : product.Index → B.Index → B.baseAlg :=
      Sum.elim (fun i ↦ f.snd (Pi.single i 1)) fun i ↦ g.snd (Pi.single i 1)
    let φ : product ⟶ B := ⟨χ, semilinearOfBasis _ v⟩
    have atBasis (j : product.Index) : φ.snd (Pi.single j 1) = v j := semilinearOfBasis_single ..
    have leftComp : left ≫ φ = f :=
      HodgeTest.hom_ext hχleft fun i ↦ (congrArg φ.snd (atLeft i)).trans (atBasis _)
    have rightComp : right ≫ φ = g :=
      HodgeTest.hom_ext hχright fun i ↦ (congrArg φ.snd (atRight i)).trans (atBasis _)
    refine ⟨⟨φ⟩, Prod.ext (congrArg ULift.up leftComp) (congrArg ULift.up rightComp), ?_⟩
    rintro ⟨ψ⟩ ⟨⟩
    refine congrArg ULift.up (HodgeTest.hom_ext (unique _ ⟨rfl, rfl⟩) ?_)
    rintro (i | i)
    · exact ((atBasis (.inl i)).trans (congrArg ψ.snd (atLeft i))).symm
    · exact ((atBasis (.inr i)).trans (congrArg ψ.snd (atRight i))).symm
  have wedge (S : Finset c'.Index) (T : Finset c.Index) :
      ∃ ε : ℤˣ, exteriorMap left.snd (c'.formBasis S) * exteriorMap right.snd (c.formBasis T) =
        ε • product.formBasis (S.disjSum T) := by
    have hLeft : exteriorMap left.snd (c'.formBasis S) = product.formBasis (S.map .inl) :=
      exteriorMap_formBasis left (.sumLexInl ..) atLeft S
    have hRight : exteriorMap right.snd (c.formBasis T) = product.formBasis (T.map .inr) :=
      exteriorMap_formBasis right (.sumLexInr ..) atRight T
    have disjoint : Disjoint (S.map .inl) (T.map .inr) := disjoint_map_inl_map_inr S T
    have union : (S.map .inl).disjUnion (T.map .inr) disjoint = S.disjSum T := by aesop
    rw [hLeft, hRight, ← union]
    exact ⟨_, ExteriorAlgebra.basis_mul_of_disjoint (I := product.Index) _
      ⟨_, rfl⟩ ⟨_, rfl⟩ disjoint⟩
  choose ε hε using wedge
  refine ((of_isIso (freeAb.map (isoOfAppBijective (pointMap z) representable).hom ≫
    freeAb.prod ..)).bijective_totalH.of_comp_iff' _).1
    ((bijective_iff_of_comm_sq (curryAddEquiv.surjective.forall.2 (·.induction_linear
    (by simp [↓map_zero]) (by simp_all [↓map_add, -mapRange.addEquiv_apply])
    fun ⟨⟨i, T⟩, S⟩ r ↦ ?_))
    (mapRange.addEquiv (s 1 1)).bijective (s sumEquiv.toEquiv (Function.uncurry ε)).bijective).1
    ((equivFinsuppOfBasisRight b).symm ≪≫ₗ (c.formBasis.repr.restrictScalars _).lTensor _ ≪≫ₗ
    finsuppTensorFinsupp ..).bijective)
  simp only [asIso_hom, Functor.flip_obj_obj, Functor.comp_obj, AlgCat.forget₂_module_obj,
    ModuleCat.forget₂_obj, smulTower_apply, coe_ofVectorSpace, groupSMul, coe_reindex, one_smul,
    coe_curryAddEquiv, curry_single, mapRange.addEquiv_apply, AddEquiv.coe_trans, AddEquiv.coe_mk,
    coe_repr_symm, Module.Basis.coe_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
    LinearEquiv.invFun_eq_symm, LinearEquiv.symm_symm, Equiv.coe_fn_mk, mapRange_single,
    Function.comp_apply, linearCombination_single, lerayHirsch_single, LinearEquiv.trans_apply,
    equivFinsuppOfBasisRight_symm_apply, zero_tmul, sum_single_index, LinearEquiv.lTensor_tmul,
    LinearEquiv.restrictScalars_apply, map_smul, repr_self, smul_single, smul_eq_mul, mul_one,
    finsuppTensorFinsupp_single, AddEquiv.trans_apply, Pi.smul_apply', Function.uncurry_apply_pair,
    s, b]
  conv_lhs => erw [map_homClass, homClass_comp_homClass_comp, ← homClass_comp]
  refine congrArg _ ((Equiv.eq_symm_apply _).2 (congr(exteriorAlg.mulPairing _ ($(add_zero _) ⊗ₜ
    $(add_zero _))).trans (congrArg _ (?_ : exteriorMap z.1.down.2 _ * exteriorMap z.2.down.2 _ =
    _))))
  change exteriorMap left.snd (r • c'.formBasis S) *
      exteriorMap right.snd (i.val • c.formBasis T) = _
  rw [exteriorMap_smul, exteriorMap_smul, smul_mul_smul, hε]
  have scalar : left.fst r * right.fst i.val = r ⊗ₜ[k] i.val :=
    (tmul_mul_tmul ..).trans (by simp)
  exact congrArg (fun a : product.baseAlg ↦ a • (ε S T • product.formBasis (S.disjSum T))) scalar

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor in
/-- Künneth: over a field k of characteristic 0, if X has an atlas of dimension d, every class
in Hdg^n(X × X) is a finite sum of cross products x × y of Hodge classes on X. -/
lemma kunneth {k} [Field k] [CharZero k] {X d n} [hX : HasAtlas d X] (z : HodgeH _ n) :
    z ∈ AddSubmonoid.closure {z | ∃ a b e,
  ∃ (x : HodgeH (freeAb.obj X) a) (y : HodgeH (freeAb.obj X) b), z = .map (freeAb.prod X X)
  (_root_.GRH.cup (@exteriorAlg k _).mulPairing x y e :)} :=
  hX.exists_isCharting.elim fun V ⟨h, t⟩ ↦ by
  have hU := hasZariskiDescent_hodgeCoeff (h.whisker _)
  have u {P} (hP : IsClosedClass P) (h : ∀ c, P (freeAb _)) : P (freeAb (V.whisker _).toFunctor) :=
    t _ (hP.comap (restrictAlong _)) fun b _ ↦
    hP.of_bijective _ b.exists_univPoint.choose_spec.2 (h _)
  refine (mem_map_iff_mem (((hU.preimage (fst ..)).inf (hU.preimage (snd ..))).isCohomEquiv n).1).1
    ((DirectSum.of_eq_same ..).subst ((((of_isIso (freeAb.map (NatIso.ofComponents fun _ ↦
    (Equiv.Set.prod ..).toIso).hom ≫ freeAb.prod (V.whisker _).toFunctor _)).bijective_totalH.comp
    (u (isClosedClass_lerayHirsch (Φ := abTensor _) (θ := fun i : Σ n,
    ofVectorSpaceIndex k (H _ _ n) ↦ H.push _ exteriorAlg.mulPairing _ (i.2.val.mapExactFunctor
    (abTensor.flip _)))) fun c ↦ ?_)).2.forall (p := (· n ∈ _))).2 (·.induction_linear (by simp)
    (by simp_all [add_mem]) fun ⟨a, x, _⟩ y ↦ ((hU.isCohomEquiv _).2 x).elim fun _ e ↦ ?_) _))
    -- U × c: the basis of H(U) is exchanged for a basis b of the forms on c
  · let b := (ofVectorSpace k _).smulTower c.formBasis
    refine (bijective_iff_of_comm_sq (·.induction_linear (by simp [↓map_zero])
      (by simp_all [↓map_add]) fun i r ↦ ?_) (curryAddEquiv.trans
      (mapRange.addEquiv (b.repr.symm.toAddEquiv.trans (.trans (.symm .ulift) (sectionEquiv
      hodgeCoeff _))))).bijective (u (isClosedClass_lerayHirsch (Φ := abTensor.flip _) (θ := fun j ↦
      mk₀ ((abTensor _).map ((homReprEquiv c hodgeCoeff).symm ⟨b j⟩) ≫ exteriorAlg.mulPairing)))
      fun c' ↦ ?_)).1 (Finsupp.domLCongr (.prodComm ..) ≪≫ₗ curryLinearEquiv k ≪≫ₗ
      mapRange.linearEquiv (DFinsupp.basis fun _ ↦ ofVectorSpace ..).repr.symm).bijective
    · simp only [Functor.flip_obj_obj, AddEquiv.trans_apply, coe_curryAddEquiv, curry_single,
        mapRange.addEquiv_apply, AddEquiv.coe_trans, AddEquiv.coe_mk, coe_repr_symm,
        AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.invFun_eq_symm,
        LinearEquiv.symm_symm, Equiv.coe_fn_mk, mapRange_single, Function.comp_apply,
        linearCombination_single, Functor.comp_obj, AlgCat.forget₂_module_obj,
        ModuleCat.forget₂_obj,
        DFinsupp.basis, LinearEquiv.trans_symm, DFinsupp.mapRange.linearEquiv_symm,
        LinearEquiv.trans_apply, domLCongr_apply, domCongr_apply, equivMapDomain_single,
        Equiv.prodComm_apply, curryLinearEquiv_apply, Prod.fst_swap, Prod.snd_swap,
        mapRange.linearEquiv_apply, sigmaFinsuppLequivDFinsupp_apply, AddEquiv.toEquiv_eq_coe,
        Equiv.toFun_as_coe, EquivLike.coe_coe, sigmaFinsuppAddEquivDFinsupp_apply,
        sigmaFinsuppEquivDFinsupp_single, DFinsupp.mapRange.linearEquiv_apply, repr_symm_apply,
        coe_ofVectorSpace, DFinsupp.mapRange_single, DFinsupp.single_smul]
      conv_rhs => rw [lerayHirsch_single, TotalH.smul_eq_comp, map_comp_assoc, map_homClass,
        ← homClass_comp]
      conv_lhs =>
        erw [lerayHirsch_single, map_homClass]
        dsimp only [AddEquiv.toFun_eq_coe, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
          EquivLike.coe_coe]
        erw [(mk₀_bijective ..).1 ((push_homReprEquiv_symm
          (K := hodgeCoeff) (N := hodgeCoeff) (CoeffAction.act r).asHom c
            (ULift.up (b i.2) : ULift (_root_.ExteriorAlgebra c.baseAlg (c.Index →
                c.baseAlg)))).symm.trans
            (mk₀_comp_mk₀ ..)), toTotalH, ← of_comp_homClass,
          ← map_of, ← TotalH.comp_assoc_of_sq (naturality (abTensor.flip.map _) _), ← homClass_comp]
      congr 2
      exact abTensor_hom_ext fun _ _ _ ↦
        congrArg _ ((mul_smul_comm r ..).trans (smul_mul_assoc ..).symm)
    · exact isLerayHirschBasis_forms c c'
    -- U × U: every class is a sum of products of classes that extend to X
  · apply y.induction_on ..
    · simp_all only [Functor.comp_obj, single_zero, Function.comp_apply, map_zero,
        DirectSum.zero_apply, zero_mem]
    · simp_all only [Functor.comp_obj, Function.comp_apply, lerayHirsch_single, map_of, comp_of,
        zero_add, DirectSum.of_apply, dite_mem, zero_mem, implies_true, and_true,
        (hU.isCohomEquiv _).2.forall]
      exact fun | _, _, rfl => e ▸ ⟨_, subset_closure ⟨a, by tauto⟩, (H.map_comp ..).symm.trans
        ((cup_map (h := freeAb.hom_ext) ..).trans (congrArg _ (comp_assoc_of_third_deg_zero ..)))⟩
    · simp_all only [Functor.comp_obj, Function.comp_apply, lerayHirsch_single, single_add,
        map_add, DirectSum.add_apply, add_mem, implies_true]

end GRH
