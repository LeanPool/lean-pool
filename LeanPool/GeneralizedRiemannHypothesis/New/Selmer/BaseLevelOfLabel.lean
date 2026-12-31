/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.TaylorWiles.HeckeAlgebra
public import LeanPool.GeneralizedRiemannHypothesis.New.Trace.LabelRigidity
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.LabelledColumns

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: An auxiliary pair with apt labels c gives a `BaseLevel` of forms containing the image of
the idempotent of c. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Space

attribute [-simp] Set.Sum.elim_range

attribute [local simp] Finsupp.sum MonoidAlgebra.lift_apply Representation.asAlgebraHom_def
  twistedLabel

private lemma hasParahoricType_at_twist {P} {D : Data P} {r n} [Fintype r] [Fintype n]
    (O : AuxPair D.E r n) (i : O.TwistIndex)
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.κ, O.detExp))}
    (u : levelSpace π O.levelGroup O.levelChar)
    (action : ∀ k, π (atSplit (O.apart.star_ne (.inr i) (.inr i)) k) =
      (stdSpace D.E n).formTranslation (O.κ, O.detExp)
        (atSplit (O.apart.star_ne (.inr i) (.inr i)) k)) :
    HasParahoricType u.val.val (O.apart.star_ne _ (.inr i)) (ρ := Empty) .ofIsEmpty
      (fun x ↦ if x ∈ Set.range O.incl then (2 : Fin 3) else 1) 1 ![1, (O.ψ _)⁻¹]
      fun _ ↦ u.val.val := by
  refine ⟨?_, fun k emptyBlock a emptyBlockEq ↦
    congr($(action _ ▸ levelSpace_levelOf_apply u.property _ ⟨_,
      (Subgroup.mulSingle_mem_pi ..).2 fun _ ↦ (mem_rangeParabolic_iff _).2 fun _ _ _ ↦
      a ?_⟩ (reduceFamily_atSplit ..)).val).trans ?_⟩
  · intro x
    have outside : x ∉ Set.range (Function.Embedding.ofIsEmpty : Empty ↪ n) :=
      fun ⟨j, _⟩ ↦ nomatch j
    have nonzero : (if x ∈ Set.range O.incl then (2 : Fin 3) else 1) ≠ 0 := by
      split <;> omega
    exact iff_of_false nonzero outside
  case refine_2 | refine_3 =>
    rename_i y x outside
    have member : O.incl y ∈ Set.range O.incl := ⟨y, rfl⟩
    simp only [outside, member, ↓reduceIte]
    change (1 : ℕ) < 2
    omega
  case refine_4 =>
    simp only [AuxPair.auxLevelChar, Sum.elim_inr, Pi.inv_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      SetLike.val_smul, Nat.reduceAdd, Fin.prod_univ_two,
      Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    let reduced : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL n (ResField (O.placeAt j)) :=
      Pi.mulSingle (.inr i) (reduceGL k)
    have twistProduct :
        (∏ x : O.TwistIndex, (O.ψ (O.placeAt (.inr x)))⁻¹
          ((reduced (.inr x)).val.submatrix O.incl O.incl).det) =
        (O.ψ (O.placeAt (.inr i)))⁻¹ ((reduceGL k).val.submatrix O.incl O.incl).det := by
      rw [Finset.prod_eq_single i]
      · have fixed : reduced (.inr i) = reduceGL k := Pi.mulSingle_eq_same ..
        rw [fixed]
      · intro x _ different
        have outside : (Sum.inr x : O.ChosenIndex ⊕ O.TwistIndex) ≠ .inr i :=
          Sum.inr_injective.ne different
        have fixed : reduced (.inr x) = 1 :=
          Pi.mulSingle_eq_of_ne (M := fun j ↦ GL n (ResField (O.placeAt j))) outside (reduceGL k)
        rw [fixed, Units.val_one, Matrix.submatrix_one_embedding, Matrix.det_one]
        exact map_one ((O.ψ (O.placeAt (.inr x)))⁻¹ : MulChar _ ℂ)
      · simp
    erw [twistProduct]
    let level : n → Fin 3 := fun x ↦ if x ∈ Set.range O.incl then 2 else 1
    let included : r ↪ {x : n // level x = 2} :=
      ⟨fun x ↦ ⟨O.incl x, by simp [level]⟩,
        fun _ _ h ↦ O.incl.injective (congrArg Subtype.val h)⟩
    have surjective : Function.Surjective included := by
      rintro ⟨x, hx⟩
      have member : x ∈ Set.range O.incl := by
        by_contra outside
        have atOne : level x = 1 := by simp only [level, outside, ↓reduceIte]
        have impossible := congrArg Fin.val (atOne.symm.trans hx)
        change (1 : ℕ) = 2 at impossible
        omega
      obtain ⟨y, rfl⟩ := member
      exact ⟨y, rfl⟩
    let equivalence := Equiv.ofBijective included ⟨included.injective, surjective⟩
    have determinants :
        ((reduceGL k).val.submatrix O.incl O.incl).det =
          ((reduceGL k).val.toSquareBlock level 2).det :=
      Matrix.det_submatrix_equiv_self equivalence ((reduceGL k).val.toSquareBlock level 2)
    erw [determinants]
    let localMatrix : parabolic (R := ResField (O.placeAt (.inr i))) level := ⟨reduceGL k, a⟩
    have χfirst : (1 : MulChar (ResField (O.placeAt (.inr i))) ℂ)
        (blockHom level 1 localMatrix).det = 1 := MulChar.one_apply_coe _
    have χempty : (1 : MulChar (ResField (O.placeAt (.inr i))) ℂ) emptyBlock.det = 1 :=
      MulChar.one_apply_coe _
    erw [χfirst, χempty, one_mul, one_smul]
    rfl

private lemma map_mem_chosen_projection {P} {D : Data P} {r n} [Fintype r] [Fintype n]
    (O : AuxPair D.E r n) (c : ∀ i : O.ChosenIndex, Polynomial (ResField (O.chosenPlace i)))
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.κ, O.detExp))}
    (T : Module.End ℂ ((stdSpace D.E n).forms (O.κ, O.detExp)))
    (hT : ∀ k : Kf D.E n, Commute (π k.val) T)
    (u : levelSpace π O.levelGroup O.levelChar) :
    let ρ := (O.chosenGLRep π).asAlgebraHom (tupleIdem r c)
    u ∈ ρ.eqLocus 1 → T u.val ∈ (ρ.eqLocus 1).map (Submodule.subtype _) := by
  intro ρ e
  have hρ w := (show (ρ w).val = _ by simp [ρ, AuxPair.chosenGLRep, levelRep]; rfl :)
  refine ⟨⟨T u.val, map_mem_levelSpace_of_commute u.property (hT ⟨_, levelOf_le_Kf ·.property⟩)⟩,
    LinearMap.mem_eqLocus.2 (Subtype.ext ?_), rfl⟩
  have fixed : (ρ u).val = u.val :=
    congrArg Subtype.val (LinearMap.mem_eqLocus.1 e)
  change (ρ ⟨T u.val, _⟩).val = T u.val
  conv_rhs =>
    rw [← fixed, hρ, map_sum]
  rw [hρ]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul, map_smul]
  have commute := LinearMap.congr_fun
    (hT (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))).eq u.val
  exact congrArg (fun v ↦ (tupleIdem r c).coeff g •
    (∏ i, O.ψ (O.chosenPlace i) (g i).val.det) • v)
    (by
      change π (liftResidue (firstBlockHom O.toLevelPlaces O.incl g)).val (T u.val) =
        T (π (liftResidue (firstBlockHom O.toLevelPlaces O.incl g)).val u.val)
      exact commute)

/-- For apt c and auxiliary Q, some `BaseLevel` over the integers of ℚBar_ℓ contains im e_c, with
Mk·e_c preserving integrality (Mk = `Data.chosenGroupOrder`, e_c = `tupleProj`);
its eigensystems at finite levels u off `badPlaces` D ℓ give
normalised representations R that are `IsLabelledColumn` of one jump type, with (R − a)(R − 1) = 0
on inertia above Q ∪ QBar, a the avatar of ϑ⁻¹. -/
lemma exists_baseLevel {ℓ} [ThePrime ℓ] [PadicIso ℓ] {P} {D : Data P} {r n} [Fintype r] [Fintype n]
  {O : AuxPair _ r n} [Nonempty n] {ϑ c} (h : IsApt O c ϑ) (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) :
  ∃ J, ∃ B : BaseLevel _ _ D.chosenGroupOrder, (∀ y ∈ (tupleProj O c).range, y.toSmoothForm ∈
  B.formsOfLevel ![]) ∧ (∀ y, y.toSmoothForm ∈ BaseLevel.ellIntegralForms → D.chosenGroupOrder •
  (tupleProj O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms) ∧ ∀ K [Finite K] u,
  (∀ k, u k ∉ badPlaces D ℓ) → ∀ x ∈ B.Eigensystem (J := K) u, let R := normalisedRep O x.galRep;
    IsLabelledColumn O O.rankDiff J (twistedLabel O c · * (.X - 1) ^ O.rankDiff) (.conjClosure ϑ.Q ∪
    (Set.range u).conjClosure) R ∧ ∀ g ∈ inertiaAbove (.conjClosure ϑ.Q),
    ((R g).val - ϑ.invAvatar g • 1) * ((R g).val - 1) = 0 := by
  let π := ((stdSpace _ n).formTranslation (O.κ, O.detExp)).comp
    (Gf.componentOn n O.places.toFinset)
  have hπ {k} (h : k ∈ Gf.supportedOn n O.places) : π k = formTranslation _ _ k :=
    congrArg (formTranslation ..) (Gf.ext (by simp_all))
  let ρ := (O.chosenGLRep π).asAlgebraHom (tupleIdem r c)
  have hρ u := (show (ρ u).val = _ by simp [ρ, AuxPair.chosenGLRep, levelRep]; rfl :)
  let j (y : O.FormV) : levelSpace π _ O.levelChar := ⟨y.toSmoothForm, fun k ↦
    congr(⟨$(levelSpace_levelOf_apply y.property ⟨_,
        Gf.componentOn_mem_Kf (levelOf_le_Kf k.property)⟩ _ (funext
    fun j ↦ (Kf.reduceAt _).div_mem_ker_iff.1 (Kf.reduceAt_eq_one_of_atPlace (by simp)))), _⟩)⟩
  have hj y : (ρ (j y)).val = (tupleProj O c y).toSmoothForm := by
    simp [hρ, tupleProj, AuxPair.groupAlgAction, hπ (liftResidue_mem_supportedOn _)]; rfl
  let jumpType := fun σ ↦ (jumps (O.κ, O.detExp) (Fintype.card n) σ).map
    (· + -((AutChar.HasWeight.inv (μ := O.a)).toAlgebraic (-(Fintype.card r : ℤ)) 0).val.2.toAdd σ)
  let base : BaseLevel _ _ D.chosenGroupOrder :=
    ⟨O.places.toFinset, (ρ.eqLocus 1).map (Submodule.subtype _),
      fun T hT _ ⟨u, e, a⟩ ↦ a ▸ map_mem_chosen_projection O c T hT u e,
      ⟨_, _, isOpen_levelOf, Submodule.map_subtype_le ..⟩,
      D.card_classAut_dvd_chosenGroupOrder h.card_le le_rfl⟩
  have levelPlaces_eq : base.S = O.places.toFinset := rfl
  refine ⟨jumpType, base, ?_, ?_, ?_⟩
  · intro y m
    refine ⟨⟨j y, Subtype.ext ((hj y).trans
      congr($(IsApt.tupleProj_eq_self_of_mem_range m).toSmoothForm)), rfl⟩, ?_⟩
    intro k
    let places : Set (FinPlace D.E) := ↑base.S
    let away := Gf.componentOn n places.conjClosureᶜ k.val
    have integral : away ∈ Kf D.E n :=
      Gf.componentOn_mem_Kf (levelOf_le_Kf k.property)
    have trivial : away ∈ Gf.trivialOn n O.places := by
      apply Gf.mem_trivialOn.2
      intro w hw
      have atPlace : w ∈ places := by
        change w ∈ base.S
        rw [levelPlaces_eq]
        exact Set.mem_toFinset.2 hw
      have excluded : w ∉ places.conjClosureᶜ.conjClosure := by
        rintro (home | conjugate)
        · exact home (Or.inl atPlace)
        · apply conjugate
          right
          change star (star w) ∈ places
          simpa only [star_star] using atPlace
      change (Gf.componentOn n places.conjClosureᶜ k.val).atPlace w = 1
      rw [Gf.atPlace_componentOn]
      simp only [excluded, ↓reduceIte]
    exact (.trans congr(⟨$(y.algFormRep_eq_self_of_mem
      (inf_trivialOn_le_levelOf ⟨integral, trivial⟩)), _⟩) (one_smul ..).symm)
  · intro y hy x m i
    obtain ⟨t, e⟩ : Nat.card (O.ChosenGL r) ∣ D.chosenGroupOrder :=
      h.toLevelPlaces_eq ▸
          D.card_GL_dvd_chosenGroupOrder (h.rank_le.1.trans D.nat_le_of_hasLogBound)
    simpa [← hj, hρ, e, Finset.mul_sum, mul_assoc, mul_left_comm _ (t : ℂ)] using!
      (sum_mem fun g _ ↦ mul_mem (by simp) (mul_mem
        (norm_le_one_of_isIntegral ιℓ.toRingHom ((isCentralProj_tupleIdem c).isChar.isIntegral g))
        (mul_mem (ιℓ.toRingHom.isOfFinOrder (O.isOfFinOrder_prod_psi_det g)).norm_eq_one.le
          (hy _ (mul_mem m (Kf_le_localLevel (Gf.componentOn_mem_Kf (by simp)))) i))))
  rintro _ _ U hX x ⟨_, ⟨b, hf⟩, h₀⟩
  obtain ⟨⟨u, a, rfl⟩, he, hR⟩ := hf.1, x.isEigenform b h₀, x.attached_galRep b h₀
  have A j k := hπ (Gf.supportedOn_mono (by simp) (atSplit_mem_supportedOn (O.apart.star_ne j j) k))
  have awayFromLevel (v : FinPlace D.E)
      (outside : v ∉ ((↑ϑ.Q : Set (FinPlace D.E)).conjClosure ∪ (Set.range U).conjClosure) \
        (placesDividing D.E ℓ ∪ placesAboveG D))
      (unchosen : v ∉ (Set.range O.chosenPlace).conjClosure) :
      u.val.val ∈ sphericalAt (rightRegular ℂ ..) v := by
    have notAbove (w : FinPlace D.E) (outsideBad : w ∉ badPlaces D ℓ) :
        w ∉ placesDividing D.E ℓ ∪ placesAboveG D :=
      mt (placesDividing_union_subset_badPlaces D ℓ w) outsideBad
    have offTwist : v ∉ (↑ϑ.Q : Set (FinPlace D.E)).conjClosure := by
      intro related
      refine outside ⟨Or.inl related, notAbove v ?_⟩
      rcases related with atPlace | atStar
      · exact (hQ v atPlace).1
      · simpa only [star_star] using (hQ (star v) atStar).2.2.2
    have offAux : v ∉ (Set.range U).conjClosure := by
      intro related
      refine outside ⟨Or.inr related, ?_⟩
      rcases related with ⟨k, eq⟩ | ⟨k, eq⟩
      · exact notAbove v (eq ▸ hX k)
      · simpa only [Set.mem_union, star_mem_placesDividing, star_mem_placesAboveG] using
          (notAbove (star v) (eq ▸ hX k))
    have twistRange : Set.range O.twistPlace = (↑ϑ.Q : Set (FinPlace D.E)) :=
      h.toLevelPlaces_eq ▸ Subtype.range_coe
    have omitFromLevel (w : FinPlace D.E) (hc : w ∉ Set.range O.chosenPlace)
        (ht : w ∉ ϑ.Q) (ha : w ∉ Set.range U) :
        w ∉ (Set.finite_range U).toFinset ∪ O.places.toFinset := by
      intro member
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_toFinset] at member
      rcases member with inAux | ⟨i | i, eq⟩
      · exact ha inAux
      · exact hc ⟨i, eq⟩
      · apply ht
        have member : w ∈ Set.range O.twistPlace := ⟨i, eq⟩
        rwa [twistRange] at member
    have vOff := omitFromLevel v (unchosen ∘ Or.inl) (offTwist ∘ Or.inl) (offAux ∘ Or.inl)
    have starVOff := omitFromLevel (star v) (unchosen ∘ Or.inr)
      (offTwist ∘ Or.inr) (offAux ∘ Or.inr)
    let levelPlaces : Finset (FinPlace D.E) := (Set.finite_range U).toFinset ∪ O.places.toFinset
    have levelMembership : u.val ∈ levelSpace ((stdSpace D.E n).formTranslation (O.κ, O.detExp))
        (Kf D.E n ⊓ Gf.trivialOn n (↑levelPlaces : Set (FinPlace D.E))) :=
      BaseLevel.formsOfLevel_le_levelSpace (D := base) (L := U) hf
    have spherical : u.val ∈ sphericalAt ((stdSpace D.E n).formTranslation (O.κ, O.detExp)) v :=
      levelSpace_le_sphericalAt vOff starVOff levelMembership
    exact fun g ↦ congrArg Subtype.val (spherical g)
  have typeAtChosen (i : O.ChosenIndex) := D.hasParahoricType_chosenGLRep (O := O)
    (π := π) (u := u) (i := i) (v := O.apart.star_ne (.inl i) (.inl i)) (f := u.val.val)
    (fun k ↦ (congrArg (fun L : Module.End ℂ _ ↦ (L u.val).val) (A (.inl i) k)).trans rfl)
  have labels i := HasParahoricType.hasProductLabel ((forms ..).subtype.domRestrict _) (by simp)
    (a.trans_ne (h₀ ∘ congrArg _) <| piTensorElem_apply_eq_zero i ·)
    (typeAtChosen i) (.of_lt_imp_ne (by simp))
    (by simpa using h.isLabel_twistedLabel i)
  have column := isLabelledColumn_of_hasProductLabel h u.val.property he hR awayFromLevel labels
  have positiveRank : 0 < Fintype.card n - Fintype.card r := Nat.sub_pos_of_lt O.rank_lt
  have twisted := column.twist_avatar (b := O.rankDiff) (.inv (μ := O.a)) (-(Fintype.card r : ℤ)) 0
    (by change (((Fintype.card n - Fintype.card r) - 1 : ℕ) : ℤ) +
        (2 * 0 - -(Fintype.card r : ℤ)) = ((Fintype.card n - 1 : ℕ) : ℤ)
        omega) h (by simp)
  refine ⟨?_, normalisedRep_quadratic_on_inertia h hQ he hR
    (fun i ↦ hasParahoricType_at_twist O i u (A (.inr i)))⟩
  simpa using! twisted

end GRH
