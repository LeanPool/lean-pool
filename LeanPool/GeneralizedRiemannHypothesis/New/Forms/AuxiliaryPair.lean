/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Lift.Staircase
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.StackedDeterminants

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: general results applied to the objects of this proof.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Finite test datum of the auxiliary pair: sum of translates and transformation law.
Auxiliary pair: class-sum lift as conjugate descent; its polynomial is a joint harmonic. -/

@[expose] public section

namespace GRH

open Finset Kf MatMul Matrix MulChar Fintype PolyRep

/-- The product of the groups GL_n(k_w) over the chosen places w in the family Q, k_w the
residue field at w. -/
abbrev LevelPlaces.TwistGL {E} [Field E] [CMType E] (S : LevelPlaces E) n [Fintype n] :=
  ∀ i, GL n (ResField (S.placeAt (.inr i)))

variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E] (O : AuxPair E n n')

noncomputable instance (S : LevelPlaces E) : Fintype (S.TwistGL n) := .ofFinite _

/-- For A in the product of GL_n(k_w) over Q, a chosen element of K₀ reducing to A⁻¹ at the
places in Q and to 1 at those in M. -/
noncomputable def LevelPlaces.twistLift (S : LevelPlaces E) (A : TwistGL S n) :=
  liftResidue (Sum.rec 1 A⁻¹)

/-- The indicator function of matrices y over O_E/MQ that reduce to the inclusion matrix of ι at
places of M and whose ι-rows reduce to the identity at places of Q. -/
noncomputable def AuxPair.levelIndicator
  y := let X i := map y (levelResidueAt (S := O.toLevelPlaces) (c := 1) i)
  (ite ((∀ i, X (.inl i) = inclMatrix _ O.incl) ∧ ∀ i,
    (X (.inr i)).submatrix O.incl id = 1) 1 0 : ℂ)

attribute [-simp] Sum.elim_inl Sum.elim_inr

/-- The datum Υ of an auxiliary pair (W, V) is the sum, over A in ∏_{w∈Q} GL(k_w) of rank rk W,
of the datum `modDatum` of `AuxPair.levelIndicator` with Gaussian real part, moved by the point
`LevelPlaces.twistLift` A of U(W), a lift of A⁻¹. -/
lemma AuxPair.upsilon_eq_sum : ↑O.auxDatum = ∑ A,
  O.pairThetaKernel.ω ((1, (O.twistLift A).val),
      1) (modDatum _ _ _ O.levelIndicator vacVector) := by
  simp_rw [← Prod.mk_one_one, ← (Kf ..).coe_one, auxDatum,
    liftFn_eq_residueDatum places_levelModulus, ← liftFn_eq_residueDatum
    (places_levelModulus (c := 1)), pairWeil_modDatum_Kf, modDatum_vacVector, places_levelModulus,
    ← _root_.smul_apply, ← _root_.sum_apply, ← map_smul, ← map_sum]; congr 3 with x
  simp only [resDetDatum, Function.comp_apply, SubmonoidClass.coe_pow, detFin,
    OneMemClass.coe_one, Prod.mk_one_one, map_one,
    LevelPlaces.twistLift, one_mul, Circle.coe_inv,
    O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.injective O.tame_eq_one, (congrFun
    (reduceFamily_liftResidue ..) : ∀ _, Kf.reduceAt _ _ = _), prod_sum_type, Pi.one_apply,
    Units.val_one, one_classical, det_one, prod_const_one, Pi.inv_apply, coe_units_inv,
    det_nonsing_inv, Ring.inverse_eq_inv', ← inv_apply', levelIndicator, inv_one,
    Matrix.one_mul, Matrix.map_mul, reductionK₀_map_modulusResidue, Matrix.mul_one,
    Multiset.bijective_iff_map_univ_eq_univ, id_eq, Multiset.map_id', submatrix_mul (e₂ := id),
    submatrix_id_id, mul_inv_eq_iff_eq_mul_of_invertible, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases z : ∀ i, IsUnit (((vecToMat x).map (levelResidueAt (.inr i))).submatrix O.incl id)
  · choose A e using z
    simp [← e, Units.val_inj, ← funext_iff, ite_and, inv_apply_eq_inv']
  grind [Finset.sum_eq_zero, prod_eq_zero_iff, apply_eq_zero_iff, isUnit_iff_isUnit_det]

/-- Let k, k' lie in K₀ for W, V, with k' reducing to diag(k, 1) at M, 1 at Q, times j in
`auxLevel` (first block 1 at M). Then (k, k') multiplies Υ by ∏_M ψ_w(det k)⁻¹ ∏_Q ψ_w(det
j₀₀)⁻¹. -/
lemma AuxPair.pairWeil_upsilon k k' j (h : reduceFamily _ k' = firstBlockHom _ O.incl
  (reduceFamily O.chosenPlace k) * j.val) : O.pairThetaKernel.ω (k, k') O.auxDatum.val =
  ((∏ i, O.ψ _ (reduceFamily O.chosenPlace k i).val.det)⁻¹ * O.auxLevelChar j) • O.auxDatum := by
  simp_rw [auxDatum, ← modDatum_vacVector, pairWeil_modDatum_Kf, modDatum_vacVector, ← map_inv _ k',
    ← _root_.smul_apply, ← map_smul]
  erw [map_inv _ j⁻¹]; congr 3 with
  simp only [SubmonoidClass.coe_pow, detFin, _root_.pow_apply, SetLike.coe_mem,
    upsilonU1_det_of_mem_Kf, one_pow, one_mul, Circle.coe_inv,
    O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.injective O.tame_eq_one,
    prod_sum_type,
    _root_.mul_inv_rev, resDetDatum, ↓Matrix.map_mul, ↓reductionK₀_map_modulusResidue, map_inv,
    by simpa [reduceFamily, funext_iff] using h, firstBlockHom, MonoidHom.pi_apply,
    Units.val_mul, Matrix.mul_assoc, MonoidHom.one_apply, submatrix_mul_of_mem_rangeParabolic _
    (inv_mem (j.property (.inr _) ⟨⟩)), Multiset.bijective_iff_map_univ_eq_univ, id_eq,
    Multiset.map_id', submatrix_mul (e₂ := id), submatrix_id_id, det_mul, map_mul,
    prod_mul_distrib, Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_ite, mul_zero,
    auxLevelChar, Pi.inv_apply, inv_apply_eq_inv', prod_inv_distrib, MonoidHom.coe_mk,
    OneHom.coe_mk, inv_inv]
  congr! 1
  · simp only [coe_units_inv, inv_mul_eq_iff_eq_mul_of_invertible,
      mem_stabilizer_col_iff.1 (j.property
    (.inl _) ⟨⟩)]
    congr! 1
    erw [extendGL_mul_inclMatrix, Matrix.mul_left_inj_of_invertible]
  · have blockDetInverse (i : O.TwistIndex) :
        ((j.val (.inr i))⁻¹.val.submatrix O.incl O.incl).det =
          ((j.val (.inr i)).val.submatrix O.incl O.incl).det⁻¹ := by
      let M := j.val (.inr i)
      have parabolic : M ∈ rangeParabolic O.incl := j.property (.inr i) ⟨⟩
      have product := submatrix_mul_of_mem_rangeParabolic (T := M.val) (f := O.incl)
        O.incl (inv_mem parabolic)
      have determinant : (M⁻¹.val.submatrix O.incl O.incl).det *
          (M.val.submatrix O.incl O.incl).det = 1 := by
        rw [← det_mul, ← product, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          submatrix_one_embedding, det_one]
      exact (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one determinant)).mp determinant
    simp only [Sum.elim_inr, Sum.elim_inl, reduceFamily, MonoidHom.pi_apply, fieldEq]
    erw [show (∏ i, O.ψ (O.twistPlace i) ((j.val (.inr i))⁻¹.val.submatrix O.incl O.incl).det) =
        (∏ i, O.ψ (O.twistPlace i) ((j.val (.inr i)).val.submatrix O.incl O.incl).det)⁻¹ by
      rw [← prod_inv_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [blockDetInverse]
      exact (MulChar.inv_apply' (O.ψ (O.twistPlace i)) _).symm.trans
        (MulChar.inv_apply_eq_inv' (O.ψ (O.twistPlace i)) _)]
    have twistNonzero : (∏ i, O.ψ (O.twistPlace i) (Kf.reduceAt (O.twistPlace i) k).val.det) ≠
        0 := by
      simp [prod_ne_zero_iff, apply_eq_zero_iff]
    have cancel (a b c d : ℂ) (ha : a ≠ 0) :
        (a * d⁻¹ * c) / (a * b) = c / (b * d) := calc
      _ = (a * (d⁻¹ * c)) / (a * b) := by rw [mul_assoc]
      _ = (d⁻¹ * c) / b := mul_div_mul_left _ _ ha
      _ = _ := by
        simp only [div_eq_mul_inv, _root_.mul_inv_rev, mul_comm d⁻¹ c, mul_assoc]
    exact cancel _ _ _ _ twistNonzero

variable {E : _} {r} {n : _} [Field E] [CMType E] [Fintype r] [Fintype n] (O :
  AuxPair E r n)

/-- Twice the Harish-Chandra parameter λ + ρ of the weight (κ, e) of O on V, at the place w,
listed along the standard numbering of the basis. -/
noncomputable def AuxPair.paramV w i := hcParameter O.κ O.detExp (card n) w (equivFin n i)

/-- For an auxiliary pair O, at each infinite place the entries of `AuxPair.paramV` are distinct and
each is an entry of twice the Harish-Chandra parameter of the weight (κ, e) of O on V
(`IsHCParam`). -/
lemma AuxPair.isHCParam_paramV : IsHCParam O.κ O.detExp O.paramV := isHCParam_hcParameter _ _ _

/-- The parameter l on W fits O: it corresponds to `AuxPair.paramV` for the weights r₋ and ⌊n/2⌋ +
wt(μ), O numbers vectors of sign ± by decreasing ±l, and k^± has length at most r_±
(r_± the number of signs ± on W; k^±(τ, i) = `colsPlus`, `colsMinus`, numbers of columns of
height i). -/
structure AuxPair.FitsParams l where
  paramsCorrespond :
    ParamsCorrespond (fun _ ↦ negCount O.signs) ((card n / 2 : ℕ) + O.weight ·) l O.paramV O.signs 1
  ord_eq w c : O.ord c = #{c' | O.signs c' = O.signs c ∧ O.signs c * l w c < O.signs c * l w c'}
  colsPlus_eq_zero τ i : card {c // O.signs c = 1} < i → O.colsPlus τ i = 0
  colsMinus_eq_zero τ i : negCount O.signs < i → O.colsMinus τ i = 0

attribute [local simp] negCount

/-- If the first weight is the number of negative signs of s, then (1, y), y in ∏_w U(n), acts
on the Fock vector of `fockLetters` of F for sign c by substituting yᵀ (c = 1) or y⁻¹ (c =
−1) in F. -/
lemma realPairWeil_fockLetters (s : r → _) ord γ' (y : GInf E 1) c F :
    realPairWeil (n' := n) (s := s) (fun _ ↦ negCount s) γ' (1, y) (fockLetters s ord c F) =
  fockLetters s ord c (rowSubst (fun τ ↦ ite (c = 1) (y τ).val.valᵀ (y τ)⁻¹.val.val) F) := by
  simp only [negCount, fockLetters, Pi.one_apply,
    OneMemClass.coe_one, Units.val_one, one_classical, one_mem, implies_true,
    mem_blockDiagAlg_one, realPairWeil_polyVector, Nat.card_eq_fintype_card, principalMinor_one,
    _root_.one_zpow, mul_one, mem_singleton, units_ne_neg_self, not_false_eq_true, prod_insert,
    principalMinor_of_forall, sub_self, zpow_ofNat, pow_zero, prod_singleton,
    principalMinor_of_forall_not, neg_neg, prod_const_one, inv_one, Matrix.one_apply, mul_ite,
    mul_zero, InvMemClass.coe_inv, coe_units_inv, ite_smul, zero_smul, sum_ite_irrel,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_ite_eq', MvPolynomial.comp_aeval_apply,
    map_sum, MvPolynomial.aeval_X, one_smul, rowSubst, map_smul, smul_sum]
  congr!; convert sum_comm; aesop

/-- In the real Weil representation of the auxiliary pair with weights r₋ and any γ', a real
point y of U(V) sends the Fock vector of the harmonic polynomial P at conj(ξ) to that of P
at conj(ρ(y)ξ), ρ = `conjWeylRep`. -/
lemma AuxPair.realPairWeil_harmonicPoly {γ'} y ξ : realPairWeil (s := O.signs) (s' := 1) (fun _ ↦
  negCount O.signs) γ' (1, y) (O.harmonicPoly (star ξ))
  = O.harmonicPoly (star (conjWeylRep _ O.detExp y ξ)) := by
  erw [star_mulVec, weylRep_map, ← mulVec_transpose]
  simp only [negCount, harmonicPoly, LinearMap.coe_comp, Function.comp_apply, mulVecBilin_apply,
    MonoidHom.coe_comp, Subgroup.coe_subtype, Pi.coe_evalMonoidHom, Function.eval,
    conjTranspose_transpose, RCLike.star_def, Matrix.map_map, Function.comp_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, map_id', MixedCartanEmbedding.intertwines,
    coe_units_inv]
  open Calc in rw [pi_eq_sum_univ' (_ *ᵥ _)]
  simp [by simpa [realPairWeil_polyVector, polyVector_injective.eq_iff] using
    realPairWeil_fockLetters O.signs O.ord γ' y, mulVec_sum, sum_prod_type, ← vec_single,
    realPairWeil_polyVector, single_eq_single_vecMulVec_single, letterPoly, -mulVec_single]

/-- If l fits O and l' = `AuxPair.paramV`, then P_{v⁺} is a product over infinite places w of joint
harmonics for (V, W) with weights r₋, −(⌊n/2⌋ + wt_w) and parameters l'_w, −l_w; the weight
Λ of −l_w is given by `staircaseWeight`. -/
lemma AuxPair.FitsParams.exists_isJointHarmonic {l} (h : O.FitsParams l) : ∃ Φ : _ → _,
    (∀ w, IsJointHarmonic (.std 1 O.signs (negCount O.signs) (-((card n / 2 : ℕ) + O.weight w)))
  (O.paramV w) (-l w) (Φ w)) ∧ O.harmonicPoly (highestVector _ O.paramV) = ∏ w,
  (Φ w).rename (w, ·) ∧ ∀ w c, (toHCParam O.signs (-l w)).lowestKType c = staircaseWeight n O.signs
  O.ord (if · = 1 then O.colsPlus w else O.colsMinus w) (-((card n / 2 : ℕ) + O.weight w)) c := by
  obtain ⟨⟨p, o⟩, t⟩ := h, O.isHCParam_paramV
  choose f u _ using (exists_equiv_decrPosition <| t · |>.1)
  exact (fun S ↦ (fun J ↦ ⟨_, fun w ↦ ⟨p w, funext (J w) ▸ S w⟩, by
    simp [*, ← (hcParameter_strictAnti.injective <| u _ _ ▸ t.eq_hcParameter · ·), harmonicPoly,
      highestVector, MixedCartanEmbedding.top]
    simp [letterPoly, weylKernel, highestPoly, permArray, Matrix.map, tableauPoly, minor,
      AlgHom.map_det, rowSubst, ite_and, fockLetters, apply_ite, sum_filter], J⟩) fun w a ↦
    (p w).exists_isJointHarmonic.elim fun _ J ↦ by
    rw [← @Int.cast_inj ℂ, ← smul_left_inj J.isJointHighest.1, ← J.isJointHighest.2.1.1,
        (J.unique J.isJointHighest.isPreJointHarmonic
      (S w).isPreJointHarmonic).choose_spec, map_smul, (S w).2.1.1, smul_comm]) fun w ↦
    staircase_harmonic_highest (p w).gap'.injective (t w).1 (o w) _ (by fin_cases · <;> tauto) (by
        grind
    [O.rank_lt, negCount, neg_units_ne_self, by simpa using card_congr (.sigmaFiberEquiv O.signs)])
    (by simp [subtype_card, Int.units_ne_iff_eq_neg, vacuumWeight, detExp, sum_Ico_reflect,
    diagramWeight_apply, ← Ico_succ_left_eq_Ioo, t.lowestKType_eq]; grind [sum_Ico_eq_sub])

variable [WeilData E]

/-- If W ≠ 0 and l fits O, then P_{v⁺}, with v⁺ = `highestVector` for l' = `AuxPair.paramV`, is an
edge e_l → e_{l'} for the real Weil representation `realPairWeil` of weights r₋ and ⌊n/2⌋ plus the
weight of μ (edge: `IsEdge`; e_l = `typeKernel` l). -/
lemma AuxPair.FitsParams.isEdge [Nonempty r] {l} (h : O.FitsParams l) :
    IsEdge (realPairWeil (fun _ ↦ negCount O.signs) ((card n / 2 : ℕ) + O.weight ·))
  (typeKernel l O.signs) (typeKernel O.paramV 1) (O.harmonicPoly (highestVector _ O.paramV)) :=
  h.exists_isJointHarmonic.elim (by simp_all [isEdge_of_isJointHarmonic, Nonempty.map O.incl])

/-- For x in the real group of V and k in the level of the auxiliary pair, ω(1, (x, k)) sends
J(ξ) to χ(k) J(ρ(x)ξ), where J(ξ) is the datum `AuxPair.fockDatum` at the conjugate vector ξBar, ρ =
`conjWeylRep`, χ = `AuxPair.levelChar`. -/
lemma AuxPair.pairWeil_fockDatum x k ξ : O.pairThetaKernel.ω (1, x, k.val) (O.fockDatum (star ξ)) =
  O.levelChar k • O.fockDatum (star (conjWeylRep _ O.detExp x ξ)) := by erw
  [pairWeil_integrated_all, realPairWeil_harmonicPoly, O.pairWeil_upsilon 1 ⟨k, _⟩] <;> aesop

/-- For γ in U(I_n)(E), x in G_f and k in the level subgroup, the kernel `AuxPair.conjKernel` at (g,
γxk) applied to χ(k)ρ(γ)v equals the kernel at (g, x) applied to v, where χ = `AuxPair.levelChar`
and ρ = `Space.weightRep`. -/
lemma AuxPair.conjKernel_equivariant γ k v g x : O.conjKernel g (stdEmbFin γ * x *
    k.val) (O.levelChar
  k • (stdSpace ..).weightRep _ O.detExp γ v) = O.conjKernel g x v := congrArg star (.trans (by
  simpa [← pairTheta_mul, ↓Complex.inv_eq_conj (LevelPlaces.isOfFinOrder_level_char k).norm_eq_one,
    map_inv, Prod.mul_def] using! congr(pairTheta _ _ O.a O.b $(O.pairWeil_fockDatum _ k⁻¹ _) (_, 1,
    _ * k)).symm) (O.pairThetaKernel.swap.theta_rat_mul _ ⟨_, rfl⟩ _))

/-- For a form Ξ on V, the lift θΞ to W is dim V_λ' · [K₀ : level] times the complex conjugate
of the descent of conj(F_Ξ) with datum P_{v⁺} ⊗ Υ, where F_Ξ and v⁺ are taken for the
parameter `AuxPair.paramV`. -/
lemma AuxPair.theta_eq_smul_star_lift_swap Ξ : O.θ Ξ = (card (WeylIndex n O.κ) * stdLevelIndex
  O.levelGroup : ℂ) • star (Space.lift O.pairThetaKernel.swap
  (O.fockDatum (highestVector _ O.paramV)) (star (ofAlgForm O.paramV 1 Ξ.val))) := by
  ext y; simp only [fockDatum, Pi.smul_apply, Pi.star_apply, Space.lift,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
    MulEquiv.coe_prodComm, Function.comp_apply, Prod.swap_prod_mk, Space.θ_apply,
    RCLike.star_def, ← integral_conj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    smul_eq_mul]
  have H k g := levelSpace_smoothFormRep_apply Ξ.property 1 g k ▸ O.conjKernel_equivariant _ _ _ y g
  erw [← star_highestVector, Space.integral_mul_eq_classIntegral O.isHCParam_paramV O.levelGroup
    ((O.pairThetaKernel.swap.isAutomorphic _ (by erw [pairWeil_integrated_fin O.W,
    (exists_level_pairWeil _ _ O.auxDatum.property).choose_spec.choose_spec _ (one_mem _) · ·])
    y).conj)
    (O.conjKernel y) (by simpa [← pairTheta_mul]
    using! congr(star <| pairTheta _ _ O.a O.b $(O.pairWeil_fockDatum · 1 _) ⟨_, 1, ·⟩)),
    classIntegral_eq_classSum (by simpa using! H)]; simp [field, θ, -Fintype.card_pi]

end GRH
