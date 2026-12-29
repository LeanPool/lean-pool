/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Columns.SizeEstimates
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.FitTwists
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.LineCoordinates

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Twisted theta forms lie on one line. Explicit theta forms on U(W_j), whose coefficient vectors
are integral off the conductor and small when untwisted, are for every twist multiples of one
twist-free form, with squared ratio a product of Hecke L-value ratios and a power of the conductor's
norm, and this gives the number carrying the twist. The rank one case (the lift is a scalar of
square modulus an L-value), twisting on a square block and integral theta data are known. Related
work: T. Yang, Theta liftings and Hecke L-functions, 1997; Böcherer–Schmidt, p-adic measures
attached to Siegel modular forms, 2000; Harris–Li–Skinner, The Rallis inner product formula and
p-adic L-functions, 2005.

This file: Coefficient vectors are integral off the conductor and small when untwisted. -/

@[expose] public section

namespace GRH

open RingHom ComplexConjugate Finset Fintype Ideal Matrix MvPolynomial NeZero Real Sum

variable {P} {D : Data P} (j : D.LiftIndex)

lemma Data.norm_mul_gProd_pow_mem_modulus {ϑ c} : ↑(ϑ.levelNorm * D.gProd ^ c) ∈ (D.𝔪 ϑ
  c).ideal := by with_unfolding_all simpa [← ϑ.Q.prod_coe_sort] using! mul_mem_mul_rev (pow_mem_pow
  (span_piGBar D ▸ mem_span_singleton.2 ⟨_, D.piGBar_mul_star.symm⟩) c) (prod_mem_prod fun _ _ ↦
  absNorm_mem _)

private lemma detRows_mul_transpose (i : D.LineChoice)
    (u : U (stdSpace D.E D.FlatIndex).J) (v : U (stdSpace D.E D.CarrierIndex).J) :
    Data.detRows j i (D.shortRows i * u.val.valᵀ) = fun τ k ↦ Data.detRows j i (D.shortRows i) τ k *
      (fromBlocks 1 0 0 ((U.blockSumOne
        ((1 : U (stdSpace D.E (Fin (2 * D.m + (D.m - j)))).J), U.blockSumOne (u, v))).val.val.map
          (Φ τ)))ᵀ := by
  funext τ k
  let A := u.val.val.map (Φ τ)
  let B := v.val.val.map (Φ τ)
  have blocks :
      (fromBlocks (1 : Matrix (Fin (D.posRank j)) (Fin (D.posRank j)) ℂ) 0 0 ((U.blockSumOne
        ((1 : U (stdSpace D.E (Fin (2 * D.m + (D.m - j)))).J), U.blockSumOne (u, v))).val.val.map
          (Φ τ)))ᵀ = fromBlocks 1 0 0 (fromBlocks 1 0 0 (fromBlocks Aᵀ 0 0 Bᵀ)) := by
    simp [A, B, U.sum, fromBlocks_transpose]
  rw [blocks]
  rcases k with k | k
  · let e (a : Fin (2 * D.m)) : Fin (D.posRank j) ⊕ Data.LPlusIndex j :=
        if h : (k.1 : ℕ) + (a : ℕ) < D.posRank j then inl ⟨(k.1 : ℕ) + (a : ℕ), h⟩
        else inr (inl (a.castAdd _))
    let M : Matrix (Fin (D.posRank j) ⊕ Data.LPlusIndex j)
        (Fin (D.posRank j) ⊕ Data.LPlusIndex j) ℂ :=
      fromBlocks 1 0 0 (fromBlocks 1 0 0 (fromBlocks Aᵀ 0 0 Bᵀ))
    simp only [Data.detRows, Sum.elim_inl, inclMatrix, transpose_submatrix, Matrix.transpose_one]
    change (submatrix 1 e id) = (submatrix 1 e id) * M
    have selected : (submatrix 1 e id) * M = M.submatrix e id :=
      Matrix.one_submatrix_mul e (.refl _) M
    rw [selected]
    ext a b
    change (1 : Matrix (Fin (D.posRank j) ⊕ Data.LPlusIndex j) _ ℂ) (e a) b = M (e a) b
    by_cases h : (k.1 : ℕ) + (a : ℕ) < D.posRank j
    · cases b with
      | inl b => simp only [M, e, dite_eq_left h, fromBlocks_apply₁₁, Matrix.one_apply,
        Sum.inl.injEq]
      | inr b => simp only [M, e, dite_eq_left h, fromBlocks_apply₁₂, Matrix.one_apply,
        reduceCtorEq,
          ↓reduceIte, Matrix.zero_apply]
    · rcases b with b | b | b
      · simp only [M, e, dite_eq_right h, fromBlocks_apply₂₁, Matrix.one_apply, reduceCtorEq,
          ↓reduceIte, Matrix.zero_apply]
      · simp only [M, e, dite_eq_right h, fromBlocks_apply₂₂, fromBlocks_apply₁₁,
        Matrix.one_apply, Sum.inr.injEq,
          Sum.inl.injEq]
      · simp only [M, e, dite_eq_right h, fromBlocks_apply₂₂, fromBlocks_apply₁₂,
        Matrix.one_apply, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte, Matrix.zero_apply]
  · have mapped : ((D.shortRows i * u.val.valᵀ).map (Φ τ)).submatrix (i.2 τ k) id =
        ((D.shortRows i).map (Φ τ)).submatrix (i.2 τ k) id * Aᵀ := by
      rw [Matrix.map_mul]
      change (((D.shortRows i).map (Φ τ)) * Aᵀ).submatrix (i.2 τ k) id = _
      simpa only [Equiv.coe_refl, submatrix_id_id] using
        (Matrix.submatrix_mul_equiv ((D.shortRows i).map (Φ τ)) Aᵀ (i.2 τ k) (.refl _) id).symm
    let full (M : Matrix (Fin (2 * D.m)) D.FlatIndex ℂ) :
        Matrix (Fin (2 * D.m)) (Fin (D.posRank j) ⊕ Data.LPlusIndex j) ℂ :=
      fromCols 0 (fromCols 0 (fromCols M 0))
    let N : Matrix (Fin (D.posRank j) ⊕ Data.LPlusIndex j)
        (Fin (D.posRank j) ⊕ Data.LPlusIndex j) ℂ :=
      fromBlocks 1 0 0 (fromBlocks 1 0 0 (fromBlocks Aᵀ 0 0 Bᵀ))
    change full (((D.shortRows i * u.val.valᵀ).map (Φ τ)).submatrix (i.2 τ k) id) = full _ * N
    rw [mapped]
    dsimp only [full, N]
    iterate 3
      rw [fromCols_mul_fromBlocks]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]


seal Finset.sum Finset.prod Finset.univ in
/-- One c ≠ 0, depending on j, makes every y = conj(c·`Data.lineMultiplier` ϑ j i h) integral at h
(`weylGauge` ≤ 1) for all ι: ℂ → ℂ_p, p prime to N(Q); if Q = ∅, all Aut(ℂ)-conjugates have squared
norm ≤ exp(rB₀).

Twisted theta forms lie on one line. -/
lemma Data.lineMultiplier_integral_and_small : ∃ c ≠ (0 : ℂ), ∀ i ϑ h, let y := star (c •
    lineMultiplier ϑ j i h); (∀ p [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
    weylGauge _ 0 h y ≤ 1) ∧ (ϑ.Q = ∅ → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ .exp (D.r * D.B₀)) := by
  have ⟨n, d, H, H₀, H₁, hQ⟩ := exists_denom_linePolyCoords j
  grw [(card_detIndex j _).2, sum_const, smul_eq_mul] at d; have g :=
    d.trans (D.nat_le_of_hasLogBound (B := D.gProd))
  obtain ⟨⟨c₀, h₀, K₀⟩, ⟨c₁, h₁, K₁⟩, ⟨c₂, h₂, K₂⟩, c, hnorm, E⟩ := exists_modKernel_integral_bound
    (Fin D.m) D.CarrierIndex D 0, exists_modKernel_integral_bound (Fin j) (BigIndex j) D 0,
    exists_modKernel_integral_bound (LPlusIndex j) (BigIndex j) D n,
    exists_modKernel_neg_left (stdSpace D.E (Fin j)) (stdSpace _ (BigIndex j))
  have nonzero : c ≠ 0 := by
    intro zero
    simp [zero] at hnorm
  use D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ *
    c, by simp [ne, h₀, h₁, h₂, H₀.ne', nonzero]
  intro ⟨u, i⟩ ϑ h Y
  obtain ⟨⟨hL, hY⟩, e⟩ := (Space.exists_short_basis_stdSpace P.cycloConductor_mem_different
    i.1.out).choose_spec, let b := (@hasWeight_liftChar _ D ϑ j).mul_upsilonU1_pow (bigCharExp
      j); PProd.mk b (b.inv.mul_upsilonU1_pow (.card (BigIndex j)))
  specialize K₀ (unitModulus _) ϑ.levelNorm 1 (twistedChi_hasWeight ϑ j) .one ⟨⟩ (by simp) 1
  specialize K₁ _ ϑ.levelNorm (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <|
    (D.𝔪 ϑ 2).normNegOne • ·) .one e.2 norm_mul_gProd_pow_mem_modulus (by simp [apply_ite]) 1 1
  specialize K₂ _ _ (lPlusDatum ϑ j u) e.1 e.1 norm_mul_gProd_pow_mem_modulus fun _ ↦
    ite_mem.2 ⟨fun _ ↦ sum_mem fun _ _ _ _ _ ι ↦ ((ι.compAddChar _).norm_apply _).le, by simp⟩
  rw [(?_ : Y = (D.chosenGroupOrder * (D.chosenGroupOrder * 1) : ℂ) • stdClassSum
    (Kf D.E D.CarrierIndex) fun w ↦ stdClassSum (Kf D.E (Fin D.m)) fun v ↦ star
    ((_ * conj _ : ℂ) • c₂ • modKernelBilin _ _ _ _ _ (1, _) (1, h) _ ∘ (H • linePolyCoords j i)))]
  on_goal 1 => refine ⟨?_, ?_⟩
  swap
  · intro _ φ
    let σ := starRingAut.trans φ
    grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 (sqrt_weylNormSq_classSum_le
      φ fun u ↦ sqrt_weylNormSq_classSum_le _ fun v ↦ sqrt_weylNormSq_le_of_dual σ fun w k ↦ by
    simp_rw [dotProduct_smul, dotProduct, Function.comp, ← smul_eq_mul (w _), ← map_smul, ← map_sum]
    rw [smul_eq_mul, map_mul, map_mul]
    refine norm_mul_le_of_le (norm_mul_le_of_le ((K₀ v u ?_).2 ?_ ?_ ?_ ?_ _ 1 1 ?_ ?_) ((K₁ h
      ?_).2 ?_ ?_ ?_ ?_ (starRingAut.trans σ) 1 1 ?_ ?_)) ((K₂ _ _ _ ?_).2 ?_ ?_ g ?_ σ _ _ (fun σ
      _ ↦ by
        rw [lPlusDatum]
        split
        · simpa using! norm_sum_le_of_le univ fun _ _ ↦
            ((σ.toRingHom.compAddChar _).norm_apply _).le
        · simp) fun z hz ↦ by
      specialize k ((H : ℂ) • eval z ∘ linePolyCoords j i); grw (transparency :=
        default) [weylNormSq_comp_smul, (weylNormSq_linePolyCoords_le j _ _ σ z).2 ⟨fun τ a b ↦
        (hY (.comp σ (Φ τ)) ..).trans (by simpa using D.le_of_hasLogBound), hz⟩, (card_detIndex j
        _).2] at k
      · simpa [dotProduct] using k
      · use D.le_of_hasLogBound) <;>
      simp +contextual only [ne_eq, map_one, pow_zero, one_smul, implies_true, Fintype.card_fin,
        card_sum, ↓card_rowIndex, zero_le, prod_eq_one_iff, notMem_empty, absNorm_eq_one_iff,
        IsEmpty.forall_iff, Pi.one_apply, norm_one, Nat.cast_one, Std.le_refl, Prod.forall,
        Sum.forall, Function.comp_apply, Pi.single_apply, apply_ite, map_zero, norm_zero,
          forall_const,
        RingEquiv.coe_trans, starRingAut_apply, RCLike.star_def, Pi.smul_apply, map_sum,
        map_smul, not_false_eq_true, smul_comm (_ ^ n), smul_sum, *] <;> clear * -
      <;> first
        | have rank := D.r_add
          have size := D.hundred_mul_m_le_k
          have liftRank := j.property.2
          omega
        | intro x
          split <;> norm_num)).2]
    clear * - g d H₀ H₁; repeat grw [D.card_stdClasses_le_exp principalLevel_le_Kf]
    grw [H₁, g, card_eq_nat_card, card_GL_le, Modulus.card_resRing_le
      (levelModulus_ideal_le norm_mul_gProd_pow_mem_modulus), ← le_exp_of_log_le]
    · simp only [mul_one, map_mul, map_natCast, Complex.norm_mul, RCLike.norm_natCast,
      Nat.cast_one, card_sum,
        Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_prod, twist_one_spec,
          Finset.prod_empty, one_mul,
        Int.cast_pow, Int.cast_natCast, Nat.cast_nonneg, pow_nonneg, sqrt_mul, ne_eq, ne,
          not_false_eq_true,
        pow_eq_zero_iff, mul_eq_zero, exp_ne_zero, or_self, sqrt_eq_zero', false_or, not_or, not_le,
        Nat.cast_pos, pos, pow_pos, and_self, log_mul, log_pow, Nat.cast_ofNat, log_exp,
          Nat.cast_add, log_sqrt]
      grw [d]; use D.le_of_hasLogBound
    · simp only [CanonicallyOrderedAdd.prod_pos, twist_one_spec, notMem_empty,
      IsEmpty.forall_iff, implies_true,
        mul_pos_iff_of_pos_left, pos]
  swap
  · ext l
    simp [Y, -Pi.single_apply, inv_mul_cancel_comm, ← Pi.evalAlgHom_apply ℂ _ l (_ • _),
      lineMultiplier, bigChar, E, carrierXi, mul_classSum, map_classSum,
      ↓← Int.cast_smul_eq_zsmul ℂ H, modKernelI]
    ac_rfl
  intro p _ _ hp
  iterate 2 apply weylGauge_classSum_le_one _ (card_classAut_dvd_chosenGroupOrder (by simpa using
    D.nat_le_of_hasLogBound) le_rfl); intro
  rename_i w _; let ι := ιₚ.comp conj
  choose γ hγ _ using fun {n} [Fintype n] ↦ (exists_mul_mem_integralAbove p · 1 (stdSpace D.E n))
  erw [one_smul, star_smul, weylGauge_smul]
  use Bound.mul_le_one (by
    simpa [modKernel_embFin_mul (twistedChi_hasWeight ..) .one, by simpa using
      (modKernel_embFin_mul (L := Fin j) .one e.2 · · 1 1 (γ h)
      1)] using! norm_mul_le_of_le (@(K₀ _ _ (by simp)).1 p _ ⟨ι⟩ hp (hγ _) (hγ _)
    (by simp)) ((K₁ _ (by simp)).1 _ hp (by simp) (hγ h) (by simp))) ?_ (.inr (norm_nonneg _))
  erw [← (?_ : (stdSpace ..).weightRep _ 0 _⁻¹ _ = star _), ← weylGauge_embFin,
    Representation.self_inv_apply, weylGauge_le_one_iff _ (hγ _)]
  · use fun l ↦ @(K₂ _ _ _ (hQ i (D.shortRows i * (γ _).val.valᵀ) l).1).1 p _ ⟨ι⟩ hp
      (sum_mem_integralAbove 1 1 (by simp) (sum_mem_integralAbove _ _ (hγ i.1.out) (hγ w))) (hγ h)
      ((hQ ..).2 _ fun τ x y ↦ let σ := ι.comp (Φ τ); by simpa [← Matrix.map_mul,
        shortRows, ← transpose_mul, mul_assoc, Function.comp_def] using!
          ((adeleExtension_mem_intGL σ (hγ i.1.out)).isIntMatrix.mul (N :=
        .map _ (adeleExtension σ)) (norm_adeleExtension_le_one _ <| hL · ·) y x))
  apply star_injective ((map_weightRep conj ..).trans _); ext
  simp only [weylRep, Pi.zero_apply, zpow_ofNat, pow_zero, prod_const_one, one_smul, RingHom.comp,
    @starRingEnd_apply D.E, map_star_complex, coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      RCLike.star_def,
    RingHomCompTriple.comp_apply, RingHom.mk_coe, InvMemClass.coe_inv, map_inv,
      ← modKernelBilin_apply,
    Algebra.mul_smul_comm, map_zsmul, map_mul, mulVec_eq_sum, Function.comp_apply,
    id_apply, MulOpposite.op_smul, MulOpposite.op_mul, smul_assoc, Finset.sum_apply,
      Pi.smul_apply, transpose_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul, MulOpposite.unop_op, mul_left_comm _ c₂,
      ← smul_sum, ← mul_sum,
    map_neg, implies_true, map_comp_zsmul', star_smul, star_trivial, Pi.star_apply, smul_eq_mul,
      star_mul']
  simp_rw [← smul_eq_mul (schur ..), ← map_smul, ← map_sum]
  congr 2; apply (modKernel_embFin_mul e.1 e.1 ..).trans
  erw [twoSidedSubst_firstColsCoord _ _
    (.trans (congrArg _ (congrArg _ ?_)) (twoSidedSubst_stackedDetProd _ (detRows j i) ..))]
  · simp only [Nat.cast_add, Int.natCast_ediv, add_pos_iff, k_pos, or_true, Nat.cast_pred,
    Nat.cast_ofNat,
      ← card_detIndex_add_bigCharExp, neg_add_rev, add_assoc, add_neg_cancel_left, neg_neg,
        zpow_natCast, _root_.zpow_neg,
      prod_mul_distrib, prod_inv_distrib, InvMemClass.coe_inv, coe_units_inv, ← mapMatrix_apply,
        ← map_det,
      det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, det_fromBlocks_zero₂₁', det_one, one_mul,
        mul_pow, inv_pow,
      ← modKernelBilin_apply, map_smul, smul_eq_mul]
    as_aux_lemma => field_simp [prod_ne_zero_iff]
  · exact detRows_mul_transpose j i (γ i.1.out) (γ w)

end GRH
