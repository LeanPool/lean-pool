/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.SiegelWeil.AuxPairVanishing

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Non-lifts sharing one Hecke root have zero theta periods (see
New.Rows.MemberOrthogonality).

This file: Climbing the theta tower: bounded descents with a too small Hecke root vanish. -/

@[expose] public section

namespace GRH

open Matrix MeasureTheory WeilData Space Splitting Finset Fintype Real G MatMul
variable {E r n m p} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] [Fintype m]
  [Fintype p] {s t} {W : Space E r s} {W' : Space E m t} {V : Space E n 1} {a S Y}
  (h0 : DescentsVanish W V a S Y) (D : W'.Splitting W p)

omit [WeilData E] in
/-- Let F be a bounded function on the adelic unitary group of rank m, spherical at a split
place w and killed by the Hecke polynomial at w evaluated at X. If q_w^{m+1}|X| ≤ 1, then F
= 0. -/
lemma eq_zero_of_heckePolyOp_eq_zero {F w X} (hw : w.IsSplit) (hK : F ∈ sphericalAt (finRightRep E
  t) w) (h : heckePolyOp (finRightRep ..) hw X F = 0) (hX : w.q ^ (card m + 1) * ‖X‖ ≤ 1) (b :
  BddAbove (.range (‖F ·‖))) : F = 0 := have P := q_binomial_submodule m (ResField w) ⊤ (-‖X‖); by
  let r U : G E t := (1, atSplit hw (transposeGL (basicCosetRep U)))
  refine funext (fun g ↦ norm_le_zero_iff.1
    (maximum_principle b (heckePolyCoeff X) (· / r ⊥ * r ·) (l := 2) ?_ (fun g ↦ ?_) g)) <;>
    simp only [mem_levelSpace, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply,
      MonoidHom.one_apply, one_smul, funext_iff, rightRegular_apply_apply, Subtype.forall,
      Subgroup.mem_inf, Gf.mem_supportedOn, Set.mem_singleton_iff, and_imp, heckePolyOp_eq_sum hw
      hK, heckePolyCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, le_top,
      filter_true, neg_neg, trivialHecke, finrank_top, Module.finrank_fintype_fun_eq_card,
      mul_neg, sub_neg_eq_add, Complex.norm_mul, norm_pow, norm_neg, RCLike.norm_natCast] at *
  · norm_cast at *
    grw [P, card_ResField, prod_one_add_le_exp_sum _ (by bound), ← lt_log_iff_exp_lt
      two_pos, ← sum_mul, ← log_two_gt_d9, ← Nat.cast_sum, Nat.geomSum_lt w.one_lt_q fun _ ↦
      mem_range.1, pow_succ, ← Nat.mul_le_mul_left _ w.one_lt_q] at *
    grind
  · simpa [h, r, two_mul, le_sub_iff_add_le] using norm_sum_le (univ.erase ⊥) fun U ↦
      heckePolyCoeff X U * F (g / r ⊥ * r U)

include h0 D
attribute [local simp] sourceTerm lt_sqrt lCoord CharUnramifiedAt AutChar.frobValue
  kronecker_mulVec_eq_matToVec name_boxIndicator projOn_empty
  Splitting.zeroTerm_apply coordMatrix kAdelic

lemma DescentsVanish.integral_sourceTerm_eq_zero [IsBaseAdapted D] {f} (hf : projOn _ S f =
  f) g : ∫ h, θ _ (D.sourceTerm V 0 (pairWeil _ V (a * upsilonU1 ^ card p) 1 (g, h) f)) * Y
  h ∂V.quotMeasure = 0 := by
  choose κ hκ t _ _ c z u e using D.iwasawa g
  have decomposed (h : G E (1 : n → ℤˣ)) : (g, h) =
      (D.radicalElt c z, 1) * (D.levi (t, u), h) * (κ⁻¹, 1) := by simp [← e]
  simp only [decomposed, mul_assoc, map_mul, mul_apply_eq_comp, sourceTerm_radicalElt,
    conjTranspose_zero, stdForm_one, Matrix.mul_one, Matrix.mul_zero, mul_zero, trace_zero,
    AddChar.map_zero_eq_one, Circle.coe_one, Matrix.zero_mul, matToVec_zero, sourceTerm_levi,
    map_smul, Heisenberg.Rep.rho_zero_apply, one_smul, θ_apply, smul_eq_mul, integral_const_mul,
    mul_eq_zero, inv_eq_zero, Circle.coe_ne_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero,
    ideleAbs_nonneg_and_ne_zero, sqrt_eq_zero, ne_eq, false_and, false_or]
  exact congr($(h0 _ (projOn_pairWeil hf (κ⁻¹, 1) (by simp [mem_Kf_iff.1 hκ.2]) ▸ by
    simpa [mixedTerm_zero] using
      ((isAdapted_homSource D V).omega_projOn_of_isMixedLaw isMixedLaw_mixedTerm 0 _).symm)) _)

/-- Let W' = W ⊕ ℍ^p (adapted), V definite, r = rk W, n = rk V > 2r + 2p + 3, w split, wBar ∈ S,
a's base change unramified at wBar, Y automorphic, spherical at w, H_w(X)Y = 0, |X| =
q_w^{(r+2−2n)/2}. Then `DescentsVanish` for W, a implies it for W', aυ^p. -/
lemma descentsVanish_add_planes [IsBaseAdapted D] (hY : V.IsAutomorphic Y) {w} (hw :
  w.IsSplit) (ha : CharUnramifiedAt a.baseChange.finPart (star w))
  (hw' : star w ∈ S) (hK : Y ∈ sphericalAt (finRightRep ..) w) {X} (hX : ‖X‖ = (√w.q ^ card r *
  w.q ^ (card n - card r - 1))⁻¹) (hP : heckePolyOp (finRightRep ..) hw X Y = 0) (h : 2 * card
  r + 2 * card p + 3 < card n) : DescentsVanish W' V (a * upsilonU1 ^ card p) S Y := by
  induction hl : card p generalizing m p
  case zero =>
    intro f hf
    ext g
    rw [card_eq_zero_iff] at hl
    simpa [univ_eq_empty, mulVec_eq_sum] using! h0.integral_sourceTerm_eq_zero D hf g
  case succ =>
    rename_i l ih _ _ _
    intro f hf
    ext g
    set χ := a * _
    let Θ := (pairThetaKer W' V χ 1).swap
    have card_eq := D.card_eq
    have sqrt_sq : √(w.q : ℝ) ^ 2 = w.q := Real.sq_sqrt (Nat.cast_nonneg _)
    have sqrt_gt_one : 1 < √(w.q : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast w.one_lt_q)
    have power_root (k : ℕ) : (w.q : ℝ) ^ k = √(w.q : ℝ) ^ (2 * k) := by
      rw [pow_mul, sqrt_sq]
    have norm_x : ‖X‖ = (√(w.q : ℝ) ^ (card r + 2 * (card n - card r - 1)))⁻¹ := by
      rw [hX, pow_add, pow_mul, sqrt_sq]
    refine (Θ.exists_clm_lift hY.mem_rapidFunctions).elim fun L e ↦
      e .. ▸ ext_integrated _ hf fun P y _ ↦ e .. ▸ ?_
    set f := integrated _ (polyVector _ P) _
    replace hf : projOn _ S f = f := by simp +contextual [f, finHeisOp, finVec, *]
    obtain ⟨⟨C, A, h₀⟩, ⟨c, u⟩, ⟨D', _, -⟩, K, h₅, H⟩ := Θ.moderate_growth,
      V.exists_short_basis_matrix, exists_isBaseAdapted_stage D (equivOfCardEq (α := Unit ⊕ Fin l)
      (by simp; omega)), hecke_transfer_of_equivariant (k := card n - card m) (by omega) (a :=
      χ) (by simp_all [χ, charUnramifiedAt_upsilon ..]) (b := 1) (by simp) hw.star (f := f) (hf
      ▸ by simp [← projOn_union, hw']) Θ.liftBilin (.linHom 1 (finRightRep ..))
      (V.rapidFunctions.toRepresentation.linHom 1) fun g h ↦ by ext y; simpa [mul_assoc] using!
      (Θ.lift_equivariant (y.property.1.comp_mul_right h⁻¹) f h ..).symm
    rw [sphericalAt, maxCompactAt,
      Gf.supportedOn_star] at *
    simp only [trivialHecke, q_star, AutChar.frobValue, star_star] at H
    lift Y to V.rapidFunctions.toSubmodule using hY.mem_rapidFunctions
    have J := heckePolyOp_adjoint hw («π» := V.rapidFunctions.toRepresentation) .applyₗ
      (Subtype.ext <| hK ·) h₅ (by simp) X
    rw [Submodule.coe_eq_zero.1 ((map_heckePolyOp (Submodule.subtype _) _).trans hP), map_zero, H,
      map_smul, map_heckePolyOp _ (π' := finRightRep ..) _] at J
    refine congr($(eq_zero_of_heckePolyOp_eq_zero hw (by apply congr($(K ·) Y))
      ((IsUnit.prod_iff.2 fun i ↦ isUnit_one_sub_of_norm_lt_one ∘ ?_).smul_eq_zero.1 J.symm)
      ?_ ?_) g)
    case refine_1 i =>
      intro hi
      have hi' := mem_range.1 hi
      simp only [norm_mul, norm_pow, Complex.norm_natCast, HeckeChar.norm_atUnif, one_mul,
        RingHom.id_apply, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), norm_x]
      rw [power_root i, ← mul_assoc, ← pow_add, mul_inv_lt_iff₀ (by positivity), one_mul,
        pow_lt_pow_iff_right₀ sqrt_gt_one]
      omega
    case refine_2 =>
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, HeckeChar.norm_atUnif,
        one_mul, RingHom.id_apply, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), norm_x]
      rw [power_root (card m + 1), power_root (card n - card m)]
      rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      rw [← div_eq_mul_inv, div_div, ← pow_add, div_le_one (by positivity),
        pow_le_pow_iff_right₀ sqrt_gt_one]
      omega
    let ℓ := θ _ - θ _ ∘L (D'.homSource V).zeroTerm
    have cov {φ B} (h : ∀ b, ‖θ _ φ - θ _ (ϱ _ ((D'.homSource V).kAdelic *ᵥ b) φ)‖ ≤ B) : ‖ℓ φ‖ ≤
      B := by
      simpa [ℓ, quotMean, integral_sub,
        by simpa using ((D'.homSource V).isContPeriodic_along_k φ 0).integrable_out]
        using! norm_quotMean_le (_root_.GRH.ratVectors ..) h
    obtain ⟨B, hB⟩ := exists_norm_name_le (S := W') (T := V) (p := n) (q := Unit) χ 1
      disjoint_bot_left (Ψ := boxIndicator _ ⊥)
      (finHeisOp_mem_finitePart y vacElem_mem_finitePart) 0 A (C + C) c
    let bound := B * (weightedNorm (0 + A) (polyVector (realSigns E (homSigns t 1)) P)).toReal *
      Y.property.2.bounded.choose
    refine ⟨bound * V.quotMeasure.real Set.univ, ?_⟩
    rintro _ ⟨g, ⟨⟩⟩
    choose! ξ h1 i e using W'.exists_short_isotropic
    choose! γ hγ using fun l ↦ W'.witt (.of_ne_zero (h1 l <| ext_col fun () ↦ ·)) ⟨_,
      D'.gram_lk⟩ (D'.gram_kk ▸ i l)
    have b := ae_of_all V.quotMeasure fun h ↦ norm_mul_le_of_le (by
      simpa only [height, (V.move h).firstMinimum_le_one.antisymm one_le_firstMinimum, pow_zero,
        mul_one] using hB _ (W'.ratEmbed γ * g) h ℓ _ _ (weightedNorm_polyVector_ne_top _ P)
        (one_le_height ..) (W'.height_pos g) (fun _ ↦ cov fun b ↦ by grw (transparency :=
        .default) [varrho_pairWeil, norm_sub_le, Θ.swap.theta_rat_mul, h₀, Θ.swap.theta_rat_mul,
        h₀] <;> simp [Γ, add_mul]) fun l ↦ (u h).rec fun Y u ↦ ⟨_, _, _, _, u,
        fun j ↦ by simpa [baseLattice, ↓move_vecAtPoint, ← hγ l, ← replicateCol_mulVec,
        col_apply', ← mat_mul, ← ratEmbed_mulVec_vecAtPoint, archCoords] using e l j,
        le_rfl, .inr D'.gram_kk,
        fun z φ ↦ congr($(by simp [← vecAtPoint_hom]) - θ _ $(by simp [← zeroTerm_rho_kAdelic
        (matToVec (V.dualFrame.val * V.coordMatrix 1 z)) φ, ↓homSource_kAdelic,
        -transpose_mul, Space.ratMap, W'.map_J])), .inr fun φ B H ↦ cov fun b ↦ by
      simpa [ℓ, ← (Y.val.map _).mul_assoc, ← zeroTerm_rho_kAdelic b (ω _ _ φ), ↓homSource_kAdelic,
        ← mat_mul, ← h.mat.mul_assoc, ↓mat_preserves_stdForm, pairWeil, ω_ϱ,
        ← mul_sub, -transpose_mul, -θ_apply] using H (matToVec (Y⁻¹.val.map toAdele * V.x.val *
        V.dualFrame⁻¹.val * vecToMat b))⟩) (Y.property.2.bounded.choose_spec h)
    let g₀ := W'.ratEmbed γ * g
    let integrand (h : G E (1 : n → ℤˣ)) :=
      θ _ (pairWeil W' V χ 1 (g₀, h) f) * Y.val h
    let constantTerm (h : G E (1 : n → ℤˣ)) :=
      θ _ ((D'.homSource V).zeroTerm (pairWeil W' V χ 1 (g₀, h) f)) * Y.val h
    have name_empty : (W'.hom V).name (⊥ : Set (FinPlace E)) (boxIndicator (n × m) ⊥)
        ((W'.hom V).finHeisOp y (W'.hom V).vacElem) =
          (W'.hom V).finHeisOp y (W'.hom V).vacElem := by
      rw [name_boxIndicator disjoint_bot_left]
      exact (W'.hom V).projOn_empty _
    have pointwise : ∀ᵐ h ∂V.quotMeasure, ‖integrand h - constantTerm h‖ ≤ bound := by
      simpa only [integrand, constantTerm, ℓ, sub_apply,
        ContinuousLinearMap.comp_apply, sub_mul, bound, g₀, f, inv_one, one_pow, mul_one,
        name_empty] using b
    have int_main : Integrable integrand V.quotMeasure := Θ.integrable_theta_mul Y.property f g₀
    have int_sub : Integrable (fun h ↦ integrand h - constantTerm h) V.quotMeasure :=
      .of_bound (hY.rec (by unfold integrand constantTerm; fun_prop)) _ pointwise
    have int_ct : Integrable constantTerm V.quotMeasure := by
      convert int_main.sub int_sub using 1
      ext h
      exact (sub_sub_cancel _ _).symm
    have zero : ∫ h, constantTerm h ∂V.quotMeasure = 0 := by
      simpa +zetaDelta [constantTerm, g₀, mul_assoc, sub_mul] using! (ih (removePlanes ..)
        (by simp; omega) (by simp)).integral_sourceTerm_eq_zero D' hf g₀
    have equality : lift Θ f Y.val g = ∫ h, integrand h - constantTerm h ∂V.quotMeasure := by
      rw [integral_sub int_main int_ct, zero, sub_zero]
      exact (Θ.fixesLeft_lift _ ⟨γ, rfl⟩ g).symm
    change ‖lift Θ f Y.val g‖ ≤ _
    rw [equality]
    exact norm_integral_le_of_norm_le_const pointwise

end GRH
