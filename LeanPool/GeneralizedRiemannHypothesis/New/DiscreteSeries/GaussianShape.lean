/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.DiscreteSeries.MinorExpansion
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.TailBounds

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Near 1 the coefficient is explicit phase times real factor, uniform error. -/

@[expose] public section

namespace GRH

open Matrix MeasureTheory Finset Fintype Ring Complex ComplexOrder Norms.L2Operator Norms.Frobenius


variable {n} [Fintype n] {ε} {l : @HCParam n ε} {δ T : ℝ} {L A : ℕ} (w : n → ℤ)
  (X : Matrix n n ℂ)

/-- For an integer vector w and a complex matrix X, the real number ∑_{i,j} |w_i − w_j|·|X_ij|². -/
noncomputable abbrev gapWeightedNormSq := ∑ i, ∑ j, |w i - w j| * ‖X i j‖ ^ 2

lemma sum_norm_lie_coordProj_sq : letI a := ∑ j, |w j|; ∑ t ∈ Ioc (-a) a, ‖⁅coordProj (t ≤ w ·),
    X⁆‖ ^ 2 = gapWeightedNormSq w X ∧
    ∑ t ∈ Ioc (-a) a, (coordProj (t ≤ w ·) * X).trace = ∑ i, (w i + a) * X i i := by
  have := neg_sum_abs_le_and_le_sum_abs w
  simp only [coordProj, ← Order.lt_add_one_iff, lie_def, frobenius_norm_sq_eq_sum,
    Matrix.sub_apply, diagonal_mul, ite_mul, one_mul, zero_mul, mul_diagonal, mul_ite,
    mul_one, mul_zero, sub_ite, ite_sub, sub_self, zero_sub, sub_zero, apply_ite norm,
    norm_zero, norm_neg, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    (Ioc ..).sum_comm, trace, diag_apply, Int.cast_sum]
  simp only [← Ico_add_one_add_one_eq_Ioc, sum_ite, Ico_filter_lt, Int.min_add_right,
    Int.min_assoc, sum_const_zero, not_lt, Ico_filter_le, Int.max_add_right, sum_const,
    Int.card_Ico, add_sub_add_right_eq_sub, nsmul_eq_mul, zero_add, Int.max_assoc, add_zero,
    ← add_mul, sub_neg_eq_add]
  constructor <;> congr! <;> norm_cast <;> grind

lemma norm_weightMinors_sq_le_exp (k : maxCompactU ε) : ‖weightMinors w k‖ ^ 2 ≤
  (-(gapWeightedNormSq w k / 2)).exp := by
  simp only [ne_eq, GeneralLinearGroup.det_ne_zero, not_false_eq_true,
    weightMinors_eq_det_zpow_mul_prod _ _ _ (neg_sum_abs_le_and_le_sum_abs w), ←
    sum_neg_distrib, Complex.norm_mul, norm_zpow, U.norm_det, _root_.one_zpow, norm_prod,
    one_mul, ← prod_pow, ← sum_norm_lie_coordProj_sq, sum_div, Real.exp_sum]
  gcongr with t
  have ⟨a, b⟩ := isStarProjection_coordProj (t ≤ w ·)
  nth_rw 1 [principalMinor_eq_det, ← coordProj, ← a, mul_assoc, det_one_sub_mul_comm, sq,
    ← norm_star, ← norm_mul,
    ← det_conjTranspose, ← det_mul, (isHermitian_conjTranspose_mul_self _).det_eq_prod_eigenvalues]
  grw [norm_prod, (Real.add_one_le_exp _).trans_eq' (sub_add_cancel ‖_‖ 1)]
  simp only [coe_algebraMap, norm_real, Real.norm_eq_abs, abs_of_nonneg
    (eigenvalues_conjTranspose_mul_self_nonneg ..), ← Real.exp_sum, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one, ← real_le_real, ofReal_exp, ofReal_sub,
    ofReal_sum, ofReal_natCast, ofReal_neg, ofReal_div, ↓← trace_star_mul_self_eq_norm_sq,
    ofReal_ofNat]
  erw [← (isHermitian_conjTranspose_mul_self _).trace_eq_sum_eigenvalues]
  simp [lie_def, b.isHermitian.eq, mul_sub, sub_mul, mul_assoc, ← maxCompactU.coe_inv, a.eq,
    (coordProj _).trace_mul_comm, trace_mul_comm _⁻¹ (_ * _)]
  grind

/-- Gaussian shape: let l = 2λ have gap 500n³, |l_a| ≤ L, T ≥ max(1, n², n² log(n+L+1)), 10¹²δT ≤ 1,
‖g−1‖ ≤ δ (Frobenius). Then |ψ_λ(g)/exp tr(diag(Λ) log g) − κ| ≤ κ/10 + e^{−100T} for some κ∈[0,1],
log g = `logOneAdd`(g−1), Λ = `HCParam.lowestKType`.

Discrete series coefficients near 1 and explicitly large Bessel functions. -/
lemma dsCoeff_gaussian_shape [Nonempty n]
    (hg : l.HasLargeGap A) (hL : ∀ a, |l a| ≤ L) {g : USign ε} (hZ : ‖g.val.val
  - 1‖ ≤ δ) (hT : 1 ≤ T) (a : card n ^ 2 ≤ T := by nlinarith) (b : card n ^ 2 * Real.log (card n +
  L + 1) ≤ T := by bound) (hδ : δ * T ≤ 1e-12 := by bound) : ∃ κ ∈ Set.Icc (0 : ℝ) 1, ‖l.dsCoeff g /
  (intDiagonal l.lowestKType * logOneAdd (g.val.val - 1)).trace.exp - κ‖ ≤ κ / 10 +
      (-100 * T).exp := by
  obtain ⟨this, ⟨y, y1, y2⟩, H0, t, h⟩ := (norm_nonneg _).trans hZ,
    exists_principalMinor_eq_exp hg g (by nlinarith), kTypeNormSq_pos l.lowestKType,
    (norm_exp_sub_sum_le_exp_norm_sub_sum · 1), measure_ball_le_integral_dsCoeff hL
    (haarK ε) (maxCompactU ε).subtype integrable_of_compactSpace 1 le_rfl
  simp only [Subgroup.subtype_apply, unitary, star, one_classical, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_ofPred_eq, ← maxCompactU.coe_inv, isUnit_iff_ne_zero, ne_eq,
    GeneralLinearGroup.det_ne_zero, not_false_eq_true, nonsing_inv_mul, mul_nonsing_inv,
    and_self, @CStarRing.norm_of_mem_unitary _ instL2OpNormedRing, Std.le_refl,
    Set.ofPred_true, measure_univ, SetLike.coe_mem, dsCoeff_of_mem_maxCompactU,
    integral_const_mul, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left, kTypeNormSq_pos, le_of_lt,
    ↓← ENNReal.ofReal_mul', one_pow, mul_one, ENNReal.one_le_ofReal, range_one,
    sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, one_ne_zero, div_self] at h t
  simp (disch := positivity) only [← Real.log_nonneg_iff, Real.log_mul, Real.log_pow,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
  repeat grw [Real.log_le_self Nat.ofNat_pos.le] at h
  let q := gapWeightedNormSq (-paramAddRho l) (g - 1) / 4
  use q.exp⁻¹, ⟨by bound, by simp only [fieldLe, Real.one_le_exp_iff, zero_mul]; positivity⟩
  set E := @trace ..
  have d k := by simpa [principalMinor_of_forall, coordProj, lie_def, -det_mul] using (y2 ⊤ · k)
  choose r e hr using fun k : maxCompactU ε ↦ show ∃ r, weightMinors _ _ =
    (q - E - r).exp ∧ ‖r‖ ≤ 1e6 * δ * (q + gapWeightedNormSq l.lowestKType k / 2 + card n ^ 2) by
    choose x f i using fun t ↦
      y2 (t ≤ (-paramAddRho l) ·) (by simp [← hg.paramAddRho_lt_iff]; lia) k
    refine ⟨_, by rw [weightMinors_eq_det_zpow_mul_prod (d k ▸ exp_ne_zero _) _ _
      (neg_sum_abs_le_and_le_sum_abs _), d, funext f,
      ← exp_intCast_mul, ← exp_sum, ← exp_add, sub_sub_self], ?_⟩
    simp_rw [sum_add_distrib, ← sub_sub, sum_norm_lie_coordProj_sq, ← sum_div, add_mul]
    conv_lhs => enter [1, 1]; simp [lowestKType, E, q, trace, sub_mul, mul_sum,
      ← sum_norm_lie_coordProj_sq]; ring_nf
    grw [norm_sub_le, norm_sum_le, norm_sum_le, i, ← mul_sum, norm_mul_le_of_le (r₁ := card n)
      (mod_cast abs_twoRho_le ..)
      ((norm_logOneAdd_le (hZ.trans (by nlinarith))).trans' (by grw [← sq_le_sq₀,
      frobenius_norm_sq_eq_sum, ← single_le_sum, ← single_le_sum] <;>
      simp [Finset.sum_nonneg])), hZ,
      sum_add_distrib, (sum_norm_lie_coordProj_sq ..).1, (sum_norm_lie_coordProj_sq ..).1.trans_le
      (c := gapWeightedNormSq l.lowestKType k + 2 * card n * re (k.val.val.valᴴ *
      k).trace) (by simp only [gapWeightedNormSq, Pi.neg_apply, sub_neg_eq_add, Int.cast_abs,
            Int.cast_add, Int.cast_neg, Int.cast_sub,
            trace_star_mul_self_eq_norm_sq, frobenius_norm_sq_eq_sum,
            ofReal_sum, re_sum, ofReal_re, mul_sum, ← sum_add_distrib, ←
            add_mul]
                    gcongr; norm_cast; grind [lowestKType, twoRho])]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← maxCompactU.coe_inv, isUnit_iff_ne_zero,
      ne_eq, GeneralLinearGroup.det_ne_zero, not_false_eq_true, nonsing_inv_mul, trace_one,
      natCast_re, ← sub_nonneg, sub_zero, q]; ring_nf; positivity
  grw [y1, flenstedJensen, div_right_comm, div_sub' (by positivity), norm_div,
    Complex.norm_of_nonneg H0.le,
    div_le_iff₀ H0, ← integral_div, ← integral_complex_ofReal, ← integral_mul_const, ← integral_sub
    (integrable_of_compactSpace (by fun_prop (disch := simp [*]))) integrable_of_compactSpace,
    add_mul, ← integral_const_mul, ← average_const (haarK ε) (_ * _), average_eq_integral,
    ← integral_add integrable_of_compactSpace integrable_of_compactSpace]
  refine norm_integral_le_of_norm_le integrable_of_compactSpace (.of_forall fun k ↦ ?_)
  simp [e, mul_conj', exp_sub]; field_simp
  simp only [Complex.norm_div, Complex.norm_mul, norm_pow, norm_real, norm_norm, norm_exp,
    ofReal_re, isUnit_iff_ne_zero, ne_eq, Real.exp_ne_zero, not_false_eq_true,
    IsUnit.div_mul_cancel]
  by_cases ‖r k‖ < 20⁻¹
  · grw [norm_exp_sub_one_le, ← H0] <;> nlinarith
  grw [← sq_nonneg, zero_add, t, sub_one_lt, norm_weightMinors_sq_le_exp, ← Real.exp_log H0]
  field_simp
  simp [← Real.exp_add]
  nlinarith [hr k, le_mul_of_one_le_right this hT]

end GRH
