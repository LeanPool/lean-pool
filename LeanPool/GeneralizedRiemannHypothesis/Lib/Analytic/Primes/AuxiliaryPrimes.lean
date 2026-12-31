/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Dynamics.Newton
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Analytic.DirichletTheta.MellinTheta
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Analytic.Landau.PolarLandau

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: A prime in a long window (weak form of the Siegel-Walfisz theorem). From a small
zero-free disc at 1, this file only finds one prime congruent to 1 modulo a power of a fixed
multiple of 4, with its logarithm in a long window. It gives no asymptotic count. Source: Montgomery
and Vaughan, Multiplicative Number Theory I, 2007, Cor. 11.19.

This file: A prime 1 modulo M^k with logarithm in a long window; zero-free disc. -/

@[expose] public section

namespace GRH

attribute [-instance] IdemSemiring.toCanonicallyOrderedAdd IdemSemiring.toMulLeftMono
open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real
  Topology vonMangoldt Chebyshev Polynomial ZMod MulChar

/-- For 0 < r < 1/9 there is C ≥ 0 with |L(s, χ)| ≤ C q^(2r) on the disc |s − 1| ≤ r, for every
modulus q and every non-principal character χ mod q. -/
lemma exists_norm_LFunction_le {r} (h0 : 0 < r) (_ : r < 9⁻¹) : ∃ C ≥ 0, ∀ {q} [NeZero q]
    {χ : DirichletCharacter ℂ q} {s}, χ ≠ 1 → dist s 1 ≤ r → ‖χ.LFunction s‖ ≤ C * q ^ (2 * r) := by
  have p s := by simpa [← dist_eq_norm] using abs_re_le_norm (s - 1)
  choose c c0 hc using
    (@exists_pos_le_norm_gaussianMellin · _ (isCompact_closedBall 1 r) (by simp; grind))
  exact ⟨_, norm_nonneg (_ / c ·), @fun q ⟨_⟩ χ s hχ hs ↦ by
    have ⟨j, hp⟩ : ∃ j : Fin 2, χ (-1) = (-1) ^ j.val := by simpa using! χ.even_or_odd
    grw [← norm_le_pi_norm, ← le_norm_self, div_mul_eq_mul_div, le_div_iff₀' (c0 j), hc j s hs,
      ← norm_mul, ← mellin_gaussianTheta_char hχ hp (by grind), mellin, norm_integral_le_of_norm_le
      (((GammaIntegral_convergent h0).const_mul (3 * rexp 1)).mul_const _)
      (ae_restrict_of_forall_mem (by simp) fun t (k : 0 < t) ↦ ?_), integral_mul_const]
    grw [norm_smul, le_min (summable_and_norm_gaussianTheta_le (by simp) k).2
      (norm_gaussianTheta_char_le hχ hp k), min_def]
    split <;> simp (disch := positivity) [← log_le_log_iff, abs_le] at * <;>
      nlinarith [p s, log_natCast_nonneg q]⟩

/-- Let M > 0 be a multiple of 4 and A natural. For small η > 0, all k ≥ 2 with M^k ≤ η^{−A},
all characters χ mod M^k and |s − 1| ≤ η, one has η|LTilde′(s, χ)| < |LTilde(s, χ)|, where LTilde is
`entireL`. -/
lemma eventually_mul_norm_deriv_entireL_lt A {M : ℕ} [NeZero M] (e : 4 ∣ M) : ∀ᶠ η : ℝ in 𝓝[>] 0,
  ∀ k > 1, ∀ χ s,
  M ^ k ≤ (η ^ A)⁻¹ → dist s 1 ≤ η → ¬‖entireL χ s‖ ≤ η * ‖deriv (@entireL (M ^ k) _ χ) s‖ := by
  obtain ⟨⟨r, h0, _⟩, m, f⟩ := exists_pos_mul_lt one_pos (20 * A + 18 : ℝ), e
  have ⟨K, _, hC⟩ := exists_norm_LFunction_le (add_pos h0 h0) (by nlinarith)
  filter_upwards [mem_inf_of_left (eventually_closedBall_subset (by
    simp only [Set.mem_range, neg_mul, forall_exists_index, forall_apply_eq_imp_iff, eventually_all,
      eventually_and]
    intro; and_intros <;> apply ContinuousAt.eventually_lt <;> first
      | fun_prop (disch := grind) | simp (disch := bound) [entireL_ne_zero] : ∀ᶠ x in 𝓝 (0, 1), ∀ f
    ∈ range (@entireL (M ^ 2) _), x.1 * ‖deriv f x.2‖ < ‖f x.2‖ ∧ x.1 ^ (-A * (2 * (r + r)) * 5 + 1)
    * ‖f x.2‖ ^ 3 * (3 / r) ^ 4 * K ^ 5 < 1)), Ioc_mem_nhdsGT h0] with η H ⟨hη, j⟩ k o χ s hk hs h7
  have H {s} hs χ (h : χ ^ 2 = 1) := @H (η, s) (max_le (c := η) (by simp; grind) hs) (entireL χ)
    (((χ.factorsThrough_iff_ker_unitsMap (pow_dvd_pow M o)).2 fun u hu ↦
    ((intCast_eq_intCast_iff_dvd_sub u.val.cast 1 _).1 (by
      simp only [intCast_cast, Int.cast_one]
      use congr($(hu).val))).elim fun t a ↦ by
    obtain ⟨⟨c⟩⟩ := (C (M * m * t) + X ^ 2 + X).existsUnique_nilpotent_sub_and_aeval_eq_zero
      (x := 0 * u.val) ⟨k, by simp [mul_pow, natCast_pow_eq_zero_of_le]⟩ (by
      simp), congr($a + u.val)
    ext; simpa [show u = (1 + 2 * c) ^ 2 by simp [f, map_ofNat] at *; grind, ← pow_apply', h] using
      one_apply_coe u).2.imp fun g a ↦ by ext s; fun_cases entireL g <;> by_cases s =
    1 <;> simp [LFunction_changeLevel, Nat.primeFactors_pow, *, entireL, o.ne_zero,
    LFunctionTrivChar_eq_mul_riemannZeta] <;>
    simpa [*, Nat.primeFactors_pow] using g.LFunction_changeLevel dvd_rfl)
  have ⟨h, n, h1⟩ : χ ^ 2 ≠ 1 ∧ χ ≠ 1 ∧ dist (1 + η : ℂ) 1 ≤ η := by simp; grind [one_pow]
  have hd (z : ℂ) (b : dist z 1 ≤ η) := norm_deriv_le_of_forall_mem_sphere_norm_le h0
    (differentiable_LFunction n).diffContOnCl fun w a ↦ hC n (by grw [dist_triangle, a.le, b, j])
  apply ((H h1 1 (by simp)).2.trans_le (norm_LFunction_product_ge_one χ hη 0)).not_ge
  simp only [entireL, ↓reduceIte, ofReal_zero, mul_zero, add_zero, Complex.norm_mul, norm_pow,
    rpow_add, rpow_mul hη.le, rpow_neg_natCast, zpow_neg, zpow_natCast, rpow_ofNat, rpow_one,
    ne_eq, add_eq_left, ofReal_eq_zero, hη.ne', not_false_eq_true, Function.update_of_ne,
    add_sub_cancel_left, norm_real, norm_eq_abs, abs_of_pos, n, f, hη] at h7 ⊢
  nth_grw 1 [norm_le_insert' (χ.LFunction _), h7, hd, (convex_closedBall
    ..).norm_image_sub_le_of_norm_deriv_le (by fun_prop) hd hs h1, ← dist_eq_norm,
    dist_triangle_right, hs, h1, hC h, ← hk] <;> grind

private lemma exists_contour_shift (U : ℝ) {X : ℝ} (hX : 0 < X) {z : ℂ}
    (hz : ‖z‖ = X⁻¹) : ∃ τ ≥ 0, τ ≤ X ^ 2 ∧
      2 - (U + τ) * z.re ≤ (2 - U * z - X / 4 * (1 + X * z) ^ 2 : ℂ).re := by
  refine ⟨X ^ 2 / 2 * (1 + X * z.re), ?_⟩
  obtain ⟨lower, upper⟩ : -1 ≤ X * z.re ∧ X * z.re ≤ 1 := by
    rw [← abs_le, abs_mul, abs_of_pos hX]
    grw [z.abs_re_le_norm, hz, mul_inv_cancel₀ hX.ne']
  have imaginary : X ^ 2 * z.im ^ 2 = 1 - (X * z.re) ^ 2 := by
    rw [← z.sq_norm_sub_sq_re, hz]
    field_simp
  have exponent : (2 - U * z - X / 4 * (1 + X * z) ^ 2 : ℂ).re =
      2 - U * z.re - X / 4 * ((1 + X * z.re) ^ 2 - X ^ 2 * z.im ^ 2) := by
    simp [sq, hX.ne']; ring
  refine ⟨mul_nonneg (by positivity) (by linarith), ?_, le_of_eq ?_⟩
  · calc
      _ ≤ X ^ 2 / 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = X ^ 2 := by ring
  · linear_combination -exponent - X / 4 * imaginary

/-- Let M > 0 be a multiple of 4 and A natural. For large W, all k ≥ 2 with M^k ≤ W^A and all U in
[W, W^A], there is a prime p ≡ 1 mod M^k with U ≤ log p ≤ U + W.

Known result: A prime in a long window (weak form of the Siegel-Walfisz theorem). -/
lemma exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] (hM : 4 ∣ M) : ∀ᶠ W : ℝ in atTop, ∀ k > 1,
  M ^
  k ≤ W ^ A → ∀ U ∈ Icc W (W ^ A), ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ .log p ∈ Icc U (U + W) := by
  obtain ⟨t, n, C, hC⟩ := tendsto_sqrt_atTop, (hasDerivAt_term · · · |>.differentiableAt),
    (LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := 3 / 4) (by simpa [sum_filter,
    psi_sub_theta_eq_sum_not_prime, sqrt_eq_rpow] using! isBigO_psi_sub_theta_sqrt.natCast_atTop)
    (by bound) (by simp) (by bound)).norm
  filter_upwards [mem_atTop (C ⊔ 0), t (tendsto_inv_atTop_nhdsGT_zero
    (eventually_mul_norm_deriv_entireL_lt (2 * A) hM)), t (tendsto_exp_mul_div_rpow_atTop (2 *
    A * 2) 4⁻¹ (by simp) (Ioi_mem_atTop (.exp 2))), t (mem_atTop 9)] with W _ h hW g k o hq U hV
  set q := M ^ k
  simp_all only [sup_le_iff, gt_iff_lt, pow_mul, not_le, preimage_ofPred_eq, inv_pow, inv_inv,
    mem_ofPred_eq, sq_sqrt, Set.mem_preimage, sqrt_nonneg, rpow_mul, rpow_ofNat, rpow_natCast,
    Set.mem_Ioi, Set.mem_Icc, ← natCast_eq_natCast_iff, Nat.cast_one]
  have ⟨D, d, p, scaling⟩ : ∃ D > 0, 0 < W ∧ U * D = 1 := ⟨U⁻¹, by grind [inv_pos]⟩
  let a n : ℂ := @residueClass q 1 n
  let F z := (1 - z * ∑ χ, logDeriv (@entireL q _ χ) (1 + z)) / q.totient
  have e z (h : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) := by
    convert (LSeriesHasSum.sum (S := ⊤) fun χ _ ↦ @LSeriesHasSum_mul_vonMangoldt q χ _ _ ?_).smul
      q.totient⁻¹ <;> simp [a, residueClass_eq, h, ite_div]
    field [ne_zero_of_re_pos h]
  have hb {z : ℂ} (u : ‖z‖ ≤ (√W)⁻¹) :
      (∀ χ : DirichletCharacter ℂ q, entireL χ (1 + z) ≠ 0) ∧ ‖F z‖ ≤ 2 :=
    have h := (h k o · (1 + z) hq (by simpa))
    ⟨(norm_pos_iff.1 <| h · |>.trans_le' (by bound)), by
    grw [norm_div, mul_sum, norm_sub_le, norm_sum_le]
    simp only [norm_one, logDeriv, Pi.div_apply, mul_div, Complex.norm_div, Complex.norm_mul,
      RCLike.norm_natCast]
    grw [u, h, div_self_le_one]
    simp [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ, field, mul_two, NeZero.one_le]⟩
  let initial (z : ℂ) := ∑ n ∈ range ⌈U.exp⌉₊ with Real.log (n : ℕ) < U, term a (1 + z) n
  let boundary (z : ℂ) := (F z - z * initial z) / (2 - U * z - √W / 4 * (1 + √W * z) ^ 2).exp
  have differentiableBoundary : DifferentiableOn ℂ boundary (Metric.closedBall 0 (√W)⁻¹) := by
    intro z hz
    have nonvanishing := (hb (by simpa using hz)).1
    apply DifferentiableAt.differentiableWithinAt
    dsimp [boundary, initial, F]
    fun_prop (disch := simp_all) [logDeriv]
  by_contra
  apply (@norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ _ _ _ 0 (√W)⁻¹ U boundary 0
    (by simpa) (differentiableBoundary.diffContOnCl_ball le_rfl) fun z u ↦ ?_).not_gt
  · simp only [fieldLe, fieldLt, gt_iff_lt, fieldEq, ne_eq, Complex.norm_div, RCLike.norm_natCast,
    not_exists, not_and, not_le, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, div_one,
    iteratedDeriv_zero, add_zero, zero_mul, sub_zero, one_div, mul_zero, one_pow, mul_one,
    norm_inv, norm_exp, sub_re, re_ofNat, div_ofNat_re, ofReal_re, Real.exp_sub, F, boundary] at *
    have powerPositive : 0 < W ^ A := pow_pos p _
    have totientPositive : (0 : ℝ) < q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (pow_pos (Nat.pos_of_ne_zero (NeZero.ne M)) _)
    have totientLe : (q.totient : ℝ) ≤ W ^ A :=
      (show (q.totient : ℝ) ≤ (q : ℝ) by exact_mod_cast q.totient_le).trans (by simpa [q] using hq)
    calc
      U * rexp 2 ≤ W ^ A * rexp 2 := mul_le_mul_of_nonneg_right hV.2 (exp_pos _).le
      _ < rexp (√W / 4) / W ^ A := by
        apply (lt_div_iff₀ powerPositive).2
        convert hW using 1 <;> ring_nf
      _ ≤ rexp (√W / 4) / q.totient :=
        div_le_div_of_nonneg_left (exp_pos _).le totientPositive totientLe
  dsimp [boundary, initial]
  rw [Complex.norm_div, Complex.norm_exp]
  set E := (2 - U * z - √W / 4 * (1 + √W * z) ^ 2).re
  rw [div_le_iff₀ (exp_pos E)]
  have onSphere : ‖z‖ = (√W)⁻¹ := by simpa using u
  obtain ⟨τ, nonnegativeShift, shiftLe, exponentLe⟩ : ∃ τ ≥ 0, τ ≤ W ∧
      2 - (U + τ) * z.re ≤ E := by
    simpa only [sq_sqrt p.le, E] using exists_contour_shift U (sqrt_pos.2 p) onSphere
  have positiveU : 0 < U := p.trans_le hV.1
  have radiusLeU : √W ≤ U := by
    nlinarith [sq_sqrt p.le, mul_nonneg (show 0 ≤ √W - 1 by linarith) (sqrt_nonneg W), hV.1]
  have scale : D = U⁻¹ := by
    rw [← one_div, eq_div_iff positiveU.ne', mul_comm, scaling]
  have normScale : ‖(D : ℂ)‖ ≤ (√W)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos d, scale]
    exact inv_anti₀ (sqrt_pos.2 p) radiusLeU
  have b : re (F D / D) ≤ 2 * U := by
    calc
      _ ≤ ‖F D / D‖ := re_le_norm _
      _ = ‖F D‖ / D := by simp [Real.norm_eq_abs, abs_of_pos d]
      _ ≤ 2 / D := (div_le_div_iff_of_pos_right d).2 (hb normScale).2
      _ = 2 * U := by rw [div_eq_iff d.ne']; nlinarith [scaling]
  have G := (hasSum_re (e D d)).congr_fun fun n ↦ (re_eq_norm.2 (mod_cast term_nonneg
    (by simp [a, residueClass_nonneg]) _)).symm
  have key (n : ℕ) σ (h : .log n * (σ - z.re) ≤ E) : ‖term a (1 + z) n‖ ≤ E.exp *
      ‖term a (1 + σ) n‖ := by grw [← h]; by_cases n = 0 <;>
    simp [*, ↓cpow_add, cpow_def, field, mul_sub, Real.exp_sub, ← natCast_log]
  obtain ⟨v, x | x⟩ := onSphere ▸ inv_anti₀ (by simp) g, le_or_gt z.re D
  · have nearBound : U * z.re ≤ 1 := (mul_le_mul_of_nonneg_left x positiveU.le).trans_eq scaling
    have shiftBound : τ * z.re ≤ 1 := (mul_le_mul_of_nonneg_left x nonnegativeShift).trans
      ((mul_le_mul_of_nonneg_right (shiftLe.trans hV.1) d.le).trans_eq scaling)
    have exponentNonneg : 0 ≤ E := by nlinarith
    grw [norm_sub_le, norm_mul, (hb onSphere.le).2, v, norm_sum_le, key, ← mul_sum,
      sum_le_hasSum _ (by simp) G, b] <;> simp at * <;>
      nlinarith [E.one_le_exp exponentNonneg, sq_sqrt p.le]
  grw [← mul_div_cancel₀ (F z) (ne_zero_of_re_pos (d.trans x)), ← mul_sub, norm_mul, v,
    sum_filter, (HasSum.sub (e z (by bound)) (hasSum_sum_of_ne_finset_zero (by grind [Nat.lt_ceil,
    lt_exp_of_log_lt]))).norm_le_of_bounded ((hC.add G).mul_left E.exp) fun n ↦ ?_, b]
  · nlinarith [exp_pos E]
  split
  · simp only [sub_self, norm_zero]
    bound
  simp only [sub_zero]
  by_cases tail : U + W < .log n
  · grw [key n D (by nlinarith)]
    bound
  · have positiveRealPart : 0 < z.re := d.trans x
    have realPartLe : z.re ≤ 4⁻¹ := (re_le_norm z).trans (v.trans (by norm_num))
    have widthBound : W * z.re ≤ U * 4⁻¹ :=
      (mul_le_mul_of_nonneg_right hV.1 positiveRealPart.le).trans
        (mul_le_mul_of_nonneg_left realPartLe positiveU.le)
    have intervalLower : U ≤ .log n := le_of_not_gt ‹¬ .log n < U›
    have exponentBound : .log n * (-4⁻¹ - z.re) ≤ E := by
      have shiftBound := mul_le_mul_of_nonneg_right shiftLe positiveRealPart.le
      have logBound := mul_le_mul_of_nonneg_right intervalLower
        (show 0 ≤ 4⁻¹ + z.re by positivity)
      nlinarith
    let nonprimePart (m : ℕ) : ℂ := ((if m.Prime then 0 else vonMangoldt m) : ℝ)
    have coefficientBound : ‖a n‖ ≤ ‖nonprimePart n‖ := by
      by_cases residue : (n : ZMod q) = 1
      · have composite : ¬ n.Prime := fun prime ↦
          this ⟨n, prime, residue, intervalLower, le_of_not_gt tail⟩
        simp [a, residueClass, indicator, nonprimePart, residue, composite]
      · simp [a, residueClass, indicator, residue]
    have termBound := norm_term_le (1 + (-4⁻¹ : ℝ) : ℂ) coefficientBound
    have evaluation : (1 + (-4⁻¹ : ℝ) : ℂ) = 3 / 4 := by norm_num
    have comparison := (key n (-4⁻¹) exponentBound).trans
      (mul_le_mul_of_nonneg_left termBound (exp_pos E).le)
    rw [evaluation] at comparison
    exact comparison.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (exp_pos E).le)

end GRH
