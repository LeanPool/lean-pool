/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceZeroPath

/-! # Sublinear growth of Brownian chamber entrance paths -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The unit restriction under any positive-time entrance path law has finite
first sup-norm moment, by `brownianChamberEntranceWindow_unit_moment` and
the given window marginal (DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_unit_moment {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
          brownianChamberEntranceWindow n a q) :
    (∫⁻ X, ENNReal.ofReal ‖brownianChamberEntranceGlobalRestrict 1 1 (by norm_num) X‖
      ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))) < ⊤ := by
  -- Transfer the compact moment along the actual window marginal.
  change (∫⁻ X, ((fun Y => ENNReal.ofReal ‖Y‖) ∘
    brownianChamberEntranceGlobalRestrict (n := n) 1 1 (by norm_num)) X ∂(P : Measure (Fin n → C({t
      : ℝ≥0 // 0 < t}, ℝ)))) < ⊤
  rw [lintegral_comp measurable_norm.ennreal_ofReal
    (measurable_brownianChamberEntranceGlobalRestrict 1 1 (by norm_num)), hP]
  exact brownianChamberEntranceWindow_unit_moment n

/-- The spatial scales in `brownianChamberEntranceWindow_map_scale` produce
the dyadic time scales of the large-time windows. -/
theorem brownianChamberEntrance_sqrt_two_pow_sq (k : ℕ) :
    ((NNReal.sqrt 2) ^ k) ^ 2 = (2 : ℝ≥0) ^ k := by
  -- Interchange the two powers and square the positive square root.
  rw [← pow_mul, mul_comm k 2, pow_mul, NNReal.sq_sqrt]

/-- Markov's inequality bounds the dyadic window tail using
`brownianChamberEntranceWindow_scaled_tail`. -/
theorem brownianChamberEntranceWindow_large_dyadic_tail (n k : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    brownianChamberEntranceWindow n (((NNReal.sqrt 2) ^ k) ^ 2)
      (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
      {X | ENNReal.ofReal (ε * (2 : ℝ) ^ k) ≤ ENNReal.ofReal ‖X‖} ≤
      (ENNReal.ofReal ((NNReal.sqrt 2 : ℝ≥0) ^ k) *
        (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberEntranceWindow n 1 1)) /
          ENNReal.ofReal (ε * (2 : ℝ) ^ k) := by
  -- Substitute the square-root scale into the accepted scaled-window bound.
  have h := brownianChamberEntranceWindow_scaled_tail n ((NNReal.sqrt 2) ^ k)
    (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) (ε * (2 : ℝ) ^ k)
    (mul_pos hε (pow_pos (by norm_num) k))
  simpa only [NNReal.coe_pow] using h

/-- Dyadic window probabilities have a summable geometric majorant, using
`brownianChamberEntranceWindow_large_dyadic_tail`. -/
theorem brownianChamberEntranceWindow_large_dyadic_tail_summable (n : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    (∑' k : ℕ, brownianChamberEntranceWindow n (((NNReal.sqrt 2) ^ k) ^ 2)
      (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
      {X | ENNReal.ofReal (ε * (2 : ℝ) ^ k) ≤ ENNReal.ofReal ‖X‖}) < ⊤ := by
  let s : ℝ := NNReal.sqrt 2
  let M := ∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberEntranceWindow n 1 1
  have hs : 0 < s := by dsimp [s]; exact_mod_cast (NNReal.sqrt_pos.mpr (by norm_num : (0 : ℝ≥0) <
    2))
  have hs2 : s ^ 2 = 2 := by
    dsimp [s]
    exact_mod_cast (NNReal.sq_sqrt (2 : ℝ≥0))
  have hs1 : 1 < s := by nlinarith
  have hr : ‖1 / s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_lt_one hs).2 hs1
  have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / s) ^ k)) < ⊤ :=
    (summable_geometric_of_norm_lt_one hr).tsum_ofReal_lt_top
  have hM : M < ⊤ := brownianChamberEntranceWindow_unit_moment n
  have hC : M / ENNReal.ofReal ε < ⊤ :=
    ENNReal.div_lt_top hM.ne (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  -- Markov's bound simplifies to the reciprocal spatial scale.
  have hbound (k : ℕ) :
      brownianChamberEntranceWindow n (((NNReal.sqrt 2) ^ k) ^ 2)
        (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
        {X | ENNReal.ofReal (ε * (2 : ℝ) ^ k) ≤ ENNReal.ofReal ‖X‖} ≤
        ENNReal.ofReal ((1 / s) ^ k) * (M / ENNReal.ofReal ε) := by
    have h := brownianChamberEntranceWindow_large_dyadic_tail n k ε hε
    have heq : s ^ k / (ε * (2 : ℝ) ^ k) = (1 / s) ^ k / ε := by
      rw [← hs2, ← pow_mul, mul_comm 2 k, pow_mul, one_div_pow]
      field_simp
    have hp : 0 < ε * (2 : ℝ) ^ k := mul_pos hε (pow_pos (by norm_num) k)
    calc
      _ ≤ ENNReal.ofReal (s ^ k) * M / ENNReal.ofReal (ε * (2 : ℝ) ^ k) := by
        simpa only [s, M, NNReal.coe_pow] using h
      _ = ENNReal.ofReal (s ^ k / (ε * (2 : ℝ) ^ k)) * M := by
        rw [ENNReal.ofReal_div_of_pos hp]
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = ENNReal.ofReal ((1 / s) ^ k) * (M / ENNReal.ofReal ε) := by
        rw [heq, ENNReal.ofReal_div_of_pos hε]
        simp only [div_eq_mul_inv]
        ac_rfl
  -- Sum the geometric bound and use finiteness of the unit moment.
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / s) ^ k) * (M / ENNReal.ofReal ε) :=
      tsum_le_tsum hbound
    _ = (∑' k : ℕ, ENNReal.ofReal ((1 / s) ^ k)) * (M / ENNReal.ofReal ε) :=
      ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hgeom hC

/-- Under the actual entrance law the large dyadic window bound fails only
finitely often, by `ae_finite_setOfPred_mem` and the exact window marginals. -/
theorem brownianChamberEntranceContinuousLaw_large_dyadic_tail_finite {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      {k : ℕ | ENNReal.ofReal (ε * (2 : ℝ) ^ k) ≤ ENNReal.ofReal
        ‖brownianChamberEntranceGlobalRestrict (((NNReal.sqrt 2) ^ k) ^ 2)
          (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
          (pow_pos (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) 2) X‖}.Finite := by
  let μ : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) := P
  let E := fun k : ℕ => {X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) |
    ENNReal.ofReal (ε * (2 : ℝ) ^ k) ≤ ENNReal.ofReal
      ‖brownianChamberEntranceGlobalRestrict (((NNReal.sqrt 2) ^ k) ^ 2)
        (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
        (pow_pos (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) 2) X‖}
  -- Transfer each measurable tail event through the given marginal law.
  have heq (k : ℕ) : μ (E k) =
      brownianChamberEntranceWindow n (((NNReal.sqrt 2) ^ k) ^ 2)
        (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
        {X | ENNReal.ofReal (ε * (2 : ℝ) ^ k) ≤ ENNReal.ofReal ‖X‖} := by
    have hm : MeasurableSet {X : Fin n → C(Set.Icc (0 : ℝ)
        (((((NNReal.sqrt 2) ^ k) ^ 2 * 1 : ℝ≥0) : ℝ)), ℝ) |
        ENNReal.ofReal (ε * (2 : ℝ) ^ k) ≤ ENNReal.ofReal ‖X‖} :=
      measurableSet_le measurable_const measurable_norm.ennreal_ofReal
    rw [← hP _ _ (pow_pos (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) 2),
      Measure.map_apply (measurable_brownianChamberEntranceGlobalRestrict _ _ _) hm]
    rfl
  -- First Borel–Cantelli applies to the summable marginal probabilities.
  have hsum : (∑' k, μ (E k)) ≠ ⊤ := by
    simp_rw [heq]
    exact (brownianChamberEntranceWindow_large_dyadic_tail_summable n ε hε).ne
  exact ae_finite_setOfPred_mem hsum

/-- The entrance rows grow sublinearly at large times on one common event,
using `brownianChamberEntranceContinuousLaw_large_dyadic_tail_finite`
and the dyadic cover (DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_sublinear {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q) :
    ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ t : {t : ℝ≥0 // 0 < t},
        T ≤ t.val → ‖fun i => X i t‖ / (t.val : ℝ) < ε := by
  -- Intersect the Borel–Cantelli events over reciprocal thresholds.
  have hae : ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      ∀ m : ℕ, {k : ℕ | ENNReal.ofReal ((1 / (m + 1 : ℝ)) * (2 : ℝ) ^ k) ≤
        ENNReal.ofReal ‖brownianChamberEntranceGlobalRestrict (((NNReal.sqrt 2) ^ k) ^ 2)
          (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
          (pow_pos (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) 2) X‖}.Finite := by
    apply ae_all_iff.2
    intro m
    exact brownianChamberEntranceContinuousLaw_large_dyadic_tail_finite P hP _ (by positivity)
  filter_upwards [hae] with X hX
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := (hX m).bddAbove
  refine ⟨(2 : ℝ≥0) ^ (N + 1), ?_⟩
  intro t ht
  have ht1 : 1 ≤ t.val := (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)).trans ht
  obtain ⟨k, hklo, hkhi'⟩ := exists_nat_pow_near ht1 (show (1 : ℝ≥0) < 2 by norm_num)
  have hkhi : t.val ≤ (2 : ℝ≥0) ^ k + 2 ^ k := by
    have heq : (2 : ℝ≥0) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    exact hkhi'.le.trans_eq heq
  -- The bracketing index is beyond the finitely many exceptional indices.
  have hNk : N < k := by
    by_contra h
    have hpow : (2 : ℝ≥0) ^ (k + 1) ≤ 2 ^ (N + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge ht) (hkhi'.trans_le hpow)
  have hgood : ‖brownianChamberEntranceGlobalRestrict (((NNReal.sqrt 2) ^ k) ^ 2)
      (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
      (pow_pos (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) 2) X‖ <
      (1 / (m + 1 : ℝ)) * (2 : ℝ) ^ k := by
    by_contra h
    have hmem : k ∈ {k : ℕ | ENNReal.ofReal ((1 / (m + 1 : ℝ)) * (2 : ℝ) ^ k) ≤
        ENNReal.ofReal ‖brownianChamberEntranceGlobalRestrict (((NNReal.sqrt 2) ^ k) ^ 2)
          (((NNReal.sqrt 2) ^ k) ^ 2 * 1)
          (pow_pos (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) 2) X‖} :=
      ENNReal.ofReal_le_ofReal (le_of_not_gt h)
    exact (not_le_of_gt hNk) (hN hmem)
  -- Evaluate all rows in the corresponding compact window.
  let a := ((NNReal.sqrt 2) ^ k) ^ 2
  have ha : 0 < a := pow_pos (pow_pos (NNReal.sqrt_pos.mpr (by norm_num)) k) 2
  have hta : a ≤ t.val := by simpa only [a, brownianChamberEntrance_sqrt_two_pow_sq] using hklo
  have htb : t.val ≤ a + a := by simpa only [a, brownianChamberEntrance_sqrt_two_pow_sq] using hkhi
  let u : Set.Icc (0 : ℝ) (((a * 1 : ℝ≥0) : ℝ)) :=
    ⟨(t.val : ℝ) - a, sub_nonneg.mpr (by exact_mod_cast hta), by
      simp only [mul_one]
      have htbR : (t.val : ℝ) ≤ (a : ℝ) + a := by exact_mod_cast htb
      linarith only [htbR]⟩
  have heval (i : Fin n) : brownianChamberEntranceGlobalRestrict a (a * 1) ha X i u = X i t := by
    change X i _ = X i t
    congr 1
    apply Subtype.ext
    apply NNReal.eq
    exact add_sub_cancel _ _
  have hvec : ‖fun i => X i t‖ ≤ ‖brownianChamberEntranceGlobalRestrict a (a * 1) ha X‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    rw [← heval i]
    exact (ContinuousMap.norm_coe_le_norm _ u).trans (norm_le_pi_norm _ i)
  have htime : (0 : ℝ) < t.val := by exact_mod_cast t.property
  have hpow : (2 : ℝ) ^ k ≤ t.val := by exact_mod_cast hklo
  apply (div_lt_iff₀ htime).2
  have hgood' : ‖brownianChamberEntranceGlobalRestrict a (a * 1) ha X‖ <
      (1 / (m + 1 : ℝ)) * (2 : ℝ) ^ k := hgood
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (1 / (m + 1 : ℝ)) by positivity)
  have hmul' := mul_lt_mul_of_pos_right hm htime
  linarith only [hvec, hgood', hmul, hmul']

/-- The norm of the entrance vector divided by time tends to zero at infinity,
by `brownianChamberEntranceContinuousLaw_sublinear` (DOV SS:brownian). -/
theorem brownianChamberEntranceContinuousLaw_sublinear_tendsto {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q) :
    ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      Filter.Tendsto (fun t : {t : ℝ≥0 // 0 < t} => ‖fun i => X i t‖ / (t.val : ℝ))
        Filter.atTop (nhds 0) := by
  -- Convert the uniform epsilon bounds to the metric filter criterion.
  filter_upwards [brownianChamberEntranceContinuousLaw_sublinear P hP] with X hX
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨T, hT⟩ := hX ε hε
  refine ⟨⟨T + 1, by positivity⟩, ?_⟩
  intro t ht
  have htT : T ≤ t.val := (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1)).trans ht
  have hn : 0 ≤ ‖fun i => X i t‖ / (t.val : ℝ) := div_nonneg (norm_nonneg _) t.val.val_nonneg
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hn] using hT t htT

end PathLaws
