/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntrancePositiveTimePath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceUnitMoment

/-! # Brownian chamber entrance paths at zero -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Restrict nonnegative-time continuous rows to strictly positive times, as in
`existsUnique_brownianChamberEntranceContinuousLaw`. -/
def brownianChamberEntrancePositiveRestrict {n : ℕ}
    (X : Fin n → C(ℝ≥0, ℝ)) : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) :=
  fun i => (X i).comp ⟨Subtype.val, continuous_subtypeVal⟩

/-- Positive-time restriction is measurable by coordinate evaluation, as in
`brownianChamberEntranceCoverContinuousLaw_unique`. -/
theorem measurable_brownianChamberEntrancePositiveRestrict (n : ℕ) :
    Measurable (brownianChamberEntrancePositiveRestrict (n := n)) := by
  -- Each positive-time evaluation is an evaluation of the original row.
  let : LocallyCompactSpace {t : ℝ≥0 // 0 < t} := isOpen_Ioi.locallyCompactSpace
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply i)

/-- A lift of the positive-time entrance law inherits its simultaneous strict
ordering, by `brownianChamberEntranceContinuousLaw_ordered` (DOV SS:brownian). -/
theorem brownianChamberEntranceZeroPath_ordered {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (Q : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hQ : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (Q : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
          brownianChamberEntranceWindow n a q)
    (hP : (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
      brownianChamberEntrancePositiveRestrict = (Q : Measure _)) :
    ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))),
      ∀ t : {t : ℝ≥0 // 0 < t}, StrictMono (fun i => X i t.val) := by
  -- Pull the positive-time almost-sure statement back through restriction.
  have h := brownianChamberEntranceContinuousLaw_ordered Q hQ
  rw [← hP] at h
  exact ae_of_ae_map (measurable_brownianChamberEntrancePositiveRestrict n).aemeasurable h

/-- The relative entrance window scales from start time one, by
`brownianChamberEntranceMeasure_sq_scale` and
`brownianChamberDoobPathLaw_map_scale`. -/
theorem brownianChamberEntranceWindow_map_scale (n : ℕ) (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) :
    (brownianChamberEntranceWindow n 1 T).map (brownianChamberCompactScale a ha T) =
      brownianChamberEntranceWindow n (a ^ 2) (a ^ 2 * T) := by
  let f := brownianChamberScale (n := n) a ha
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_subtypeVal).const_mul _
  have hm : (brownianChamberEntranceMeasure n 1).map f =
      brownianChamberEntranceMeasure n (a ^ 2) :=
    brownianChamberEntranceMeasure_sq_scale n a ha
  -- Scale each conditional path law inside the entrance mixture.
  rw [brownianChamberEntranceWindow, Measure.map_comp _ _
    (measurable_brownianChamberCompactScale a ha T), brownianChamberEntranceWindow, ← hm]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) hf]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply _ (measurable_brownianChamberCompactScale a ha T),
    brownianChamberDoobPathKernel_apply, brownianChamberDoobPathKernel_apply,
    brownianChamberDoobPathLaw_map_scale]

/-- Compact parabolic scaling multiplies the row-product supremum norm by the
positive spatial scale, by `brownianChamberCompactScale_apply`. -/
theorem brownianChamberCompactScale_norm {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖brownianChamberCompactScale a ha T X‖ = (a : ℝ) * ‖X‖ := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hp : 0 < (a : ℝ) ^ 2 := pow_pos haR _
  let Y := brownianChamberCompactScale a ha T X
  -- Every scaled evaluation is bounded by the original row-product norm.
  have hle : ‖Y‖ ≤ (a : ℝ) * ‖X‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg haR.le (norm_nonneg X))).2
    intro i
    apply (ContinuousMap.norm_le _ (mul_nonneg haR.le (norm_nonneg X))).2
    intro u
    rw [brownianChamberCompactScale_apply, norm_mul, Real.norm_eq_abs, abs_of_pos haR]
    gcongr
    exact (ContinuousMap.norm_coe_le_norm (X i) _).trans (norm_le_pi_norm X i)
  -- Each original time is reached by multiplying it by the squared scale.
  have hback : ‖X‖ ≤ ‖Y‖ / (a : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg Y) haR.le)).2
    intro i
    apply (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg Y) haR.le)).2
    intro u
    let v : Set.Icc (0 : ℝ) (((a ^ 2 * T : ℝ≥0) : ℝ)) :=
      ⟨(a : ℝ) ^ 2 * u.val, mul_nonneg hp.le u.property.1, by
        simpa only [NNReal.coe_mul,
            NNReal.coe_pow] using mul_le_mul_of_nonneg_left u.property.2 hp.le⟩
    have hv : Y i v = (a : ℝ) * X i u := by
      change brownianChamberCompactScale a ha T X i v = _
      rw [brownianChamberCompactScale_apply]
      congr 1
      apply congrArg (X i)
      apply Subtype.ext
      dsimp [v]
      exact mul_div_cancel_left₀ u.val (ne_of_gt hp)
    have hb := (ContinuousMap.norm_coe_le_norm (Y i) v).trans (norm_le_pi_norm Y i)
    rw [hv, norm_mul, Real.norm_eq_abs, abs_of_pos haR] at hb
    exact (le_div_iff₀ haR).2 (by simpa only [mul_comm] using hb)
  exact le_antisymm hle ((le_div_iff₀ haR).1 hback |> fun h => by simpa only [mul_comm] using h)

/-- The literal reference entrance window has finite first supremum moment,
by `brownianChamberEntrance_unit_moment` and
`brownianChamberDoobPathKernel_apply`. -/
theorem brownianChamberEntranceWindow_unit_moment (n : ℕ) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberEntranceWindow n 1 1) < ⊤ := by
  -- Expand the mixture into the accepted iterated moment.
  rw [brownianChamberEntranceWindow,
    Measure.lintegral_bind (Kernel.aemeasurable _) measurable_norm.ennreal_ofReal.aemeasurable]
  simp_rw [brownianChamberDoobPathKernel_apply]
  exact brownianChamberEntrance_unit_moment

/-- The first moment on the scaled literal window is the spatial scale times
the reference moment, using `brownianChamberEntranceMeasure_sq_scale` and
`brownianChamberCompactScale_norm` for DOV `SS:brownian`. -/
theorem brownianChamberEntranceWindow_scaled_moment (n : ℕ) (a : ℝ≥0) (ha : 0 < a) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberEntranceWindow n (a ^ 2) (a ^ 2 * 1)) =
      ENNReal.ofReal a *
        (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberEntranceWindow n 1 1) := by
  -- Transfer the moment through the literal window pushforward.
  rw [← brownianChamberEntranceWindow_map_scale n a ha 1,
    lintegral_map measurable_norm.ennreal_ofReal
      (measurable_brownianChamberCompactScale a ha 1)]
  simp_rw [brownianChamberCompactScale_norm]
  rw [← lintegral_const_mul _ measurable_norm.ennreal_ofReal]
  apply lintegral_congr
  intro X
  exact ENNReal.ofReal_mul a.val_nonneg

/-- Markov’s inequality `meas_ge_le_lintegral_div` bounds the literal
scaled-window supremum tail by the reference first moment. -/
theorem brownianChamberEntranceWindow_scaled_tail (n : ℕ) (a : ℝ≥0) (ha : 0 < a)
    (ε : ℝ) (hε : 0 < ε) :
    brownianChamberEntranceWindow n (a ^ 2) (a ^ 2 * 1)
      {X | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖X‖} ≤
      (ENNReal.ofReal a *
        (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberEntranceWindow n 1 1)) /
          ENNReal.ofReal ε := by
  -- Apply Markov to the nonnegative measurable supremum and substitute its moment.
  have h := meas_ge_le_lintegral_div
    (μ := brownianChamberEntranceWindow n (a ^ 2) (a ^ 2 * 1))
    measurable_norm.ennreal_ofReal.aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hε)) ENNReal.ofReal_ne_top
  rw [brownianChamberEntranceWindow_scaled_moment n a ha] at h
  exact h

/-- The sum of literal window tail probabilities is finite for geometric
spatial scales, using the accepted `brownianChamberEntrance_unit_moment`. -/
theorem brownianChamberEntranceWindow_geometric_tail_summable (n : ℕ)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r < 1) (ε : ℝ) (hε : 0 < ε) :
    (∑' k : ℕ, brownianChamberEntranceWindow n ((r ^ k) ^ 2) ((r ^ k) ^ 2 * 1)
      {X | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖X‖}) < ⊤ := by
  let M := ∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberEntranceWindow n 1 1
  let C := M / ENNReal.ofReal ε
  have hM : M < ⊤ := brownianChamberEntranceWindow_unit_moment n
  have hC : C < ⊤ := by
    dsimp [C]
    exact ENNReal.div_lt_top hM.ne (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  -- A geometric sequence of real scales has a finite nonnegative sum.
  have hrR : (0 : ℝ) ≤ r := r.val_nonneg
  have hr1R : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hs : Summable (fun k : ℕ => (r : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs, abs_of_nonneg hrR] using
      hr1R)
  have hgeom : (∑' k : ℕ, ENNReal.ofReal ((r : ℝ) ^ k)) < ⊤ := hs.tsum_ofReal_lt_top
  -- Sum the individual Markov bounds and factor out their finite constant.
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((r : ℝ) ^ k) * C := by
      apply tsum_le_tsum
      intro k
      have h := brownianChamberEntranceWindow_scaled_tail n (r ^ k) (pow_pos hr k) ε hε
      simpa only [NNReal.coe_pow, C, M, div_eq_mul_inv, mul_assoc] using h
    _ = (∑' k : ℕ, ENNReal.ofReal ((r : ℝ) ^ k)) * C := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hgeom hC

/-- Under the positive-time entrance law, only finitely many geometric windows
exceed any fixed threshold, by `ae_finite_setOfPred_mem`. -/
theorem brownianChamberEntranceContinuousLaw_geometric_tail_finite {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      {k : ℕ | ENNReal.ofReal ε ≤ ENNReal.ofReal
        ‖brownianChamberEntranceGlobalRestrict ((r ^ k) ^ 2) ((r ^ k) ^ 2 * 1)
          (pow_pos (pow_pos hr k) 2) X‖}.Finite := by
  let μ : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) := P
  let E := fun k : ℕ => {X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) |
    ENNReal.ofReal ε ≤ ENNReal.ofReal
      ‖brownianChamberEntranceGlobalRestrict ((r ^ k) ^ 2) ((r ^ k) ^ 2 * 1)
        (pow_pos (pow_pos hr k) 2) X‖}
  -- Each bad event has exactly the corresponding literal window probability.
  have heq (k : ℕ) : μ (E k) =
      brownianChamberEntranceWindow n ((r ^ k) ^ 2) ((r ^ k) ^ 2 * 1)
        {X | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖X‖} := by
    have hs : MeasurableSet {X : Fin n → C(Set.Icc (0 : ℝ)
        ((((r ^ k) ^ 2 * 1 : ℝ≥0) : ℝ)), ℝ) |
        ENNReal.ofReal ε ≤ ENNReal.ofReal ‖X‖} :=
      measurableSet_le measurable_const measurable_norm.ennreal_ofReal
    rw [← hP _ _ (pow_pos (pow_pos hr k) 2),
      Measure.map_apply (measurable_brownianChamberEntranceGlobalRestrict _ _ _) hs]
    rfl
  -- The first Borel–Cantelli lemma needs no independence.
  have hsum : (∑' k, μ (E k)) ≠ ⊤ := by
    simp_rw [heq]
    exact (brownianChamberEntranceWindow_geometric_tail_summable n r hr hr1 ε hε).ne
  exact ae_finite_setOfPred_mem hsum

/-- The reciprocal thresholds satisfy the geometric-window Borel–Cantelli
conclusion simultaneously by `ae_all_iff`. -/
theorem brownianChamberEntranceContinuousLaw_geometric_reciprocal_finite {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r < 1) :
    ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      ∀ m : ℕ, {k : ℕ | ENNReal.ofReal (1 / (m + 1 : ℝ)) ≤ ENNReal.ofReal
        ‖brownianChamberEntranceGlobalRestrict ((r ^ k) ^ 2) ((r ^ k) ^ 2 * 1)
          (pow_pos (pow_pos hr k) 2) X‖}.Finite := by
  -- Intersect the almost-sure statements over the countable threshold sequence.
  apply ae_all_iff.2
  intro m
  exact brownianChamberEntranceContinuousLaw_geometric_tail_finite P hP r hr hr1 _ (by positivity)

/-- The literal dyadic windows cover `(0,1]` by
`exists_nat_pow_near_of_lt_one`, for the DOV `SS:brownian` entrance. -/
theorem brownianChamberEntrance_dyadic_cover (t : ℝ≥0) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 / 2 : ℝ≥0) ^ k ≤ t ∧
      t ≤ (1 / 2 : ℝ≥0) ^ k + (1 / 2 : ℝ≥0) ^ k := by
  -- Consecutive powers of one half bracket each positive time at most one.
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one ht ht1
    (show (0 : ℝ≥0) < 1 / 2 by norm_num) (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  refine ⟨j + 1, by omega, hj.le, ?_⟩
  have heq : (1 / 2 : ℝ≥0) ^ (j + 1) + (1 / 2 : ℝ≥0) ^ (j + 1) =
      (1 / 2 : ℝ≥0) ^ j := by rw [pow_succ]; ring
  rwa [heq]


/-- The DOV `SS:brownian` entrance paths tend to zero uniformly over rows,
using the window laws of `existsUnique_brownianChamberEntranceContinuousLaw`. -/
theorem brownianChamberEntranceContinuousLaw_zero_limit {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q) :
    ∀ᵐ X ∂(P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))),
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ t : {t : ℝ≥0 // 0 < t}, t.val < δ → ∀ i, ‖X i t‖ < ε := by
  let r : ℝ≥0 := 1 / NNReal.sqrt 2
  have hr_eq : r = NNReal.sqrt (1 / 2) := by
    rw [NNReal.sqrt_div, NNReal.sqrt_one]
  have hr : 0 < r := by
    rw [hr_eq]
    exact NNReal.sqrt_pos.mpr (by norm_num)
  have hr1 : r < 1 := by
    rw [hr_eq]
    rw [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]
    norm_num
  have hrpow (k : ℕ) : (r ^ k) ^ 2 = (1 / 2 : ℝ≥0) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, hr_eq, NNReal.sq_sqrt]
  -- Borel–Cantelli gives a common full-measure set for reciprocal thresholds.
  filter_upwards [brownianChamberEntranceContinuousLaw_geometric_reciprocal_finite
    P hP r hr hr1] with X hX
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := (hX m).bddAbove
  refine ⟨(1 / 2) ^ (N + 1), by positivity, ?_⟩
  intro t ht i
  have ht1 : t.val ≤ 1 := ht.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨k, _, hklo, hkhi⟩ := brownianChamberEntrance_dyadic_cover t.val t.property ht1
  -- A time below the chosen cutoff lies beyond all exceptional windows.
  have hNk : N < k := by
    by_contra h
    have hle := pow_le_pow_of_le_one (show (0 : ℝ≥0) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) (show k ≤ N + 1 by omega)
    exact (not_lt_of_ge (hle.trans hklo)) ht
  have hgood : ‖brownianChamberEntranceGlobalRestrict ((r ^ k) ^ 2) ((r ^ k) ^ 2 * 1)
      (pow_pos (pow_pos hr k) 2) X‖ < 1 / (m + 1 : ℝ) := by
    by_contra h
    have hmem : k ∈ {k : ℕ | ENNReal.ofReal (1 / (m + 1 : ℝ)) ≤ ENNReal.ofReal
        ‖brownianChamberEntranceGlobalRestrict ((r ^ k) ^ 2) ((r ^ k) ^ 2 * 1)
          (pow_pos (pow_pos hr k) 2) X‖} :=
      ENNReal.ofReal_le_ofReal (le_of_not_gt h)
    exact (not_le_of_gt hNk) (hN hmem)
  -- Evaluate the literal window at the translated time and use its sup norm.
  let a := (r ^ k) ^ 2
  have hta : a ≤ t.val := by simpa only [a, hrpow] using hklo
  have htb : t.val ≤ a + a := by simpa only [a, hrpow] using hkhi
  let u : Set.Icc (0 : ℝ) (((a * 1 : ℝ≥0) : ℝ)) :=
    ⟨(t.val : ℝ) - a, sub_nonneg.mpr (by exact_mod_cast hta), by
      simp only [mul_one]
      have htbR : (t.val : ℝ) ≤ (a : ℝ) + a := by exact_mod_cast htb
      linarith only [htbR]⟩
  have heval : brownianChamberEntranceGlobalRestrict a (a * 1)
      (pow_pos (pow_pos hr k) 2) X i u = X i t := by
    change X i _ = X i t
    congr 1
    apply Subtype.ext
    apply NNReal.eq
    exact add_sub_cancel _ _
  have hbound := (ContinuousMap.norm_coe_le_norm
    (brownianChamberEntranceGlobalRestrict a (a * 1)
      (pow_pos (pow_pos hr k) 2) X i) u).trans
      (norm_le_pi_norm (brownianChamberEntranceGlobalRestrict a (a * 1)
        (pow_pos (pow_pos hr k) 2) X) i)
  rw [heval] at hbound
  exact hbound.trans_lt (hgood.trans hm)

private theorem brownianChamberEntrance_extend_zero {n : ℕ} (X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))
    (hX : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ t : {t : ℝ≥0 // 0 < t}, t.val < δ → ∀ i, ‖X i t‖ < ε) :
    ∃ Y : Fin n → C(ℝ≥0, ℝ), (∀ i, Y i 0 = 0) ∧
      brownianChamberEntrancePositiveRestrict Y = X := by
  classical
  -- Extend each row by the prescribed zero value.
  let f (i : Fin n) (t : ℝ≥0) : ℝ := if h : 0 < t then X i ⟨t, h⟩ else 0
  have hf (i : Fin n) : Continuous (f i) := by
    -- Away from zero the extension is the original continuous row.
    have hpos : ContinuousOn (f i) (Set.Ioi 0) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun t : {t : ℝ≥0 // 0 < t} => f i t.val)
      have heq : (fun t : {t : ℝ≥0 // 0 < t} => f i t.val) = X i := by
        funext t
        exact dite_eq_left t.property
      rw [heq]
      exact (X i).continuous
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : 0 < t
    · exact hpos.continuousAt (isOpen_Ioi.mem_nhds ht)
    -- At zero, the uniform limit supplies the epsilon-delta continuity bound.
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) (show 0 ≤ t from bot_le)
      subst t
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hX ε hε
      refine ⟨δ, by exact_mod_cast hδ, ?_⟩
      intro u hu
      have hf0 : f i 0 = 0 := dite_eq_right (lt_irrefl 0)
      have huδ : u < δ := by
        exact_mod_cast (show (u : ℝ) < δ from by
          simpa [NNReal.dist_eq, abs_of_nonneg u.val_nonneg] using hu)
      by_cases hu0 : 0 < u
      · simpa only [hf0, f, dite_eq_left hu0, dist_zero_right, Real.norm_eq_abs]
          using hbound ⟨u, hu0⟩ huδ i
      · simpa only [hf0, f, dite_eq_right hu0, dist_self] using hε
  -- The constructed rows have the required zero evaluation and restriction.
  refine ⟨fun i => ⟨f i, hf i⟩, ?_, ?_⟩
  · intro i
    exact dite_eq_right (lt_irrefl 0)
  · funext i
    apply ContinuousMap.ext
    intro t
    exact dite_eq_left t.property

/-- Extend the actual positive-time entrance law with value zero, using
`brownianChamberEntranceContinuousLaw_zero_limit` (DOV SS:brownian). -/
theorem exists_brownianChamberEntranceZeroPathLift {n : ℕ}
    (Q : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hQ : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (Q : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q) :
    ∃ P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)),
      (∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = 0) ∧
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict =
        (Q : Measure _) := by
  classical
  -- Choose a Borel full-measure subset of paths tending to zero.
  let μ : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) := Q
  obtain ⟨B, hBsub, hBm, hBnull⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (brownianChamberEntranceContinuousLaw_zero_limit Q hQ))
  let S := Bᶜ
  have hS : MeasurableSet S := hBm.compl
  have hSae : ∀ᵐ X ∂μ, X ∈ S := by
    apply ae_iff.mpr
    simpa only [S, μ, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hBnull
  have hSX (X : S) : ∃ Y : Fin n → C(ℝ≥0, ℝ),
      (∀ i, Y i 0 = 0) ∧ brownianChamberEntrancePositiveRestrict Y = X.val := by
    apply brownianChamberEntrance_extend_zero
    by_contra h
    exact X.property (hBsub h)
  choose E hE0 hER using hSX
  -- Coordinate evaluations make the extension on this Borel subset measurable.
  have hEm : Measurable E := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    by_cases ht : 0 < t
    · have heval : (fun X => E X i t) = (fun X : S => X.val i ⟨t, ht⟩) := by
        funext X
        exact congrArg (fun Y => Y i ⟨t, ht⟩) (hER X)
      rw [heval]
      exact (ContinuousMap.measurable_eval _).comp
        ((measurable_pi_apply i).comp measurable_subtypeVal)
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
      subst t
      have heval : (fun X => E X i 0) = (fun _ => 0) := funext (fun X => hE0 X i)
      rw [heval]
      exact measurable_const
  let F (X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) :=
    if h : X ∈ S then E ⟨X, h⟩ else 0
  have hFm : Measurable F := hEm.dite measurable_const hS
  let P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)) := ⟨μ.map F, inferInstance⟩
  refine ⟨P, ?_, ?_⟩
  · -- Every selected extension starts at zero; the null complement uses the zero path.
    have hzero : MeasurableSet {Y : Fin n → C(ℝ≥0, ℝ) | ∀ i, Y i 0 = 0} := by
      have hset : {Y : Fin n → C(ℝ≥0, ℝ) | ∀ i, Y i 0 = 0} =
          ⋂ i : Fin n, {Y : Fin n → C(ℝ≥0, ℝ) | Y i 0 = 0} := by ext Y; simp
      rw [hset]
      apply MeasurableSet.iInter
      intro i
      exact measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i))
        measurable_const
    apply (ae_map_iff hFm.aemeasurable hzero).2
    filter_upwards [] with X
    dsimp [F]
    split_ifs with h
    · exact hE0 ⟨X, h⟩
    · intro i
      rfl
  · -- Positive-time restriction agrees with the original path on the full-measure set.
    change (μ.map F).map brownianChamberEntrancePositiveRestrict = μ
    rw [Measure.map_map (measurable_brownianChamberEntrancePositiveRestrict n) hFm]
    have heq : brownianChamberEntrancePositiveRestrict ∘ F =ᵐ[μ] id := by
      filter_upwards [hSae] with X hX
      change brownianChamberEntrancePositiveRestrict (F X) = X
      dsimp only [F]
      rw [dite_eq_left hX]
      exact hER ⟨X, hX⟩
    rw [Measure.map_congr heq, Measure.map_id]


/-- Finite positive-time evaluations determine the nonnegative-time path law,
by `eq_of_finset_eval_map_eq_on_dense` (DOV SS:brownian). -/
theorem brownianChamberEntranceZeroPathLaw_unique {n : ℕ} (P Q : ProbabilityMeasure (Fin n → C(ℝ≥0,
  ℝ)))
    (h : (P : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict =
      (Q : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict) : P = Q := by
  classical
  let transpose := ContinuousMap.piEquiv ℝ≥0 (fun _ : Fin n => ℝ)
  let pack : (Fin n → C(ℝ≥0, ℝ)) → C(ℝ≥0, Fin n → ℝ) := transpose
  let unpack : C(ℝ≥0, Fin n → ℝ) → (Fin n → C(ℝ≥0, ℝ)) := transpose.symm
  have hp : Measurable pack := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hu : Measurable unpack := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  -- Finite positive-time evaluations agree by the restriction law.
  have hpack : (P : Measure _).map pack = (Q : Measure _).map pack := by
    have hd : Dense (Set.Ioi (0 : ℝ≥0)) := by
      rw [dense_iff_closure_eq, closure_Ioi]
      exact Set.eq_univ_of_forall (fun t => show 0 ≤ t from bot_le)
    apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.Ioi (0 : ℝ≥0)) hd
    intro F
    let e := fun X : Fin n → C({t : ℝ≥0 // 0 < t}, ℝ) =>
      fun u : F => fun i => X i u.val
    have he : Measurable e := Measurable.of_eval fun u => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    have hl := congrArg (Measure.map e) h
    rw [Measure.map_map he (measurable_brownianChamberEntrancePositiveRestrict n),
      Measure.map_map he (measurable_brownianChamberEntrancePositiveRestrict n)] at hl
    have heval : Measurable (fun f : C(ℝ≥0, Fin n → ℝ) => fun u : F => f u.val.val) :=
      Measurable.of_eval fun u => ContinuousMap.measurable_eval u.val.val
    rw [Measure.map_map heval hp, Measure.map_map heval hp]
    exact hl
  -- Transposition has a measurable left inverse, recovering the original measures.
  apply ProbabilityMeasure.toMeasure_injective
  have hm := congrArg (Measure.map unpack) hpack
  rw [Measure.map_map hu hp, Measure.map_map hu hp] at hm
  have hid : unpack ∘ pack = id := by
    funext X
    exact transpose.symm_apply_apply X
  simpa only [hid, Measure.map_id] using hm

/-- Every positive entrance window, including point windows, is inherited from
`brownianChamberEntranceGlobalRestrict` and the actual positive-time law. -/
theorem brownianChamberEntranceZeroPathLaw_window {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (Q : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hQ : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (Q : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q)
    (hP : (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
      brownianChamberEntrancePositiveRestrict = (Q : Measure _))
    (a q : ℝ≥0) (ha : 0 < a) :
    (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (brownianChamberEntranceGlobalRestrict a q ha ∘
        brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q := by
  -- Compose the two exact restriction pushforwards.
  rw [← Measure.map_map (measurable_brownianChamberEntranceGlobalRestrict a q ha)
    (measurable_brownianChamberEntrancePositiveRestrict n), hP, hQ]

/-- The continuous coalesced Doob entrance at zero exists uniquely, with every
positive window law, by `existsUnique_brownianChamberEntranceContinuousLaw`
and `exists_brownianChamberEntranceZeroPathLift` (DOV SS:brownian). -/
theorem existsUnique_brownianChamberEntranceZeroPathLaw (n : ℕ) :
    ∃! P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)),
      (∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = 0) ∧
      ∀ (a q : ℝ≥0) (ha : 0 < a),
        (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
          (brownianChamberEntranceGlobalRestrict a q ha ∘
            brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q := by
  -- Lift the accepted positive-time law; the construction also covers rank zero.
  obtain ⟨Q, hQ, _⟩ := existsUnique_brownianChamberEntranceContinuousLaw n
  obtain ⟨P, hP0, hPQ⟩ := exists_brownianChamberEntranceZeroPathLift Q hQ
  refine ⟨P, ⟨hP0, fun a q ha => brownianChamberEntranceZeroPathLaw_window P Q hQ hPQ a q ha⟩, ?_⟩
  intro P' hP'
  -- The window laws identify the positive-time restriction with the actual law.
  let R : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)) :=
    ⟨(P' : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict, inferInstance⟩
  have hR : R = Q := by
    apply brownianChamberEntranceContinuousLaw_unique
    intro a q ha
    change ((P' : Measure (Fin n → C(ℝ≥0, ℝ))).map brownianChamberEntrancePositiveRestrict).map
      (brownianChamberEntranceGlobalRestrict a q ha) = _
    rw [Measure.map_map (measurable_brownianChamberEntranceGlobalRestrict a q ha)
      (measurable_brownianChamberEntrancePositiveRestrict n), hP'.2, hQ]
  -- Finite evaluations on the dense positive-time set identify the full path law.
  apply brownianChamberEntranceZeroPathLaw_unique
  exact (congrArg ProbabilityMeasure.toMeasure hR).trans hPQ.symm

end PathLaws
