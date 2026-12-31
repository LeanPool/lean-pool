/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberLongSurvivalLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntranceTV

/-! # Scaling and long survival of spaced Brownian chamber paths -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace PathLaws

/-- The strict survival mass scales with the compact Brownian row law, by
`brownianChamberPathsKernel_map_scale` and `brownianChamberCompactScale_survival_iff`. -/
theorem brownianChamberKernel_mass_scale {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (x : Fin n → ℝ) :
    brownianChamberKernel n (a ^ 2 * T) (fun i => (a : ℝ) * x i) Set.univ =
      brownianChamberKernel n T x Set.univ := by
  -- Endpoint evaluation preserves the mass of each killed compact path law.
  have hm (t : ℝ≥0) (y : Fin n → ℝ) :
      brownianChamberKernel n t y Set.univ =
        brownianChamberPathsKernel n t y (brownianChamberSurvival t) := by
    rw [brownianChamberKernel_apply, ← brownianChamberPathsKernel_apply]
    have he : Measurable (brownianChamberEndpoint (n := n) t) :=
      Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    rw [Measure.map_apply he MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hm, hm, ← brownianChamberPathsKernel_map_scale a ha T x,
    Measure.map_apply (measurable_brownianChamberCompactScale a ha T)
      (show MeasurableSet (brownianChamberSurvival (n := n) (a ^ 2 * T)) from
        measurableSet_ordered_paths)]
  -- Strict ordering is equivalent before and after positive scaling.
  congr 1
  ext X
  exact brownianChamberCompactScale_survival_iff a ha T X

/-- At horizon `a⁻¹`, spaced starts have the unit-spaced survival mass at
`a⁻¹ ^ 3`, by `brownianChamberKernel_mass_scale` (DOV `SS:brownian`). -/
theorem brownianChamberKernel_spaced_inverse_horizon {n : ℕ} (a : ℝ≥0)
    (ha : 0 < a) :
    brownianChamberKernel n a⁻¹ (fun i : Fin n => (a : ℝ) * (i : ℝ)) Set.univ =
      brownianChamberKernel n (a⁻¹ ^ 3) (fun i : Fin n => (i : ℝ)) Set.univ := by
  -- The Brownian time scale sends the inverse-cube horizon to the inverse horizon.
  have ht : a ^ 2 * (a⁻¹ ^ 3) = a⁻¹ := by
    field_simp
  conv_lhs => rw [← ht]
  exact brownianChamberKernel_mass_scale a ha (a⁻¹ ^ 3) (fun i : Fin n => (i : ℝ))

/-- Inverse spacings and their cubes diverge along positive spacings, by
`tendsto_inv_nhdsGT_zero` and `tendsto_pow_atTop`. -/
theorem tendsto_spaced_inverse_times :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      ((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹) ^ 3)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop := by
  -- Coerce the inverse to the reals and apply the positive-side inverse limit.
  have h : Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    have hc (ε : {ε : ℝ // 0 < ε}) :
        (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = ε.val⁻¹ := by
      with_unfolding_all rfl
    have hi := (tendsto_inv_nhdsGT_zero.comp
        (tendsto_comap : Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ))))
    convert hi using 1
    funext ε
    exact (hc ε).symm
  -- A positive power of a divergent nonnegative time also diverges.
  exact ⟨h, (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp h⟩

/-- The inverse horizon eventually exceeds any fixed prefix and has positive
strict-survival mass, by `brownianChamberKernel_spaced_inverse_horizon` and
`brownianChamberKernel_mass_eventually_pos` (DOV `SS:brownian`). -/
theorem brownianChamber_spaced_horizon_eventually {n : ℕ} (s : ℝ≥0) :
    ∀ᶠ ε : {ε : ℝ // 0 < ε} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      s < (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ ∧
      0 < brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ := by
  let x : BrownianChamber n := ⟨fun i : Fin n => (i : ℝ),
    by
      change StrictMono (fun i : Fin n => (i : ℝ))
      simpa only [one_mul] using (strictMono_spaced_start (n := n) (by norm_num : (0 : ℝ) < 1))⟩
  -- The fixed unit-spaced mass is eventually positive at inverse-cube time.
  have hp := tendsto_spaced_inverse_times.2.eventually
    (brownianChamberKernel_mass_eventually_pos x)
  filter_upwards [tendsto_spaced_inverse_times.1.eventually (eventually_gt_atTop s), hp]
    with ε hs hp
  refine ⟨hs, ?_⟩
  have he := brownianChamberKernel_spaced_inverse_horizon
    (n := n) (⟨ε.val, ε.property.le⟩ : ℝ≥0) ε.property
  have he' : brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
      (fun i : Fin n => ε.val * (i : ℝ)) Set.univ =
      brownianChamberKernel n ((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ ^ 3)
        (fun i : Fin n => (i : ℝ)) Set.univ := by
    convert he using 1 <;> with_unfolding_all rfl
  rw [he']
  exact ENNReal.toReal_pos_iff.mp hp |>.1

/-- The normalization of the inverse-horizon mass is unchanged by Brownian
scaling and Vandermonde homogeneity, by `brownianChamberKernel_spaced_inverse_horizon`
and `vandermonde_det_mul_start` (DOV `SS:brownian`). -/
theorem brownianChamber_spaced_normalized_mass_eq {n : ℕ} (a : ℝ≥0) (ha : 0 < a) :
    (brownianChamberKernel n a⁻¹ (fun i : Fin n => (a : ℝ) * (i : ℝ)) Set.univ).toReal /
      (((Real.sqrt (a⁻¹ : ℝ≥0))⁻¹) ^ (∑ k : Fin n, k.val) *
        (Matrix.vandermonde (fun i : Fin n => (a : ℝ) * (i : ℝ))).det) =
    (brownianChamberKernel n (a⁻¹ ^ 3) (fun i : Fin n => (i : ℝ)) Set.univ).toReal /
      (((Real.sqrt (a⁻¹ ^ 3 : ℝ≥0))⁻¹) ^ (∑ k : Fin n, k.val) *
        (Matrix.vandermonde (fun i : Fin n => (i : ℝ))).det) := by
  -- The strict-survival masses agree under compact Brownian scaling.
  rw [brownianChamberKernel_spaced_inverse_horizon a ha, vandermonde_det_mul_start]
  -- The spacing power and the two square-root time factors cancel.
  have hprod : (∏ k : Fin n, (a : ℝ) ^ k.val) =
      (a : ℝ) ^ (∑ k : Fin n, k.val) := by
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun k : Fin n => k.val) (a : ℝ)
  rw [hprod]
  congr 1
  have haR : 0 ≤ (a : ℝ) := a.val_nonneg
  have hsq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt haR
  have hc (b : ℝ≥0) : ((b⁻¹ : ℝ≥0) : ℝ) = ((b : ℝ)⁻¹) := by
    with_unfolding_all rfl
  have hp : (((a⁻¹ ^ 3 : ℝ≥0) : ℝ)) = ((a : ℝ)⁻¹) ^ 3 := by
    with_unfolding_all rfl
  rw [hc, hp, show ((a : ℝ)⁻¹) ^ 3 = ((a : ℝ) ^ 3)⁻¹ by rw [inv_pow],
    Real.sqrt_inv, Real.sqrt_inv]
  have hs : Real.sqrt ((a : ℝ) ^ 3) = (Real.sqrt (a : ℝ)) ^ 3 := by
    rw [show (a : ℝ) ^ 3 = (a : ℝ) * ((a : ℝ) * (a : ℝ)) by ring,
      Real.sqrt_mul haR, Real.sqrt_mul haR]
    ring
  rw [hs]
  simp only [inv_inv]
  rw [← mul_assoc, ← mul_pow]
  have hbase : Real.sqrt (a : ℝ) * (a : ℝ) = (Real.sqrt (a : ℝ)) ^ 3 := by
    calc
      _ = Real.sqrt (a : ℝ) * (Real.sqrt (a : ℝ)) ^ 2 := congrArg (fun v => Real.sqrt (a : ℝ) * v)
        hsq.symm
      _ = _ := by ring
  rw [hbase]

/-- The moving-start normalized survival mass has the same positive rank limit
as `brownianChamberKernel_normalized_mass_tendsto`, by
`brownianChamber_spaced_normalized_mass_eq` (DOV `SS:brownian`). -/
theorem brownianChamber_spaced_normalized_mass_tendsto {n : ℕ} :
    IntegrableOn (fun y : Fin n → ℝ =>
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) {y | StrictMono y} ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      (brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ).toReal /
      (((Real.sqrt ((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0))⁻¹) ^
        (∑ k : Fin n, k.val) *
        (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (∫ y in {y : Fin n → ℝ | StrictMono y},
        ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
          (∏ k : Fin n, (k.val.factorial : ℝ)))) := by
  let x : BrownianChamber n := ⟨fun i : Fin n => (i : ℝ), by
    change StrictMono (fun i : Fin n => (i : ℝ))
    simpa only [one_mul] using (strictMono_spaced_start (n := n) (by norm_num : (0 : ℝ) < 1))⟩
  -- Apply the fixed-start limit at the divergent inverse-cube times.
  have h := brownianChamberKernel_normalized_mass_tendsto x
  refine ⟨h.1, ?_⟩
  have ht := h.2.comp tendsto_spaced_inverse_times.2
  -- The exact scaling identity transfers the limit to the moving starts.
  apply ht.congr'
  filter_upwards with ε
  have he := brownianChamber_spaced_normalized_mass_eq
    (n := n) (⟨ε.val, ε.property.le⟩ : ℝ≥0) ε.property
  convert he.symm using 1 <;> with_unfolding_all rfl

/-- Removing a fixed prefix from the inverse horizon leaves a divergent suffix,
by `tendsto_spaced_inverse_times` (DOV `SS:brownian`). -/
theorem tendsto_spaced_suffix_time (s : ℝ≥0) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      ((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop := by
  -- Bound the horizon below by the desired suffix bound plus the prefix.
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_spaced_inverse_times.1.eventually (eventually_ge_atTop (b + s))]
    with ε hε
  have h := tsub_le_tsub_right hε s
  simp only [add_tsub_cancel_right] at h
  convert h using 1
  with_unfolding_all rfl

/-- The square-root full-time to suffix-time ratio tends to one, by
`brownianChamber_sqrt_time_ratio_tendsto` and `tendsto_spaced_suffix_time`
(DOV `SS:brownian`). -/
theorem tendsto_spaced_sqrt_time_ratio (s : ℝ≥0) (d : ℕ) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      (Real.sqrt ((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) /
        Real.sqrt ((((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s : ℝ≥0) : ℝ)) ^ d)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
  -- The fixed-prefix time-ratio limit applies at the divergent suffix time.
  have h := (brownianChamber_sqrt_time_ratio_tendsto s d).comp
    (tendsto_spaced_suffix_time s)
  apply h.congr'
  filter_upwards [brownianChamber_spaced_horizon_eventually (n := 0) s] with ε hε
  dsimp only [Function.comp_def]
  have ht : s + (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s) =
      ((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [add_comm]
    with_unfolding_all exact tsub_add_cancel_of_le hε.1.le
  rw [ht]

/-- For every fixed chamber endpoint, the moving-horizon Doob density tends
to one, by `brownianChamber_spaced_normalized_mass_tendsto`,
`brownianChamberKernel_normalized_mass_tendsto`, and
`tendsto_spaced_sqrt_time_ratio` (DOV `SS:brownian`). -/
theorem tendsto_spaced_survival_doob_density {n : ℕ} (s : ℝ≥0)
    (z : BrownianChamber n) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      ((brownianChamberKernel n
        (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s) z.val Set.univ).toReal /
        (Matrix.vandermonde z.val).det) /
      ((brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ).toReal /
        (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
  let C := ∫ y in {y : Fin n → ℝ | StrictMono y},
    ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
      (∏ k : Fin n, (k.val.factorial : ℝ))
  let d := ∑ k : Fin n, k.val
  let q := fun ε : {ε : ℝ // 0 < ε} =>
    ((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s
  let T : {ε : ℝ // 0 < ε} → ℝ≥0 := fun ε => (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
  let x := fun ε : {ε : ℝ // 0 < ε} => fun i : Fin n => ε.val * (i : ℝ)
  let A := fun (y : Fin n → ℝ) (t : ℝ≥0) =>
    (brownianChamberKernel n t y Set.univ).toReal /
      (((Real.sqrt t)⁻¹) ^ d * (Matrix.vandermonde y).det)
  -- Both normalized survival masses converge to the positive rank constant.
  have hC : 0 < C := (integral_arbitrary_ray_gaussian_pos n).2
  have hz : Tendsto (fun ε => A z.val (q ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 C) :=
    (brownianChamberKernel_normalized_mass_tendsto z).2.comp (tendsto_spaced_suffix_time s)
  have hx : Tendsto (fun ε => A (x ε) (T ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 C) :=
    brownianChamber_spaced_normalized_mass_tendsto.2
  -- Divide the limits and account for the full-time to suffix-time scale.
  have h := (hz.div hx (ne_of_gt hC)).mul (tendsto_spaced_sqrt_time_ratio s d)
  have hlim : Tendsto (fun ε => (A z.val (q ε) / A (x ε) (T ε)) *
      (Real.sqrt (T ε) / Real.sqrt (q ε)) ^ d)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
    simpa only [div_self (ne_of_gt hC), one_mul, Pi.div_apply, T, q] using h
  apply hlim.congr'
  filter_upwards [brownianChamber_spaced_horizon_eventually (n := n) s,
    tendsto_spaced_suffix_time s |>.eventually (eventually_gt_atTop (0 : ℝ≥0))] with ε hε hq
  have hvz : (Matrix.vandermonde z.val).det ≠ 0 :=
    ne_of_gt (vandermonde_det_pos_of_strictMono z.val z.property)
  have hvx : (Matrix.vandermonde (x ε)).det ≠ 0 :=
    ne_of_gt (spaced_vandermonde_pos ε.property)
  have hT : Real.sqrt (T ε) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < T ε from inv_pos.mpr ε.property))
  have hq0 : Real.sqrt (q ε) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < q ε from hq))
  have hm : (brownianChamberKernel n (T ε) (x ε) Set.univ).toReal ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos hε.2.ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (brownianChamberKernel_subprobability n (T ε) (x ε))))
  -- All normalizing factors are nonzero on this eventual domain.
  change (A z.val (q ε) / A (x ε) (T ε)) *
    (Real.sqrt (T ε) / Real.sqrt (q ε)) ^ d =
      ((brownianChamberKernel n (q ε) z.val Set.univ).toReal /
        (Matrix.vandermonde z.val).det) /
      ((brownianChamberKernel n (T ε) (x ε) Set.univ).toReal /
        (Matrix.vandermonde (x ε)).det)
  dsimp only [A]
  simp only [div_pow, inv_pow]
  field_simp [hT, hq0, hvz, hvx, hm]

/-- The bounded minimum of the endpoint survival density has expectation tending
to one under the spaced Doob endpoint laws, by
`tendsto_spaced_survival_doob_density` and
`tendsto_brownianChamberDoobKernel_spaced_uniform` (DOV `SS:brownian`). -/
theorem tendsto_spaced_doob_endpoint_min {n : ℕ} (s : ℝ≥0) (hs : 0 < s) :
    (∀ ε : {ε : ℝ // 0 < ε}, Integrable (fun z : BrownianChamber n =>
      min (((brownianChamberKernel n
        (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s) z.val Set.univ).toReal /
        (Matrix.vandermonde z.val).det) /
      ((brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ).toReal /
        (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det)) 1)
      (brownianChamberDoobKernel s
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)) ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      ∫ z : BrownianChamber n,
      min (((brownianChamberKernel n
        (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s) z.val Set.univ).toReal /
        (Matrix.vandermonde z.val).det) /
      ((brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ).toReal /
        (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det)) 1
      ∂brownianChamberDoobKernel s
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
  let f := fun (ε : {ε : ℝ // 0 < ε}) (z : BrownianChamber n) =>
      min (((brownianChamberKernel n
        (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s) z.val Set.univ).toReal /
        (Matrix.vandermonde z.val).det) /
      ((brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ).toReal /
        (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det)) 1
  let μ := brownianChamberEntranceMeasure n s
  let : IsProbabilityMeasure μ := brownianChamberEntranceMeasure_isProbabilityMeasure n s hs
  let : Filter.NeBot (comap (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
      (𝓝[>] (0 : ℝ))) :=
    comap_coe_neBot_of_le_principal (s := Set.Ioi (0 : ℝ)) (l := 𝓝[>] (0 : ℝ)) inf_le_right
  -- Each bounded endpoint test is measurable and lies between zero and one.
  have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have hf (ε : {ε : ℝ // 0 < ε}) : Measurable (f ε) := by
    dsimp only [f]
    exact ((((Kernel.measurable_coe _ MeasurableSet.univ).comp
      measurable_subtypeVal).ennreal_toReal.div
      (hv.measurable.comp measurable_subtypeVal)).div_const _).min measurable_const
  have hfpos (ε : {ε : ℝ // 0 < ε}) (z : BrownianChamber n) : 0 ≤ f ε z := by
    dsimp only [f]
    apply le_min _ zero_le_one
    apply div_nonneg
    · exact div_nonneg ENNReal.toReal_nonneg
        (vandermonde_det_pos_of_strictMono z.val z.property).le
    · exact div_nonneg ENNReal.toReal_nonneg (spaced_vandermonde_pos ε.property).le
  have hfbound (ε : {ε : ℝ // 0 < ε}) (z : BrownianChamber n) : ‖f ε z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfpos ε z)]
    exact min_le_right _ _
  have hu := tendsto_brownianChamberDoobKernel_spaced_uniform hs f hf hfbound
  refine ⟨hu.2.1, ?_⟩
  -- Bounded convergence gives the limiting expectation under the fixed entrance law.
  have hμ : Tendsto (fun ε => ∫ z, f ε z ∂μ)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
    have hi : Tendsto (fun ε => ∫ z, f ε z ∂μ)
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ _ : BrownianChamber n, (1 : ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      · exact Filter.Eventually.of_forall (fun ε => (hf ε).aestronglyMeasurable)
      · exact Filter.Eventually.of_forall (fun ε => Filter.Eventually.of_forall (hfbound ε))
      · exact integrable_const 1
      · filter_upwards with z
        simpa only [min_self] using (tendsto_spaced_survival_doob_density s z).min
          (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
      hi
  -- Uniform convergence transfers that expectation to the varying Doob laws.
  have hsum := hu.2.2.add hμ
  change Tendsto (fun ε : {ε : ℝ // 0 < ε} => (∫ z, f ε z ∂brownianChamberDoobKernel s
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩) -
      (∫ z, f ε z ∂μ) + (∫ z, f ε z ∂μ)) _ (𝓝 (0 + 1)) at hsum
  simpa only [sub_add_cancel, zero_add] using hsum

/-- The conditional compact prefix is the Doob path law tilted by the ratio
of normalized endpoint and starting survival masses, by
`brownianChamber_conditioned_prefix_density` and `brownianChamberDoobPathLaw`
(DOV `SS:brownian`). -/
theorem brownianChamber_conditioned_prefix_doob_density {n : ℕ}
    (s q : ℝ≥0) (x : BrownianChamber n)
    (hp : 0 < brownianChamberKernel n (s + q) x.val Set.univ) :
    (brownianChamberKernel n (s + q) x.val Set.univ)⁻¹ •
      (((brownianChamberPathsKernel n (s + q) x.val).restrict
        (brownianChamberSurvival (s + q))).map (brownianChamberPathRestrict s q)) =
    (brownianChamberDoobPathLaw s x).withDensity (fun X => ENNReal.ofReal
      (((brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ).toReal /
          (Matrix.vandermonde (brownianChamberEndpoint s X)).det) /
        ((brownianChamberKernel n (s + q) x.val Set.univ).toReal /
          (Matrix.vandermonde x.val).det))) := by
  let μ := (brownianChamberPathsKernel n s x.val).restrict (brownianChamberSurvival s)
  let g := fun (X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) => (Matrix.vandermonde (brownianChamberEndpoint
    s X)).det /
    (Matrix.vandermonde x.val).det
  let f := fun (X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) => (brownianChamberKernel n q
    (brownianChamberEndpoint s X) Set.univ).toReal /
    (brownianChamberKernel n (s + q) x.val Set.univ).toReal
  have he : Measurable (brownianChamberEndpoint (n := n) s) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have hg : Measurable g := (hv.measurable.comp he).div_const _
  have hf : Measurable f :=
    (((Kernel.measurable_coe _ MeasurableSet.univ).comp he).ennreal_toReal).div_const _
  -- Rewrite both path laws as densities of the killed prefix law.
  have hP := (brownianChamber_conditioned_prefix_density s q x.val hp).2
  rw [hP, brownianChamberDoobPathLaw]
  have hfg (X : Fin n → C(Set.Icc (0 : ℝ) s, ℝ)) :
      ((brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ).toReal /
          (Matrix.vandermonde (brownianChamberEndpoint s X)).det) /
        ((brownianChamberKernel n (s + q) x.val Set.univ).toReal /
          (Matrix.vandermonde x.val).det) = f X / g X := by
    dsimp only [f, g]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp_rw [hfg]
  change μ.withDensity (fun X => brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ /
    brownianChamberKernel n (s + q) x.val Set.univ) =
    (μ.withDensity (fun X => ENNReal.ofReal (g X))).withDensity
      (fun X => ENNReal.ofReal (f X / g X))
  have hL : Measurable (fun X => ENNReal.ofReal (f X / g X)) := (hf.div hg).ennreal_ofReal
  rw [← withDensity_mul μ hg.ennreal_ofReal hL]
  apply withDensity_congr_ae
  filter_upwards [brownianChamber_killed_prefix_endpoint_ae s x.val] with X hX
  -- On strict survival the Vandermonde ratio is positive, so it cancels.
  have hgpos : 0 < g X := div_pos (vandermonde_det_pos_of_strictMono _ hX)
    (vandermonde_det_pos_of_strictMono _ x.property)
  have heq : g X * (f X / g X) = f X := mul_div_cancel₀ _ (ne_of_gt hgpos)
  have hr : ENNReal.ofReal (g X) * ENNReal.ofReal (f X / g X) = ENNReal.ofReal (f X) := by
    rw [← ENNReal.ofReal_mul hgpos.le, heq]
  have hq : brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (brownianChamberKernel_subprobability n q _)
  have hreal : ENNReal.ofReal (f X) =
      brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ /
        brownianChamberKernel n (s + q) x.val Set.univ := by
    dsimp only [f]
    rw [← ENNReal.toReal_div, ENNReal.ofReal_toReal]
    exact ENNReal.div_ne_top hq hp.ne'
  rw [← hreal, ← hr]
  with_unfolding_all rfl

/-- The conditional density has integral one under the compact Doob law, by
`brownianChamber_conditioned_prefix_doob_density` and
`brownianChamber_conditioned_prefix_density` (DOV `SS:brownian`). -/
theorem brownianChamber_conditioned_prefix_doob_density_mean {n : ℕ}
    (s q : ℝ≥0) (x : BrownianChamber n)
    (hp : 0 < brownianChamberKernel n (s + q) x.val Set.univ) :
    let f := fun X =>
      ((brownianChamberKernel n q (brownianChamberEndpoint s X) Set.univ).toReal /
          (Matrix.vandermonde (brownianChamberEndpoint s X)).det) /
        ((brownianChamberKernel n (s + q) x.val Set.univ).toReal /
          (Matrix.vandermonde x.val).det)
    Integrable f (brownianChamberDoobPathLaw s x) ∧
      (∫ X, f X ∂brownianChamberDoobPathLaw s x) = 1 := by
  intro f
  let μ := brownianChamberDoobPathLaw s x
  have he : Measurable (brownianChamberEndpoint (n := n) s) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have hf : Measurable f :=
    ((((Kernel.measurable_coe _ MeasurableSet.univ).comp he).ennreal_toReal).div
      (hv.measurable.comp he)).div_const _
  -- Doob paths inherit strict chamber support from the killed prefix law.
  have hsupport : ∀ᵐ X ∂μ, StrictMono (brownianChamberEndpoint s X) := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact brownianChamber_killed_prefix_endpoint_ae s x.val
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hsupport] with X hX
    exact div_nonneg (div_nonneg ENNReal.toReal_nonneg
      (vandermonde_det_pos_of_strictMono _ hX).le)
      (div_nonneg ENNReal.toReal_nonneg (vandermonde_det_pos_of_strictMono _ x.property).le)
  -- The conditional law has mass one, so its density has finite integral.
  have hm : (μ.withDensity (fun X => ENNReal.ofReal (f X))) Set.univ = 1 := by
    rw [← brownianChamber_conditioned_prefix_doob_density s q x hp]
    exact (brownianChamber_conditioned_prefix_density s q x.val hp).1
  have hi0 : Integrable (fun X => (ENNReal.ofReal (f X)).toReal) μ := by
    apply integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
    rw [hm]
    exact ENNReal.one_ne_top
  have hi : Integrable f μ := hi0.congr (by
    filter_upwards [hn] with X hX
    exact ENNReal.toReal_ofReal hX)
  refine ⟨hi, ?_⟩
  -- Convert the unit density mass to the real expectation.
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn] at hm
  have hm' := congrArg ENNReal.toReal hm
  simpa only [ENNReal.toReal_one, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] using hm'

/-- The bounded-minimum expectation on literal compact paths tends to one,
by `brownianChamberDoobPathLaw_endpoint` and
`tendsto_spaced_doob_endpoint_min` (DOV `SS:brownian`). -/
theorem tendsto_spaced_doob_path_min {n : ℕ} (s : ℝ≥0) (hs : 0 < s) :
    let L := fun (ε : {ε : ℝ // 0 < ε}) (z : Fin n → ℝ) =>
      ((brownianChamberKernel n
        (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s) z Set.univ).toReal /
        (Matrix.vandermonde z).det) /
      ((brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ).toReal /
        (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det)
    (∀ ε : {ε : ℝ // 0 < ε}, Integrable
      (fun X => min (L ε (brownianChamberEndpoint s X)) 1)
      (brownianChamberDoobPathLaw s
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)) ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      ∫ X, min (L ε (brownianChamberEndpoint s X)) 1
        ∂brownianChamberDoobPathLaw s
          ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
  intro L
  have he : Measurable (brownianChamberEndpoint (n := n) s) :=
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hv : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  -- Measurable endpoint tests transfer through both ambient pushforwards.
  have hf (ε : {ε : ℝ // 0 < ε}) : Measurable (fun z => min (L ε z) 1) :=
    ((((Kernel.measurable_coe _ MeasurableSet.univ).ennreal_toReal.div
      hv.measurable).div_const _).min measurable_const)
  have htransfer (ε : {ε : ℝ // 0 < ε}) :
      (∫ X, min (L ε (brownianChamberEndpoint s X)) 1
        ∂brownianChamberDoobPathLaw s
          ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩) =
      ∫ z : BrownianChamber n, min (L ε z.val) 1
        ∂brownianChamberDoobKernel s
          ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩ := by
    rw [← integral_map he.aemeasurable (hf ε).aestronglyMeasurable,
      brownianChamberDoobPathLaw_endpoint s hs,
      integral_map measurable_subtypeVal.aemeasurable (hf ε).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · intro ε
    apply (integrable_map_measure (hf ε).aestronglyMeasurable he.aemeasurable).mp
    rw [brownianChamberDoobPathLaw_endpoint s hs]
    exact (integrable_map_measure (hf ε).aestronglyMeasurable
      measurable_subtypeVal.aemeasurable).mpr
        ((tendsto_spaced_doob_endpoint_min s hs).1 ε)
  -- The variable-endpoint limit applies to the actual compact path integral.
  simp_rw [htransfer]
  exact (tendsto_spaced_doob_endpoint_min s hs).2

/-- The compact-path density converges in L¹, by
`brownianChamber_conditioned_prefix_doob_density_mean` and
`tendsto_spaced_doob_path_min` (DOV `SS:brownian`). -/
theorem tendsto_spaced_doob_path_density_l1 {n : ℕ} (s : ℝ≥0) (hs : 0 < s) :
    let L := fun (ε : {ε : ℝ // 0 < ε}) (z : Fin n → ℝ) =>
      ((brownianChamberKernel n
        (((⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹ : ℝ≥0) - s) z Set.univ).toReal /
        (Matrix.vandermonde z).det) /
      ((brownianChamberKernel n (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
        (fun i : Fin n => ε.val * (i : ℝ)) Set.univ).toReal /
        (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det)
    (∀ᶠ ε : {ε : ℝ // 0 < ε} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      Integrable (fun X => |L ε (brownianChamberEndpoint s X) - 1|)
        (brownianChamberDoobPathLaw s
          ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)) ∧
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      ∫ X, |L ε (brownianChamberEndpoint s X) - 1|
        ∂brownianChamberDoobPathLaw s
          ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  intro L
  let x := fun ε : {ε : ℝ // 0 < ε} =>
    (⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩ : BrownianChamber n)
  let T : {ε : ℝ // 0 < ε} → ℝ≥0 := fun ε => (⟨ε.val, ε.property.le⟩ : ℝ≥0)⁻¹
  let μ := fun ε => brownianChamberDoobPathLaw s (x ε)
  let f := fun ε X => L ε (brownianChamberEndpoint s X)
  have hm := (tendsto_spaced_doob_path_min (n := n) s hs).2
  have hlim := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hm)
  have hlim' : Tendsto (fun ε => 2 - 2 * ∫ X, min (f ε X) 1 ∂μ ε)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [mul_one, sub_self] using hlim
  have heq : ∀ᶠ ε in comap Subtype.val (𝓝[>] (0 : ℝ)),
      Integrable (fun X => |f ε X - 1|) (μ ε) ∧
      2 - 2 * (∫ X, min (f ε X) 1 ∂μ ε) = ∫ X, |f ε X - 1| ∂μ ε := by
    filter_upwards [brownianChamber_spaced_horizon_eventually (n := n) s] with ε hε
    -- On the eventual positive-survival domain the actual density has mean one.
    have ht : s + (T ε - s) = T ε := by
      rw [add_comm]
      exact tsub_add_cancel_of_le hε.1.le
    have hp : 0 < brownianChamberKernel n (s + (T ε - s)) (x ε).val Set.univ := by
      rw [ht]; exact hε.2
    have hmean := brownianChamber_conditioned_prefix_doob_density_mean s (T ε - s) (x ε) hp
    rw [ht] at hmean
    change Integrable (f ε) (μ ε) ∧ (∫ X, f ε X ∂μ ε) = 1 at hmean
    let : IsProbabilityMeasure (μ ε) := ⟨brownianChamberDoobPathLaw_mass s (x ε)⟩
    have hc : Integrable (fun _ => (1 : ℝ)) (μ ε) := integrable_const 1
    have hmin : Integrable (fun X => min (f ε X) 1) (μ ε) :=
      (tendsto_spaced_doob_path_min s hs).1 ε
    -- Integrate the elementary minimum identity, using the two unit means.
    have hid : (∫ X, |f ε X - 1| ∂μ ε) =
        ∫ X, (1 + f ε X) - 2 * min (f ε X) 1 ∂μ ε := by
      apply integral_congr_ae
      filter_upwards with X
      rcases le_total (f ε X) 1 with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    refine ⟨(hmean.1.sub hc).abs, ?_⟩
    rw [hid, integral_sub (f := fun X => 1 + f ε X) (g := fun X => 2 * min (f ε X) 1)
      (hc.add hmean.1) (hmin.const_mul 2),
      integral_add (f := fun _ => (1 : ℝ)) (g := f ε) hc hmean.1,
      integral_const_mul, hmean.2]
    norm_num only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one]
  exact ⟨heq.mono (fun _ h => h.1), hlim'.congr' (heq.mono (fun _ h => h.2))⟩

end PathLaws
