/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.KarlinMcGregorTest
public import Mathlib.MeasureTheory.Measure.Support
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt

/-! # Ordered Brownian bridge paths -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace PathLaws.DL

/-- The centered bridge law has a positive-mass ball of every positive radius,
centered at a suitable path, by `Measure.nonempty_support`. -/
theorem centered_bridge_exists_ball_pos (T : ℝ≥0) (hT : (0 : ℝ) < T)
    {r : ℝ} (hr : 0 < r) :
    ∃ p : C(Icc (0 : ℝ) (T : ℝ), ℝ),
      0 < (brownianBridgeLaw hT 0 0 standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) (Metric.ball p r) := by
  -- A probability measure on this second-countable space has nonempty support.
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT 0 0 standardWienerPathLaw
  obtain ⟨p, hp⟩ := Measure.nonempty_support (μ := μ) (IsProbabilityMeasure.ne_zero μ)
  exact ⟨p, (Measure.mem_support_iff_forall p).1 hp _ (Metric.ball_mem_nhds p hr)⟩

/-- Two independent centered bridges are uniformly close with positive
probability, using `centered_bridge_exists_ball_pos` and `Measure.prod_prod`. -/
theorem centered_bridge_pair_dist_pos (T : ℝ≥0) (hT : (0 : ℝ) < T)
    {r : ℝ} (hr : 0 < r) :
    let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
      brownianBridgeLaw hT 0 0 standardWienerPathLaw
    0 < μ.prod μ {pq | dist pq.1 pq.2 < r} := by
  -- Choose one small ball carrying positive mass.
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT 0 0 standardWienerPathLaw
  obtain ⟨p, hp⟩ := centered_bridge_exists_ball_pos T hT (show 0 < r / 3 by linarith)
  change 0 < μ (Metric.ball p (r / 3)) at hp
  -- The product of this ball with itself lies in the distance event.
  have hsub : (Metric.ball p (r / 3)) ×ˢ (Metric.ball p (r / 3)) ⊆
      {pq | dist pq.1 pq.2 < r} := by
    intro q hq
    have h₁ := hq.1
    have h₂ := hq.2
    simp only [Metric.mem_ball] at h₁ h₂
    change dist q.1 q.2 < r
    have ht := dist_triangle q.1 p q.2
    rw [dist_comm p q.2] at ht
    linarith
  have hprod : 0 < μ.prod μ ((Metric.ball p (r / 3)) ×ˢ (Metric.ball p (r / 3))) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hp.ne' hp.ne'
  exact hprod.trans_le (measure_mono hsub)

/-- The normalized difference of two independent centered bridges has the
centered bridge law, by finite evaluation and `gaussian_difference_prod`. -/
theorem centered_bridge_normalized_difference_law (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
      brownianBridgeLaw hT 0 0 standardWienerPathLaw
    (μ.prod μ).map (fun p => (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)) = μ := by
  classical
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let B := brownianBridgePath hT 0 0
  let D := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)
  have mB : Measurable B := measurable_brownianBridgePath hT 0 0
  have mD : Measurable D := by fun_prop
  -- Express both bridge laws as pushforwards of independent Wiener paths.
  change ((W.map B).prod (W.map B)).map D = W.map B
  rw [Measure.map_prod_map _ _ mB mB, Measure.map_map mD (mB.prodMap mB)]
  -- Continuous paths are determined by their finite evaluation laws.
  apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set (Icc (0 : ℝ) (T : ℝ))) dense_univ
  intro F
  let τ (i : F) : Icc (0 : ℝ) (T : ℝ) := i.1.1
  have mE : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i : F => X (τ i)) :=
    .of_eval fun i => ContinuousMap.measurable_eval (τ i)
  rw [Measure.map_map mE (mD.comp (mB.prodMap mB)), Measure.map_map mE mB]
  have hB := hasGaussianLaw_brownianBridgePath_eval hT 0 0 W
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal τ
  have hD := BridgeDisintegrationAux.gaussian_difference_prod hB.1 hB.1
  have hG := hD.1.fun_smul (1 / Real.sqrt 2 : ℝ)
  change (W.prod W).map (fun p i => (1 / Real.sqrt 2 : ℝ) *
      (B p.2 (τ i) - B p.1 (τ i))) = W.map (fun w i => B w (τ i))
  apply BridgeDisintegrationAux.gaussian_map_eq_of_mean_covariance hG hB.1
  · -- Both finite vectors have zero mean.
    intro i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [integral_const_mul, hD.2.1, (hB.2.1 i).2]
    simp
  · -- Scaling cancels the factor two in the difference covariance.
    intro i j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right, hD.2.2, hB.2.2]
    have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    rw [hs]
    ring

/-- Every positive supremum-norm ball about zero has positive centered bridge
mass, by `centered_bridge_pair_dist_pos` and
`centered_bridge_normalized_difference_law`. -/
theorem centered_bridge_ball_zero_pos (T : ℝ≥0) (hT : (0 : ℝ) < T)
    {r : ℝ} (hr : 0 < r) :
    0 < (brownianBridgeLaw hT 0 0 standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) (Metric.ball 0 r) := by
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let D := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)
  have mD : Measurable D := by fun_prop
  have hlaw : (μ.prod μ).map D = μ := centered_bridge_normalized_difference_law T hT
  -- Close independent samples have a normalized difference inside the zero ball.
  have hsub : {p | dist p.1 p.2 < r} ⊆ D ⁻¹' Metric.ball 0 r := by
    intro p hp
    change dist p.1 p.2 < r at hp
    change dist (D p) 0 < r
    rw [dist_zero_right]
    change ‖(1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / Real.sqrt 2 : ℝ))]
    have hc : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 (by norm_num))]
      have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      nlinarith
    have hd : ‖p.2 - p.1‖ < r := by simpa only [dist_eq_norm, norm_sub_rev] using hp
    calc
      _ ≤ 1 * ‖p.2 - p.1‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < r := by simpa only [one_mul] using hd
  -- Transfer the positive product event through the law identity.
  have hp := centered_bridge_pair_dist_pos T hT hr
  change 0 < μ.prod μ {p | dist p.1 p.2 < r} at hp
  have ht := hp.trans_le (measure_mono hsub)
  rw [← Measure.map_apply mD Metric.isOpen_ball.measurableSet, hlaw] at ht
  exact ht

/-- The deterministic straight line joining the bridge endpoints. -/
noncomputable def endpointInterpolant (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : ℝ) :
    C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  ⟨fun u => x + ((u : ℝ) / T) * (y - x), by
    exact continuous_const.add ((continuous_subtype_val.div continuous_const
      (fun _ => hT.ne')).mul continuous_const)⟩

/-- A Brownian bridge assigns positive mass to every supremum-norm tube about
its affine endpoint interpolant, by `centered_bridge_ball_zero_pos`. -/
theorem bridge_interpolant_tube_pos (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | ‖p - endpointInterpolant T hT x y‖ < r} := by
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let B := brownianBridgePath hT x y
  let Z := brownianBridgePath hT 0 0
  let A := endpointInterpolant T hT x y
  have hm : MeasurableSet {p : C(Icc (0 : ℝ) (T : ℝ), ℝ) | ‖p - A‖ < r} := by
    exact measurableSet_lt (by fun_prop) measurable_const
  have hz : MeasurableSet (Metric.ball (0 : C(Icc (0 : ℝ) (T : ℝ), ℝ)) r) :=
    Metric.isOpen_ball.measurableSet
  -- Subtracting the interpolant from the actual bridge sampler leaves its centered part.
  have he (w : NonnegativePath) : B w - A = Z w := by
    ext u
    change (brownianBridgePath hT x y w u) - (x + (u : ℝ) / T * (y - x)) =
      brownianBridgePath hT 0 0 w u
    simp only [brownianBridgePath, ContinuousMap.coe_mk, sub_zero, mul_zero]
    ring
  -- Transfer the centered small ball through the two sampler laws.
  have hp := centered_bridge_ball_zero_pos T hT hr
  change 0 < W.map Z (Metric.ball 0 r) at hp
  rw [Measure.map_apply (measurable_brownianBridgePath hT 0 0) hz] at hp
  change 0 < W.map B {p | ‖p - A‖ < r}
  rw [Measure.map_apply (measurable_brownianBridgePath hT x y) hm]
  have hs : B ⁻¹' {p | ‖p - A‖ < r} = Z ⁻¹' Metric.ball 0 r := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_zero_right, he]
  rw [hs]
  exact hp

/-- Finitely many endpoint gaps give one positive lower bound for every pair of
endpoint interpolants, as used in `ordered_bridge_paths_pos`. -/
theorem endpoint_interpolant_uniform_gap {n : ℕ} (hn : 0 < n)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin n, i < j → ∀ u,
      δ ≤ endpointInterpolant T hT (x j) (y j) u - endpointInterpolant T hT (x i) (y i) u := by
  classical
  -- Take the minimum of all positive endpoint gaps, using one for unordered pairs.
  let gap : Fin n × Fin n → ℝ := fun p =>
    if p.1 < p.2 then min (x p.2 - x p.1) (y p.2 - y p.1) else 1
  have hs : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  let δ := (Finset.univ : Finset (Fin n × Fin n)).inf' hs gap
  have hg (p : Fin n × Fin n) : 0 < gap p := by
    dsimp [gap]
    split
    · exact lt_min (sub_pos.mpr (hx ‹_›)) (sub_pos.mpr (hy ‹_›))
    · norm_num
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun p _ => hg p
  refine ⟨δ, hδ, ?_⟩
  intro i j hij u
  have hl : δ ≤ gap (i, j) := Finset.inf'_le _ (Finset.mem_univ (i, j))
  have hxg : δ ≤ x j - x i := by
    exact hl.trans (by simpa only [gap, hij, ↓reduceIte] using min_le_left (x j - x i) (y j - y i))
  have hyg : δ ≤ y j - y i := by
    exact hl.trans (by simpa only [gap, hij, ↓reduceIte] using min_le_right (x j - x i) (y j - y i))
  -- Each interpolated gap is a convex combination of its endpoint gaps.
  have hu0 : 0 ≤ (u : ℝ) / T := div_nonneg u.property.1 hT.le
  have hu1 : (u : ℝ) / T ≤ 1 := (div_le_one hT).2 u.property.2
  have ha : 0 ≤ (1 - (u : ℝ) / T) * (x j - x i - δ) :=
    mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hxg)
  have hb : 0 ≤ ((u : ℝ) / T) * (y j - y i - δ) :=
    mul_nonneg hu0 (sub_nonneg.mpr hyg)
  change δ ≤ (x j + (u : ℝ) / T * (y j - x j)) -
    (x i + (u : ℝ) / T * (y i - x i))
  nlinarith only [ha, hb]

/-- For at most one coordinate, the ordered path event of
`PathLaws.measurableSet_ordered_paths` has probability one under the finite
product of independent Brownian bridge laws. -/
theorem ordered_bridge_paths_measure_eq_one_of_le_one {n : ℕ} (hn : n ≤ 1)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)} = 1 := by
  -- With at most one index, every path family is strictly ordered vacuously.
  have he : {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)} = univ := by
    ext X
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro u i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  rw [he, measure_univ]

/-- Independent unit-variance Brownian bridges with strictly increasing start
and end vectors remain strictly ordered throughout the closed time interval
with positive probability, for the event `measurableSet_ordered_paths`. -/
theorem ordered_bridge_paths_pos {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)} := by
  classical
  by_cases hn : n ≤ 1
  · -- For zero or one path, the ordering condition is vacuous.
    rw [ordered_bridge_paths_measure_eq_one_of_le_one hn T hT x y]
    exact zero_lt_one
  · have hnpos : 0 < n := by omega
    obtain ⟨δ, hδ, hgap⟩ := endpoint_interpolant_uniform_gap hnpos T hT x y hx hy
    let μ (i : Fin n) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
      brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw
    let A (i : Fin n) := endpointInterpolant T hT (x i) (y i)
    let S (i : Fin n) : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
      {p | ‖p - A i‖ < δ / 4}
    have hr : 0 < δ / 4 := by linarith
    -- Each bridge remains in its tube with positive probability.
    have hS (i : Fin n) : 0 < μ i (S i) :=
      bridge_interpolant_tube_pos T hT (x i) (y i) hr
    have hrect : 0 < (Measure.pi μ) (univ.pi S) := by
      rw [Measure.pi_pi]
      apply pos_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact (hS i).ne'
    -- The common gap exceeds the combined deviations of any two paths.
    have hsubset : univ.pi S ⊆ {X | ∀ u : Icc (0 : ℝ) (T : ℝ),
        StrictMono (fun i => X i u)} := by
      intro X hX u i j hij
      have hXi : ‖X i - A i‖ < δ / 4 := hX i (mem_univ i)
      have hXj : ‖X j - A j‖ < δ / 4 := hX j (mem_univ j)
      have hi := (X i - A i).norm_coe_le_norm u
      have hj := (X j - A j).norm_coe_le_norm u
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at hi hj
      have hi' := (abs_le.mp hi).2
      have hj' := (abs_le.mp hj).1
      have hg := hgap i j hij u
      change δ ≤ A j u - A i u at hg
      linarith
    exact hrect.trans_le (measure_mono hsubset)

end PathLaws.DL
