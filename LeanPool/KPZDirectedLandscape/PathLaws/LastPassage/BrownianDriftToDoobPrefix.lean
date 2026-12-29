/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianDriftConditionedPrefix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceUnitMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberBridge

/-! # Small-drift limits of conditioned Brownian prefixes -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace PathLaws

/-- Translation of the coordinate envelope, using `abs_add_le` and the
Vandermonde bound `abs_vandermonde_le_coordinate_powers`. -/
theorem abs_vandermonde_add_le_coordinate_powers {n : ℕ} (x z : Fin n → ℝ) :
    |(Matrix.vandermonde (fun i => x i + z i)).det| ≤
      (∏ i : Fin n, (1 + |x i|) ^ (2 * n)) *
        (∏ i : Fin n, (1 + |z i|) ^ (2 * n)) := by
  classical
  -- Translate each coordinate factor and collect the fixed-start terms.
  calc
    _ ≤ ∏ i : Fin n, (1 + |x i + z i|) ^ (2 * n) :=
      abs_vandermonde_le_coordinate_powers _
    _ ≤ ∏ i : Fin n, ((1 + |x i|) * (1 + |z i|)) ^ (2 * n) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [abs_add_le (x i) (z i), abs_nonneg (x i), abs_nonneg (z i),
          mul_nonneg (abs_nonneg (x i)) (abs_nonneg (z i))]
    _ = _ := by simp only [mul_pow, Finset.prod_mul_distrib]

/-- The drift exponential is bounded in centered terminal coordinates for
positive drift at most one, using `Real.exp_le_exp` and `Fin.isLt`. -/
theorem equispaced_drift_exponential_le_centered {n : ℕ} (T : ℝ≥0)
    (z : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp (∑ i : Fin n, (r * (i : ℝ) * z i - (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) ≤
      ∏ i : Fin n, Real.exp ((n : ℝ) * |z i|) := by
  classical
  -- Drop the nonpositive quadratic term and bound each drift coefficient.
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro i hi
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt i.isLt)
  have hc : r * (i : ℝ) ≤ (n : ℝ) := by nlinarith
  have hc0 : 0 ≤ r * (i : ℝ) := mul_nonneg hr hi0
  have hz : z i ≤ |z i| := le_abs_self _
  have hq : 0 ≤ (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2 := by positivity
  have hm := (mul_le_mul_of_nonneg_left hz hc0).trans
    (mul_le_mul_of_nonneg_right hc (abs_nonneg (z i)))
  linarith

/-- The centered Gaussian product integrates the polynomial and linear
exponential envelope, by `gaussian_product_envelope` and
`brownian_endpoint_gaussian_product_density`. -/
theorem integrable_centered_gaussian_exponential_polynomial {n : ℕ} {T : ℝ≥0}
    (hT : (0 : ℝ) < T) (b : ℝ) (k : ℕ) :
    Integrable (fun z : Fin n → ℝ => ∏ i : Fin n,
      Real.exp (b * |z i|) * (1 + |z i|) ^ k)
      (Measure.pi fun _ : Fin n => gaussianReal 0 T) := by
  classical
  -- The enlarged-variance Gaussian envelope dominates the Lebesgue density.
  have ht : (0 : ℝ≥0) < T := by exact_mod_cast hT
  obtain ⟨hI, hB⟩ := gaussian_product_envelope (n := n) ht b k
  have hm : Measurable (fun z : Fin n → ℝ => ∏ i : Fin n,
      gaussianPDFReal 0 T (z i) * Real.exp (b * |z i|) * (1 + |z i|) ^ k) := by
    apply Finset.measurable_prod
    intro i hi
    have ha : Measurable (fun z : Fin n → ℝ => |z i|) :=
      continuous_abs.measurable.comp (measurable_pi_apply i)
    exact (((measurable_gaussianPDFReal 0 T).comp (measurable_pi_apply i)).mul
      (Real.continuous_exp.measurable.comp (ha.const_mul b))).mul
      ((measurable_const (a := (1 : ℝ)) |>.add ha).pow_const k)
  have hweighted : Integrable (fun z : Fin n → ℝ => ∏ i : Fin n,
      gaussianPDFReal 0 T (z i) * Real.exp (b * |z i|) * (1 + |z i|) ^ k) := by
    apply hI.mono' hm.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hB z
    · exact Finset.prod_nonneg (fun i hi => by
        have h := gaussianPDFReal_nonneg 0 T (z i)
        positivity)
  -- Transfer integrability through the product Gaussian density.
  rw [DL.brownian_endpoint_gaussian_product_density T hT (fun _ : Fin n => 0)]
  have hd : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal
      (∏ i : Fin n, gaussianPDFReal 0 T (z i))) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_prod _ (fun i hi =>
      (measurable_gaussianPDFReal 0 T).comp (measurable_pi_apply i))
  apply (integrable_withDensity_iff_integrable_smul' hd
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  convert hweighted using 1
  funext z
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i hi =>
    gaussianPDFReal_nonneg 0 T (z i))), smul_eq_mul, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  ring

/-- Centered endpoint evaluation under the free compact kernel is the product
of centered Gaussian laws, by `brownianChamberPathsKernel_apply` and
`DL.standardWienerPathLaw_isBrownian`. -/
theorem brownianChamberPathsKernel_centered_endpoint {n : ℕ} (T : ℝ≥0)
    (x : Fin n → ℝ) :
    (brownianChamberPathsKernel n T x).map
      (fun p i => brownianChamberEndpoint T p i - x i) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 T) := by
  classical
  -- Rewrite compact paths as a map of independent Wiener rows.
  have hpath : Measurable (fun (w : Fin n → C(ℝ≥0, ℝ)) i =>
      brownianChamberPath T (x i) (w i)) :=
    (continuous_brownianChamberPaths_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hend : Measurable (fun (p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) i =>
      brownianChamberEndpoint T p i - x i) := by
    apply Measurable.of_eval
    intro i
    exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).sub_const _
  have hfree : brownianChamberPathsKernel n T x =
      (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (fun w i => brownianChamberPath T (x i) (w i)) := by
    rw [brownianChamberPathsKernel_apply]
    symm
    apply Measure.pi_map_pi
    intro i
    exact ((continuous_brownianChamberPath_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hfree, Measure.map_map hend hpath]
  -- Each terminal Wiener evaluation has the centered Gaussian law.
  have heq : (fun (w : Fin n → C(ℝ≥0, ℝ)) i =>
      brownianChamberEndpoint T (fun i => brownianChamberPath T (x i) (w i)) i - x i) =
      (fun w i => w i T) := by
    funext w i
    change x i + w i T - x i = w i T
    ring
  change (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
    (fun w i => brownianChamberEndpoint T (fun i => brownianChamberPath T (x i) (w i)) i - x i) = _
  rw [heq]
  change (Measure.pi (fun _ : Fin n => (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))).map
    (fun w i => w i T) = _
  rw [Measure.pi_map_pi (fun _ => (ContinuousMap.measurable_eval T).aemeasurable)]
  congr 1
  funext i
  exact DL.standardWienerPathLaw_isBrownian.toIsPreBrownianReal.hasLaw_eval T |>.map_eq

/-- The centered terminal envelope is integrable for the actual free compact
path kernel, by `brownianChamberPathsKernel_centered_endpoint` and
`integrable_centered_gaussian_exponential_polynomial`. -/
theorem integrable_brownianChamberPathsKernel_centered_envelope {n : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (b : ℝ) (k : ℕ) :
    Integrable (fun p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) => ∏ i : Fin n,
      Real.exp (b * |brownianChamberEndpoint T p i - x i|) *
        (1 + |brownianChamberEndpoint T p i - x i|) ^ k)
      (brownianChamberPathsKernel n T x) := by
  classical
  -- Transfer the Gaussian envelope through centered terminal evaluation.
  have hf : Continuous (fun z : Fin n → ℝ => ∏ i : Fin n,
      Real.exp (b * |z i|) * (1 + |z i|) ^ k) := by fun_prop
  have he : Measurable (fun (p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) i =>
      brownianChamberEndpoint T p i - x i) := by
    apply Measurable.of_eval
    intro i
    exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).sub_const _
  apply (integrable_map_measure hf.aestronglyMeasurable he.aemeasurable).mp
  rw [brownianChamberPathsKernel_centered_endpoint]
  exact integrable_centered_gaussian_exponential_polynomial hT b k

/-- At a fixed terminal point the drifted survival density tends to the
Vandermonde ratio, by `tendsto_drift_gap_ratio` and continuity of `Real.exp`. -/
theorem tendsto_equispaced_drift_terminal_weight {n : ℕ} (T : ℝ≥0)
    {x : Fin n → ℝ} (hx : StrictMono x) (y : Fin n → ℝ) :
    Tendsto (fun r : ℝ =>
      Real.exp (∑ i : Fin n, (r * (i : ℝ) * (y i - x i) -
        (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) *
      ((∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (y j - y i)))) /
        (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))))))
      (𝓝[>] 0) (𝓝 ((Matrix.vandermonde y).det / (Matrix.vandermonde x).det)) := by
  classical
  -- The exponential tilt tends to one as each drift coefficient vanishes.
  have hc : Continuous (fun r : ℝ =>
      Real.exp (∑ i : Fin n, (r * (i : ℝ) * (y i - x i) -
        (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2))) := by fun_prop
  have ht : Tendsto (fun r : ℝ =>
      Real.exp (∑ i : Fin n, (r * (i : ℝ) * (y i - x i) -
        (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2))) (𝓝[>] 0) (𝓝 1) := by
    have h := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa using h
  -- Multiply by the checked survival-product ratio limit.
  simpa only [one_mul] using ht.mul (tendsto_drift_gap_ratio hx y)

/-- The drifted terminal weight has an eventual centered Gaussian envelope,
by `eventually_drift_gap_ratio_upper`,
`equispaced_drift_exponential_le_centered`, and
`abs_vandermonde_add_le_coordinate_powers`. -/
theorem eventually_equispaced_drift_terminal_weight_le {n : ℕ}
    (T : ℝ≥0) {x : Fin n → ℝ} (hx : StrictMono x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : Fin n → ℝ, StrictMono y →
      Real.exp (∑ i : Fin n, (r * (i : ℝ) * (y i - x i) -
        (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) *
      ((∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (y j - y i)))) /
        (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x j - x i))))) ≤
      (∏ i : Fin n, Real.exp ((n : ℝ) * |y i - x i|)) *
        (((∏ i : Fin n, (1 + |x i|) ^ (2 * n)) *
          (∏ i : Fin n, (1 + |y i - x i|) ^ (2 * n))) /
          ((Matrix.vandermonde x).det / 2)) := by
  classical
  -- Restrict to a positive drift interval where the gap-ratio bound holds.
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall, eventually_drift_gap_ratio_upper hx] with r hr hr1
    hratio
  intro y hy
  have hhalf : 0 < (Matrix.vandermonde x).det / 2 := by
    have h := vandermonde_det_pos_of_strictMono x hx
    positivity
  have hv : (Matrix.vandermonde y).det ≤
      (∏ i : Fin n, (1 + |x i|) ^ (2 * n)) *
        (∏ i : Fin n, (1 + |y i - x i|) ^ (2 * n)) := by
    have h := abs_vandermonde_add_le_coordinate_powers x (fun i => y i - x i)
    have heq : (fun i => x i + (y i - x i)) = y := by
      funext i
      ring
    rw [heq] at h
    exact (le_abs_self _).trans h
  have hexp := equispaced_drift_exponential_le_centered T (fun i => y i - x i) hr.le hr1
  have hprod : 0 ≤ ∏ i : Fin n, Real.exp ((n : ℝ) * |y i - x i|) :=
    Finset.prod_nonneg (fun i hi => (Real.exp_pos _).le)
  have hq : 0 ≤ (Matrix.vandermonde y).det / ((Matrix.vandermonde x).det / 2) :=
    div_nonneg (vandermonde_det_pos_of_strictMono y hy).le hhalf.le
  -- Apply the ratio and exponential bounds, then translate the Vandermonde.
  calc
    _ ≤ (∏ i : Fin n, Real.exp ((n : ℝ) * |y i - x i|)) *
        ((Matrix.vandermonde y).det / ((Matrix.vandermonde x).det / 2)) :=
      (mul_le_mul_of_nonneg_left (hratio y hy) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hexp hq)
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv hhalf.le) hprod

/-- An integrable majorant on the actual free compact path law for the
eventual drifted weight, by `eventually_equispaced_drift_terminal_weight_le`
and `integrable_brownianChamberPathsKernel_centered_envelope`. -/
theorem equispaced_drift_terminal_integrable_majorant {n : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x : BrownianChamber n) :
    ∃ M : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) → ℝ,
      Integrable M (brownianChamberPathsKernel n T x.val) ∧
      (∀ p, 0 ≤ M p) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ brownianChamberSurvival T,
        Real.exp (∑ i : Fin n, (r * (i : ℝ) * (brownianChamberEndpoint T p i - x.val i) -
          (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) *
        ((∏ j, ∏ i ∈ Finset.Iio j,
          (1 - Real.exp (-r * (brownianChamberEndpoint T p j - brownianChamberEndpoint T p i)))) /
          (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x.val j - x.val i))))) ≤ M p := by
  classical
  let C : ℝ := (∏ i : Fin n, (1 + |x.val i|) ^ (2 * n)) /
    ((Matrix.vandermonde x.val).det / 2)
  let M : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) → ℝ := fun p => C * ∏ i : Fin n,
    (Real.exp ((n : ℝ) * |brownianChamberEndpoint T p i - x.val i|) *
      (1 + |brownianChamberEndpoint T p i - x.val i|) ^ (2 * n))
  have hC : 0 ≤ C := by
    dsimp [C]
    have hx := vandermonde_det_pos_of_strictMono x.val x.property
    positivity
  -- Integrability follows from the centered terminal Gaussian envelope.
  refine ⟨M, (integrable_brownianChamberPathsKernel_centered_envelope T hT x.val n (2 *
      n)).const_mul
    C, ?_, ?_⟩
  · intro p
    apply mul_nonneg hC
    exact Finset.prod_nonneg (fun i hi => by positivity)
  -- A surviving path has a strictly ordered terminal vector.
  filter_upwards [eventually_equispaced_drift_terminal_weight_le T x.property] with r hr
  intro p hp
  have hy : StrictMono (brownianChamberEndpoint T p) := hp ⟨T, T.val_nonneg, le_rfl⟩
  have hb := hr (brownianChamberEndpoint T p) hy
  convert hb using 1
  dsimp [M, C]
  rw [Finset.prod_mul_distrib]
  ring

/-- The actual conditioned-prefix test integral is the killed free integral
of the terminal weight, by `equispaced_drift_conditioned_prefix_density`. -/
theorem equispaced_drift_conditioned_prefix_test {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : BrownianChamber n) (r : ℝ) (hr : 0 < r)
    (f : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) → ℝ) :
    let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
    let S := {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))}
    let Q := (ProbabilityTheory.cond (DL.brownianRowLaw n) S).map
      (fun w i => brownianChamberPath T (x.val i) (w i) +
        ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩)
    Integrable f Q → Integrable f Q ∧
    IntegrableOn (fun p => f p * (Real.exp (∑ i : Fin n,
      (r * (i : ℝ) * (brownianChamberEndpoint T p i - x.val i) -
        (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) *
      ((∏ j, ∏ i ∈ Finset.Iio j,
        (1 - Real.exp (-r * (brownianChamberEndpoint T p j - brownianChamberEndpoint T p i)))) /
        (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x.val j - x.val i)))))))
      (brownianChamberSurvival T) (brownianChamberPathsKernel n T x.val) ∧
    (∫ p, f p ∂((ProbabilityTheory.cond (DL.brownianRowLaw n) S).map
      (fun w i => brownianChamberPath T (x.val i) (w i) +
        ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩))) =
    ∫ p in brownianChamberSurvival T,
      f p * (Real.exp (∑ i : Fin n, (r * (i : ℝ) * (brownianChamberEndpoint T p i - x.val i) -
        (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) *
        ((∏ j, ∏ i ∈ Finset.Iio j,
          (1 - Real.exp (-r * (brownianChamberEndpoint T p j - brownianChamberEndpoint T p i)))) /
          (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x.val j - x.val i))))))
      ∂(brownianChamberPathsKernel n T x.val) := by
  classical
  intro ξ S Q hf
  have hf' := hf
  dsimp [Q, ξ, S] at hf'
  rw [equispaced_drift_conditioned_prefix_density T hT x r hr,
    withDensity_indicator (show MeasurableSet (brownianChamberSurvival (n := n) T) from
      measurableSet_ordered_paths)] at hf'
  let U := brownianChamberEndpoint (n := n) T
  let A := fun p => Real.exp (∑ i : Fin n, (r * (i : ℝ) * (U p i - x.val i) -
    (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2))
  let G := fun y : Fin n → ℝ => ∏ j, ∏ i ∈ Finset.Iio j,
    (1 - Real.exp (-r * (y j - y i)))
  have hU : Measurable U := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hA : Measurable A := by
    dsimp [A]
    apply Real.continuous_exp.measurable.comp
    exact Finset.measurable_sum _ (fun i hi =>
      ((((measurable_pi_apply i).comp hU).sub_const _).const_mul _).sub_const _)
  have hG : Measurable G := by
    dsimp [G]
    apply Finset.measurable_prod
    intro j hj
    apply Finset.measurable_prod
    intro i hi
    exact measurable_const.sub (Real.continuous_exp.measurable.comp
      (((measurable_pi_apply j).sub (measurable_pi_apply i)).const_mul _))
  have hden : ENNReal.ofReal (G x.val) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (equispaced_drift_product_pos x.property hr))
  have hd : Measurable (fun p => ENNReal.ofReal (A p) * ENNReal.ofReal (G (U p)) /
      ENNReal.ofReal (G x.val)) := (hA.ennreal_ofReal.mul ((hG.comp hU).ennreal_ofReal)).div_const _
  have htop : ∀ᵐ p ∂((brownianChamberPathsKernel n T x.val).restrict (brownianChamberSurvival T)),
      ENNReal.ofReal (A p) * ENNReal.ofReal (G (U p)) / ENNReal.ofReal (G x.val) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.div_lt_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hden)
  have hpoint : (fun p => (ENNReal.ofReal (A p) * ENNReal.ofReal (G (U p)) /
      ENNReal.ofReal (G x.val)).toReal • f p) =ᵐ[(brownianChamberPathsKernel n T x.val).restrict
        (brownianChamberSurvival T)]
      (fun p => f p * (A p * (G (U p) / G x.val))) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (brownianChamberSurvival (n := n) T)
      from measurableSet_ordered_paths)] with p hp
    have hy : StrictMono (U p) := hp ⟨T, T.val_nonneg, le_rfl⟩
    have hgap : 0 ≤ G (U p) := (equispaced_drift_product_pos hy hr).le
    have hgapx : 0 ≤ G x.val := (equispaced_drift_product_pos x.property hr).le
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hgap, ENNReal.toReal_ofReal hgapx, smul_eq_mul]
    dsimp [A, G, U]
    ring
  -- The density theorem transfers integrability and the integral together.
  refine ⟨hf, ?_, ?_⟩
  · exact ((integrable_withDensity_iff_integrable_smul' hd htop).1 hf').congr hpoint
  · rw [equispaced_drift_conditioned_prefix_density T hT x r hr,
      withDensity_indicator (show MeasurableSet (brownianChamberSurvival (n := n) T) from
        measurableSet_ordered_paths)]
    change (∫ p, f p ∂((brownianChamberPathsKernel n T x.val).restrict (brownianChamberSurvival
      T)).withDensity
      (fun p => ENNReal.ofReal (A p) * ENNReal.ofReal (G (U p)) / ENNReal.ofReal (G x.val))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hd htop]
    exact integral_congr_ae hpoint

/-- The Doob path-law test integral is the killed free integral weighted by
the Vandermonde ratio, by `brownianChamberDoobPathLaw`. -/
theorem brownianChamberDoobPathLaw_test {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) (f : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) → ℝ) :
    Integrable f (brownianChamberDoobPathLaw T x) →
    Integrable f (brownianChamberDoobPathLaw T x) ∧
    IntegrableOn (fun p => f p * ((Matrix.vandermonde (brownianChamberEndpoint T p)).det /
      (Matrix.vandermonde x.val).det)) (brownianChamberSurvival T)
      (brownianChamberPathsKernel n T x.val) ∧
    (∫ p, f p ∂brownianChamberDoobPathLaw T x) =
      ∫ p in brownianChamberSurvival T, f p *
        ((Matrix.vandermonde (brownianChamberEndpoint T p)).det /
          (Matrix.vandermonde x.val).det) ∂(brownianChamberPathsKernel n T x.val) := by
  classical
  intro hf
  have hU : Measurable (brownianChamberEndpoint (n := n) T) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hV : Measurable (fun (p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) => (Matrix.vandermonde
    (brownianChamberEndpoint T p)).det /
      (Matrix.vandermonde x.val).det) := by
    apply Measurable.div_const
    simp only [Matrix.det_vandermonde]
    exact Finset.measurable_prod _ (fun i hi => Finset.measurable_prod _ (fun j hj =>
      ((measurable_pi_apply j).comp hU).sub ((measurable_pi_apply i).comp hU)))
  have hpoint : (fun p => (ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T p)).det /
      (Matrix.vandermonde x.val).det)).toReal • f p) =ᵐ[(brownianChamberPathsKernel n T
          x.val).restrict
        (brownianChamberSurvival T)]
      (fun p => f p * ((Matrix.vandermonde (brownianChamberEndpoint T p)).det / (Matrix.vandermonde
        x.val).det)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (brownianChamberSurvival (n := n) T)
      from measurableSet_ordered_paths)] with p hp
    have hy : StrictMono (brownianChamberEndpoint T p) := hp ⟨T, T.val_nonneg, le_rfl⟩
    rw [ENNReal.toReal_ofReal (div_nonneg (vandermonde_det_pos_of_strictMono _ hy).le
      (vandermonde_det_pos_of_strictMono _ x.property).le), smul_eq_mul, mul_comm]
  -- The finite Doob density transfers both integrability and the integral.
  have ht : ∀ᵐ p ∂((brownianChamberPathsKernel n T x.val).restrict (brownianChamberSurvival T)),
      ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T p)).det / (Matrix.vandermonde
        x.val).det) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  refine ⟨hf, ?_, ?_⟩
  · rw [brownianChamberDoobPathLaw] at hf
    exact ((integrable_withDensity_iff_integrable_smul' hV.ennreal_ofReal ht).1 hf).congr hpoint
  · rw [brownianChamberDoobPathLaw, integral_withDensity_eq_integral_toReal_smul hV.ennreal_ofReal
    ht]
    exact integral_congr_ae hpoint

/-- Bounded continuous tests of the actual all-time conditioned prefix
converge to the fixed-start Doob path law, by
`equispaced_drift_terminal_integrable_majorant` and
`equispaced_drift_conditioned_prefix_zero`. -/
theorem tendsto_equispaced_drift_conditioned_prefix_test {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) (f : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) →ᵇ ℝ) :
    (∀ r : ℝ, 0 < r →
      let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
      let S := {w : Fin n → C(ℝ≥0, ℝ) |
        ∀ t : ℝ≥0, StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))}
      Integrable f ((ProbabilityTheory.cond (DL.brownianRowLaw n) S).map
        (fun w i => brownianChamberPath T (x.val i) (w i) +
          ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩))) ∧
    Integrable f (brownianChamberDoobPathLaw T x) ∧
    Tendsto (fun r : ℝ =>
      let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
      let S := {w : Fin n → C(ℝ≥0, ℝ) |
        ∀ t : ℝ≥0, StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))}
      ∫ p, f p ∂((ProbabilityTheory.cond (DL.brownianRowLaw n) S).map
        (fun w i => brownianChamberPath T (x.val i) (w i) +
          ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩)))
      (𝓝[>] 0) (𝓝 (∫ p, f p ∂brownianChamberDoobPathLaw T x)) := by
  -- The conditioned law and the Doob law are probability measures.
  have hi (r : ℝ) (hr : 0 < r) :
      let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
      let S := {w : Fin n → C(ℝ≥0, ℝ) |
        ∀ t : ℝ≥0, StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))}
      Integrable f ((ProbabilityTheory.cond (DL.brownianRowLaw n) S).map
        (fun w i => brownianChamberPath T (x.val i) (w i) +
          ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩)) := by
    let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
    let S := {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, StrictMono (fun i => x.val i + w i t + ξ i * (t : ℝ))}
    have hp := cond_isProbabilityMeasure (equispaced_drift_survival_mass_ne_zero x.val x.property r
        hr)
    have hm := measurable_drift_prefix T x.val ξ
    let : IsProbabilityMeasure (ProbabilityTheory.cond (DL.brownianRowLaw n) S) := hp
    let : IsProbabilityMeasure ((ProbabilityTheory.cond (DL.brownianRowLaw n) S).map _) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
    exact BoundedContinuousFunction.integrable (μ := (ProbabilityTheory.cond (DL.brownianRowLaw n)
      S).map
      (fun w i => brownianChamberPath T (x.val i) (w i) +
        ⟨fun u => ξ i * u.val, continuous_const.mul continuous_subtypeVal⟩)) f
  have hd : Integrable f (brownianChamberDoobPathLaw T x) := by
    let : IsProbabilityMeasure (brownianChamberDoobPathLaw T x) :=
      ⟨brownianChamberDoobPathLaw_mass T x⟩
    exact BoundedContinuousFunction.integrable (μ := brownianChamberDoobPathLaw T x) f
  refine ⟨hi, hd, ?_⟩
  by_cases hzero : T = 0
  · -- At zero time the two path laws are exactly equal.
    subst T
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only
    rw [equispaced_drift_conditioned_prefix_zero x r hr]
  · -- At positive time identify both test integrals with the weighted integrals.
    have hT : (0 : ℝ) < T := by
      exact_mod_cast (pos_iff_ne_zero.mpr hzero : (0 : ℝ≥0) < T)
    let B := ‖f‖
    have hB : 0 ≤ B := norm_nonneg _
    have hb (p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) : |f p| ≤ B := by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm p
    have hf : Continuous f := f.continuous
    -- Dominate the terminal weights on surviving paths and pass to the limit.
    have hw :
      Tendsto (fun r : ℝ => ∫ p in brownianChamberSurvival T,
        f p * (Real.exp (∑ i : Fin n, (r * (i : ℝ) * (brownianChamberEndpoint T p i - x.val i) -
          (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) *
          ((∏ j, ∏ i ∈ Finset.Iio j,
            (1 - Real.exp (-r * (brownianChamberEndpoint T p j - brownianChamberEndpoint T p i)))) /
            (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x.val j - x.val i))))))
        ∂(brownianChamberPathsKernel n T x.val))
        (𝓝[>] 0)
        (𝓝 (∫ p in brownianChamberSurvival T, f p *
          ((Matrix.vandermonde (brownianChamberEndpoint T p)).det /
            (Matrix.vandermonde x.val).det) ∂(brownianChamberPathsKernel n T x.val))) := by
      classical
      let K := brownianChamberPathsKernel n T x.val
      let H := brownianChamberSurvival (n := n) T
      let F := fun (r : ℝ) (p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) =>
        Real.exp (∑ i : Fin n, (r * (i : ℝ) * (brownianChamberEndpoint T p i - x.val i) -
          (r * (i : ℝ)) ^ 2 * (T : ℝ) / 2)) *
        ((∏ j, ∏ i ∈ Finset.Iio j,
          (1 - Real.exp (-r * (brownianChamberEndpoint T p j - brownianChamberEndpoint T p i)))) /
          (∏ j, ∏ i ∈ Finset.Iio j, (1 - Real.exp (-r * (x.val j - x.val i)))))
      let L := fun p : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
        (Matrix.vandermonde (brownianChamberEndpoint T p)).det / (Matrix.vandermonde x.val).det
      obtain ⟨M, hMI, _, hMb⟩ := equispaced_drift_terminal_integrable_majorant T hT x
      have he : Measurable (brownianChamberEndpoint (n := n) T) :=
        Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
      have hF (r : ℝ) : Measurable (F r) := by
        dsimp [F]
        apply Measurable.mul
        · apply Real.continuous_exp.measurable.comp
          exact Finset.measurable_sum _ (fun i hi =>
            ((((measurable_pi_apply i).comp he).sub_const _).const_mul _).sub_const _)
        · apply Measurable.div_const
          apply Finset.measurable_prod
          intro j hj
          apply Finset.measurable_prod
          intro i hi
          exact measurable_const.sub (Real.continuous_exp.measurable.comp
            (((((measurable_pi_apply j).comp he).sub ((measurable_pi_apply i).comp he))).const_mul
              _))
      -- Dominate the bounded test by the integrable terminal envelope.
      change Tendsto (fun r => ∫ p, f p * F r p ∂K.restrict H) _
        (𝓝 (∫ p, f p * L p ∂K.restrict H))
      apply tendsto_integral_filter_of_dominated_convergence (fun p => B * M p)
      · exact Filter.Eventually.of_forall (fun r => (hf.measurable.mul (hF r)).aestronglyMeasurable)
      · filter_upwards [self_mem_nhdsWithin, hMb] with r hr hbr
        filter_upwards [ae_restrict_mem (show MeasurableSet H from measurableSet_ordered_paths)]
          with p hp
        have hy : StrictMono (brownianChamberEndpoint T p) := hp ⟨T, T.val_nonneg, le_rfl⟩
        have hn : 0 ≤ F r p := by
          apply mul_nonneg (Real.exp_pos _).le
          exact div_nonneg ((equispaced_drift_product_pos hy hr).le)
            ((equispaced_drift_product_pos x.property hr).le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
        exact mul_le_mul (hb p) (hbr p hp) hn hB
      · exact (hMI.const_mul B).integrableOn
      · filter_upwards [] with p
        exact (tendsto_const_nhds.mul (tendsto_equispaced_drift_terminal_weight T x.property
          (brownianChamberEndpoint T p)))
    rw [(brownianChamberDoobPathLaw_test T x f hd).2.2]
    refine hw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (equispaced_drift_conditioned_prefix_test T hT x r hr f (hi r hr)).2.2.symm

/-- As the equally spaced positive drift tends to zero, the actual all-time
conditioned compact prefix converges weakly to the fixed-start Doob path law,
by `tendsto_equispaced_drift_conditioned_prefix_test` and the bounded
continuous characterization of weak convergence (Biane–Bougerol–O’Connell
§§5.1–5.2). -/
theorem tendsto_equispaced_drift_conditioned_prefix {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) :
    let P : {r : ℝ // 0 < r} → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) := fun r =>
      ⟨(ProbabilityTheory.cond (DL.brownianRowLaw n)
        {w : Fin n → C(ℝ≥0, ℝ) | ∀ t : ℝ≥0,
          StrictMono (fun i => x.val i + w i t + (r.val * (i : ℝ)) * (t : ℝ))}).map
        (fun w i => brownianChamberPath T (x.val i) (w i) +
          ⟨fun u => (r.val * (i : ℝ)) * u.val, continuous_const.mul continuous_subtypeVal⟩), by
            have hp := cond_isProbabilityMeasure
              (equispaced_drift_survival_mass_ne_zero x.val x.property r.val r.property)
            apply (Measure.isProbabilityMeasure_map_iff ?_).2 hp
            exact (measurable_drift_prefix T x.val (fun i => r.val * (i : ℝ))).aemeasurable⟩
    Tendsto P (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (⟨brownianChamberDoobPathLaw T x,
        ⟨brownianChamberDoobPathLaw_mass T x⟩⟩ : ProbabilityMeasure _)) := by
  intro P
  -- Apply the bounded continuous characterization to the actual test limit.
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact (tendsto_equispaced_drift_conditioned_prefix_test T x f).2.2.comp tendsto_comap

end PathLaws
