/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntrance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathConsistency
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.Provider.MaximumMoment

/-! # Moments of the Brownian chamber entrance window -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The scalar Wiener maximum has every positive natural moment, by
`brownian_sup_moment_le_two_mul_terminal_moment_provider` and
`DL.standardWienerPathLaw_isBrownian`. -/
theorem standardWienerPathLaw_sup_pow_integrable (k : ℕ) :
    Integrable (fun w : C(ℝ≥0, ℝ) => ‖w.restrict (Set.Icc 0 (1 : ℝ≥0))‖ ^ (k + 1))
      (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  -- Apply the Brownian maximum moment estimate at natural order k + 1.
  have h := (brownian_sup_moment_le_two_mul_terminal_moment_provider
    DL.standardWienerPathLaw DL.standardWienerPathLaw_isBrownian 1 (by norm_num)
    ((k + 1 : ℕ) : ℝ) (by positivity)).2.1
  simpa only [Real.rpow_natCast] using h

/-- The iterated entrance-window first moment vanishes in rank zero, using
`brownianChamberEntranceMeasure` and `brownianChamberDoobPathLaw`. -/
theorem brownianChamberEntrance_unit_moment_zero :
    (∫⁻ x, ∫⁻ X, ENNReal.ofReal (‖X‖) ∂(brownianChamberDoobPathLaw 1 x)
      ∂(brownianChamberEntranceMeasure 0 1)) < ⊤ := by
  -- The empty row product has only the zero path.
  have h (X : Fin 0 → C(Set.Icc (0 : ℝ) (1 : ℝ≥0), ℝ)) : X = 0 :=
    Subsingleton.elim _ _
  simp only [h, norm_zero, ENNReal.ofReal_zero, lintegral_zero]
  exact ENNReal.coe_lt_top

/-- The terminal Vandermonde is bounded by coordinate polynomial powers, by
`Matrix.det_vandermonde` and `ordered_pair_product_le_coordinate_powers`. -/
theorem abs_vandermonde_le_coordinate_powers {n : ℕ} (y : Fin n → ℝ) :
    |(Matrix.vandermonde y).det| ≤ ∏ i : Fin n, (1 + |y i|) ^ (2 * n) := by
  classical
  -- Bound each gap, then collect the factors by coordinate.
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  calc
    _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((1 + |y i|) * (1 + |y j|)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact abs_nonneg _
      · intro i hi
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun j hj => abs_nonneg _)
          (fun j hj => abs_sub_le_one_add_abs_mul (y i) (y j))
    _ ≤ _ := ordered_pair_product_le_coordinate_powers _ (fun i => by linarith [abs_nonneg (y i)])

/-- Every polynomial power of one plus the scalar Wiener maximum is integrable,
by `standardWienerPathLaw_sup_pow_integrable`. -/
theorem standardWienerPathLaw_one_add_sup_pow_integrable (k : ℕ) :
    Integrable (fun w : C(ℝ≥0, ℝ) => (1 + ‖w.restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ k)
      (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  -- Expand the power and integrate each of its finitely many moments.
  have hm (j : ℕ) : Integrable
      (fun w : C(ℝ≥0, ℝ) => ‖w.restrict (Set.Icc 0 (1 : ℝ≥0))‖ ^ j)
      (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
    cases j with
    | zero => simpa only [pow_zero] using
        (integrable_const (1 : ℝ) : Integrable (fun _ : C(ℝ≥0, ℝ) => (1 : ℝ))
          (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))
    | succ j => exact standardWienerPathLaw_sup_pow_integrable j
  have hs : Integrable (fun w : C(ℝ≥0, ℝ) => ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * ‖w.restrict (Set.Icc 0 (1 : ℝ≥0))‖ ^ (k - j))
      (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
    integrable_finsetSum _ (fun j _ => (hm (k - j)).const_mul _)
  convert hs using 1
  funext w
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [one_pow, one_mul]
  ring

/-- Independent Wiener rows have an integrable product polynomial envelope, by
`standardWienerPathLaw_one_add_sup_pow_integrable` and `Integrable.fintype_prod`. -/
theorem standardWienerPathLaw_product_sup_envelope_integrable (n k : ℕ) :
    Integrable (fun w : Fin n → C(ℝ≥0, ℝ) =>
      ∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ k)
      (Measure.pi (fun _ : Fin n => (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))) := by
  -- Separate the independent factors and apply the scalar moment bound.
  exact Integrable.fintype_prod (fun _ => standardWienerPathLaw_one_add_sup_pow_integrable k)

/-- The joint Gaussian-start and independent-Wiener polynomial envelope is
integrable, by `integrable_product_gaussian_polynomial_envelope` and
`standardWienerPathLaw_product_sup_envelope_integrable`. -/
theorem gaussian_wiener_product_envelope_integrable (n k : ℕ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → C(ℝ≥0, ℝ)) =>
      (∏ i : Fin n, gaussianPDFReal 0 1 (p.1 i) * (1 + |p.1 i|) ^ k) *
      (∏ i : Fin n, (1 + ‖(p.2 i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ k))
      ((volume : Measure (Fin n → ℝ)).prod
        (Measure.pi (fun _ : Fin n => (DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))))) := by
  -- Separate the Gaussian start from the independent Wiener rows.
  exact (integrable_product_gaussian_polynomial_envelope (n := n) (t := 1) (by norm_num) k).mul_prod
    (standardWienerPathLaw_product_sup_envelope_integrable n k)

/-- On the ordered chamber the initial Vandermonde cancels in the product of
`brownianChamberEntranceMeasure`'s density and `brownianChamberDoobPathLaw`'s
terminal tilt. -/
theorem brownianChamber_entrance_doob_density_cancel {n : ℕ}
    (x : BrownianChamber n) (y : Fin n → ℝ) :
    ((∏ j : Fin n, gaussianPDFReal 0 1 (x.val j)) *
      (Matrix.vandermonde x.val).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (x.val j - x.val i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ))))) *
      ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det) =
    (∏ j : Fin n, gaussianPDFReal 0 1 (x.val j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (x.val j - x.val i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))) *
      (Matrix.vandermonde y).det := by
  -- Strict ordering makes the initial determinant nonzero, so it cancels.
  have hx : (Matrix.vandermonde x.val).det ≠ 0 :=
    ne_of_gt (vandermonde_det_pos_of_strictMono x.val x.property)
  field_simp

/-- The compact shifted rows are controlled by the sum of their starting
magnitudes and scalar sup norms, using `brownianChamberPath`. -/
theorem brownianChamberPath_norm_le_sum {n : ℕ} (x : Fin n → ℝ)
    (w : Fin n → C(ℝ≥0, ℝ)) :
    ‖fun i => brownianChamberPath 1 (x i) (w i)‖ ≤
      ∑ i : Fin n, (|x i| + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) := by
  -- Each shifted row is bounded pointwise by its start and its Wiener maximum.
  have hrow (i : Fin n) : ‖brownianChamberPath 1 (x i) (w i)‖ ≤
      |x i| + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro u
    change |x i + w i ⟨u.val, u.property.1⟩| ≤ _
    calc
      _ ≤ |x i| + |w i ⟨u.val, u.property.1⟩| := abs_add_le _ _
      _ ≤ _ := by
        gcongr
        exact ContinuousMap.norm_coe_le_norm
          ((w i).restrict (Set.Icc 0 (1 : ℝ≥0))) ⟨⟨u.val, u.property.1⟩, ⟨bot_le,
              by exact_mod_cast u.property.2⟩⟩
  -- The maximum of finitely many rows is no larger than their nonnegative sum.
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i hi => by positivity))).2
  intro i
  exact (hrow i).trans (Finset.single_le_sum (f := fun j : Fin n => |x j| + ‖(w j).restrict (Set.Icc
    0 (1 : ℝ≥0))‖) (fun j hj => by positivity) (Finset.mem_univ i))

/-- A shifted terminal Vandermonde is bounded by the start and Wiener sup-norm
polynomial factors, using `abs_vandermonde_le_coordinate_powers`. -/
theorem brownianChamberPath_endpoint_vandermonde_bound {n : ℕ}
    (x : Fin n → ℝ) (w : Fin n → C(ℝ≥0, ℝ)) :
    |(Matrix.vandermonde (brownianChamberEndpoint 1
      (fun i => brownianChamberPath 1 (x i) (w i)))).det| ≤
      (∏ i : Fin n, (1 + |x i|) ^ (2 * n)) *
      (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n)) := by
  -- Bound each terminal coordinate using the scalar maximum.
  have hcoord (i : Fin n) :
      1 + |brownianChamberEndpoint 1 (fun i => brownianChamberPath 1 (x i) (w i)) i| ≤
        (1 + |x i|) * (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) := by
    have hw : |w i 1| ≤ ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖ :=
      ContinuousMap.norm_coe_le_norm ((w i).restrict (Set.Icc 0 (1 : ℝ≥0)))
        ⟨1, ⟨bot_le, le_rfl⟩⟩
    have ha : |x i + w i 1| ≤ |x i| + |w i 1| := abs_add_le _ _
    change 1 + |x i + w i 1| ≤ _
    nlinarith [abs_nonneg (x i), norm_nonneg ((w i).restrict (Set.Icc 0 (1 : ℝ≥0)))]
  -- Multiply the coordinate bounds and separate the two products.
  calc
    _ ≤ ∏ i : Fin n, (1 + |brownianChamberEndpoint 1
        (fun i => brownianChamberPath 1 (x i) (w i)) i|) ^ (2 * n) :=
      abs_vandermonde_le_coordinate_powers _
    _ ≤ ∏ i : Fin n, ((1 + |x i|) *
        (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖)) ^ (2 * n) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        exact pow_le_pow_left₀ (by positivity) (hcoord i) _
    _ = _ := by simp only [mul_pow, Finset.prod_mul_distrib]

/-- Nonnegative measurable tests of the literal compact Doob law are Wiener-row
integrals over survival, by `brownianChamberPathsKernel_apply` and
`brownianChamberDoobPathLaw`. -/
theorem brownianChamberDoobPathLaw_lintegral {n : ℕ} (T : ℝ≥0)
    (x : BrownianChamber n) (f : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ X, f X ∂brownianChamberDoobPathLaw T x =
      ∫⁻ w in {w : Fin n → C(ℝ≥0, ℝ) |
          (fun i => brownianChamberPath T (x.val i) (w i)) ∈ brownianChamberSurvival T},
        ENNReal.ofReal ((Matrix.vandermonde (fun i => x.val i + w i T)).det /
          (Matrix.vandermonde x.val).det) *
        f (fun i => brownianChamberPath T (x.val i) (w i)) ∂(DL.brownianRowLaw n) := by
  let F := fun (w : Fin n → C(ℝ≥0, ℝ)) i => brownianChamberPath T (x.val i) (w i)
  have hF : Measurable F := (continuous_brownianChamberPaths_joint T).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hc (i : Fin n) : Measurable (brownianChamberPath T (x.val i)) :=
    (continuous_brownianChamberPath_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hv : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
      ENNReal.ofReal ((Matrix.vandermonde (brownianChamberEndpoint T X)).det /
        (Matrix.vandermonde x.val).det)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
      X i ⟨T, T.val_nonneg, le_rfl⟩ ^ (j : ℕ))
    fun_prop
  have hS : MeasurableSet (brownianChamberSurvival (n := n) T) :=
    measurableSet_ordered_paths
  -- Expand the tilt and pull the restricted integral through the compact map.
  rw [brownianChamberDoobPathLaw, lintegral_withDensity_eq_lintegral_mul _ hv hf,
    brownianChamberPathsKernel_apply, ← Measure.pi_map_pi (fun i => (hc i).aemeasurable),
    Measure.restrict_map hF hS,
    lintegral_map (hv.mul hf) hF]
  rfl

/-- Multiplying the literal first moment by the entrance density cancels the
initial determinant, by `brownianChamberDoobPathLaw_lintegral` and
`brownianChamber_entrance_doob_density_cancel`. -/
theorem brownianChamberEntrance_density_mul_first_moment {n : ℕ}
    (x : BrownianChamber n) :
    ENNReal.ofReal (((∏ j : Fin n, gaussianPDFReal 0 1 (x.val j)) *
      (Matrix.vandermonde x.val).det) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (x.val j - x.val i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ))))) *
      (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw 1 x) =
    ∫⁻ w in {w : Fin n → C(ℝ≥0, ℝ) |
        (fun i => brownianChamberPath 1 (x.val i) (w i)) ∈ brownianChamberSurvival 1},
      ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 1 (x.val j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x.val j - x.val i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))) *
        (Matrix.vandermonde (fun i => x.val i + w i 1)).det) *
      ENNReal.ofReal ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖
        ∂(DL.brownianRowLaw n) := by
  -- Expand the literal compact law before moving the finite density inside.
  rw [brownianChamberDoobPathLaw_lintegral 1 x _
    (measurable_norm.ennreal_ofReal), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  -- Nonnegativity of the entrance density permits combining the real factors.
  have hρ := gaussian_chamber_entrance_nonneg (n := n) (t := 1) (by norm_num) x.val x.property
  norm_num only [NNReal.coe_one] at hρ
  rw [← mul_assoc, ← ENNReal.ofReal_mul hρ,
    brownianChamber_entrance_doob_density_cancel]

/-- Measurable nonnegative tests have a measurable literal Doob expectation,
by `brownianChamberDoobPathLaw_lintegral`. -/
theorem measurable_brownianChamberDoobPathLaw_lintegral {n : ℕ} (T : ℝ≥0)
    (f : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun x : BrownianChamber n => ∫⁻ X, f X ∂brownianChamberDoobPathLaw T x) := by
  let F := fun p : BrownianChamber n × (Fin n → C(ℝ≥0, ℝ)) =>
    fun i => brownianChamberPath T (p.1.val i) (p.2 i)
  have hF : Measurable F := (continuous_brownianChamberPaths_joint T).measurable.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
  have hdet : Continuous (fun y : Fin n → ℝ => (Matrix.vandermonde y).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous (fun y : Fin n → ℝ => y i ^ (j : ℕ))
    fun_prop
  have hterminal : Measurable (fun p : BrownianChamber n × (Fin n → C(ℝ≥0, ℝ)) =>
      fun i => p.1.val i + p.2 i T) := by
    apply Measurable.of_eval; intro i
    exact ((measurable_pi_apply i).comp (measurable_subtypeVal.comp measurable_fst)).add
      (((continuous_eval_const T).measurable).comp ((measurable_pi_apply i).comp measurable_snd))
  have hv : Measurable (fun p : BrownianChamber n × (Fin n → C(ℝ≥0, ℝ)) =>
      ENNReal.ofReal ((Matrix.vandermonde (fun i => p.1.val i + p.2 i T)).det /
        (Matrix.vandermonde p.1.val).det) * f (F p)) :=
    ((hdet.measurable.comp hterminal).div
      (hdet.measurable.comp (measurable_subtypeVal.comp measurable_fst))).ennreal_ofReal.mul
        (hf.comp hF)
  -- Express survival by a measurable indicator on the joint start-row space.
  have hS : MeasurableSet (F ⁻¹' brownianChamberSurvival T) :=
    measurableSet_ordered_paths.preimage hF
  have hm := (hv.indicator hS).lintegral_prod_right'
    (ν := (DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))))
  -- Slice the indicator and use the literal compact-law representation.
  convert hm using 1
  funext x
  have hs : MeasurableSet {w : Fin n → C(ℝ≥0, ℝ) |
      (fun i => brownianChamberPath T (x.val i) (w i)) ∈ brownianChamberSurvival T} :=
    measurableSet_ordered_paths.preimage (hF.comp (measurable_const.prodMk measurable_id))
  rw [brownianChamberDoobPathLaw_lintegral T x f hf, ← lintegral_indicator hs]
  rfl

/-- Nonnegative measurable chamber tests can be integrated against the unit-time
entrance density, by `brownianChamberEntranceMeasure_map`. -/
theorem brownianChamberEntranceMeasure_one_lintegral {n : ℕ}
    (f : BrownianChamber n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂brownianChamberEntranceMeasure n 1 =
    ∫⁻ x : BrownianChamber n,
      ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 1 (x.val j)) *
        (Matrix.vandermonde x.val).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x.val j - x.val i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ))))) * f x
      ∂((volume : Measure (Fin n → ℝ)).comap Subtype.val) := by
  let ρ := fun y : Fin n → ℝ => ENNReal.ofReal
    ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))))
  let F : (Fin n → ℝ) → ℝ≥0∞ := Function.extend Subtype.val f (fun _ => 0)
  have hF : Measurable F :=
    (MeasurableEmbedding.subtypeVal (measurableSet_brownian_chamber n)).measurable_extend
      hf measurable_const
  have hFeq (x : BrownianChamber n) : F x.val = f x :=
    Subtype.val_injective.extend_apply f (fun _ => 0) x
  have hρ : Measurable ρ := by
    apply Measurable.ennreal_ofReal
    apply Measurable.mul
    · apply Measurable.mul
      · exact Finset.measurable_prod _ (fun j _ =>
          (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j))
      · simp_rw [Matrix.det_vandermonde]
        fun_prop
    · fun_prop
  -- Push the chamber test forward, then expand the restricted density.
  have hmap := (MeasurableEmbedding.subtypeVal
    (measurableSet_brownian_chamber n)).lintegral_map
      (μ := brownianChamberEntranceMeasure n 1) F
  rw [brownianChamberEntranceMeasure_map] at hmap
  norm_num only [NNReal.coe_one] at hmap
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hρ hF
      (measurableSet_brownian_chamber n)] at hmap
  -- Pull the weighted ambient test back to the chamber without introducing defaults.
  rw [← lintegral_subtype_comap (measurableSet_brownian_chamber n) (ρ * F)] at hmap
  simpa only [Pi.mul_apply, hFeq] using hmap.symm

/-- The actual entrance-window moment has a denominator-free Wiener-row
representation, by `brownianChamberEntranceMeasure_one_lintegral` and
`brownianChamberEntrance_density_mul_first_moment`. -/
theorem brownianChamberEntrance_unit_moment_eq {n : ℕ} :
    (∫⁻ x, ∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw 1 x
      ∂brownianChamberEntranceMeasure n 1) =
    ∫⁻ x : BrownianChamber n,
      ∫⁻ w in {w : Fin n → C(ℝ≥0, ℝ) |
          (fun i => brownianChamberPath 1 (x.val i) (w i)) ∈ brownianChamberSurvival 1},
        ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 1 (x.val j)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (x.val j - x.val i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))) *
          (Matrix.vandermonde (fun i => x.val i + w i 1)).det) *
        ENNReal.ofReal ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖
          ∂(DL.brownianRowLaw n)
      ∂((volume : Measure (Fin n → ℝ)).comap Subtype.val) := by
  -- Measurability permits expanding the actual entrance measure.
  rw [brownianChamberEntranceMeasure_one_lintegral _
    (measurable_brownianChamberDoobPathLaw_lintegral 1 _ measurable_norm.ennreal_ofReal)]
  -- Cancel before applying any bounds near collisions.
  exact lintegral_congr (fun x => brownianChamberEntrance_density_mul_first_moment x)


/-- The divided initial gaps are bounded by coordinate powers, using
`abs_sub_le_one_add_abs_mul` and `ordered_pair_product_le_coordinate_powers`. -/
theorem abs_divided_gaps_le_coordinate_powers {n : ℕ} (x : Fin n → ℝ) :
    |∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (x j - x i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))| ≤
      ∏ i : Fin n, (1 + |x i|) ^ (2 * n) := by
  classical
  -- Ordered indices have a divisor at least one.
  have hpair (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      |(x j - x i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))| ≤
        (1 + |x i|) * (1 + |x j|) := by
    have hij : (i : ℕ) + 1 ≤ j := Finset.mem_Ioi.mp hj
    have hc : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hd : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by linarith
    rw [one_mul, abs_div, abs_of_pos (by linarith : 0 < (j : ℝ) - (i : ℝ))]
    exact (div_le_self (abs_nonneg _) hd).trans (abs_sub_le_one_add_abs_mul _ _)
  -- Bound the factors and collect the coordinate powers.
  simp only [Finset.abs_prod]
  calc
    _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((1 + |x i|) * (1 + |x j|)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Finset.prod_nonneg (fun j hj => abs_nonneg _)
      · intro i hi
        exact Finset.prod_le_prod₀ (fun j hj => abs_nonneg _) (fun j hj => hpair i j hj)
    _ ≤ _ := ordered_pair_product_le_coordinate_powers _ (fun i => by linarith [abs_nonneg (x i)])


/-- The compact path norm is bounded by the products of start and row factors,
using `brownianChamberPath_norm_le_sum`. -/
theorem brownianChamberPath_norm_le_product {n : ℕ} (x : Fin n → ℝ)
    (w : Fin n → C(ℝ≥0, ℝ)) :
    ‖fun i => brownianChamberPath 1 (x i) (w i)‖ ≤
      (n : ℝ) * (∏ i : Fin n, (1 + |x i|)) *
        (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖)) := by
  classical
  let A : Fin n → ℝ := fun i => 1 + |x i|
  let B : Fin n → ℝ := fun i => 1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖
  have hA (i : Fin n) : 1 ≤ A i := by dsimp [A]; linarith [abs_nonneg (x i)]
  have hB (i : Fin n) : 1 ≤ B i := by dsimp [B]; linarith [norm_nonneg ((w i).restrict (Set.Icc 0 (1
    : ℝ≥0)))]
  -- Each summand is dominated by its two coordinate factors.
  have hsum (i : Fin n) : |x i| + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖ ≤ A i * B i := by
    dsimp [A, B]
    nlinarith [abs_nonneg (x i), norm_nonneg ((w i).restrict (Set.Icc 0 (1 : ℝ≥0))),
      mul_nonneg (abs_nonneg (x i)) (norm_nonneg ((w i).restrict (Set.Icc 0 (1 : ℝ≥0))))]
  -- Every coordinate factor is bounded by its full product.
  have hprod (i : Fin n) : A i * B i ≤ (∏ j, A j) * (∏ j, B j) :=
    mul_le_mul (by
        simpa only [Finset.prod_singleton] using
          (Finset.prod_le_prod_of_subset_of_one_le₀ (f := A) (Finset.singleton_subset_iff.mpr
            (Finset.mem_univ i))
            (fun j _ => by linarith [hA j]) (fun j _ _ => hA j)))
      (by
        simpa only [Finset.prod_singleton] using
          (Finset.prod_le_prod_of_subset_of_one_le₀ (f := B) (Finset.singleton_subset_iff.mpr
            (Finset.mem_univ i))
            (fun j _ => by linarith [hB j]) (fun j _ _ => hB j))) (by linarith [hB i])
      (by exact Finset.prod_nonneg (fun j _ => by linarith [hA j]))
  calc
    _ ≤ ∑ i : Fin n, (|x i| + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) :=
      brownianChamberPath_norm_le_sum x w
    _ ≤ ∑ _i : Fin n, ((∏ j, A j) * (∏ j, B j)) :=
      Finset.sum_le_sum (fun i _ => (hsum i).trans (hprod i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, A, B, mul_assoc]


/-- The denominator-free density times the path norm is controlled by the
integrable envelope in `gaussian_wiener_product_envelope_integrable`, using
`abs_divided_gaps_le_coordinate_powers` and
`brownianChamberPath_endpoint_vandermonde_bound`. -/
theorem brownianChamberEntrance_unit_moment_bound {n : ℕ} (x : Fin n → ℝ)
    (w : Fin n → C(ℝ≥0, ℝ)) :
    |(∏ j : Fin n, gaussianPDFReal 0 1 (x j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (x j - x i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))) *
      (Matrix.vandermonde (fun i => x i + w i 1)).det| *
      ‖fun i => brownianChamberPath 1 (x i) (w i)‖ ≤
      (n : ℝ) * ((∏ i : Fin n, gaussianPDFReal 0 1 (x i) * (1 + |x i|) ^ (4 * n + 1)) *
        (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (4 * n + 1))) := by
  classical
  let A : Fin n → ℝ := fun i => 1 + |x i|
  let B : Fin n → ℝ := fun i => 1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖
  let G : ℝ := ∏ i : Fin n, gaussianPDFReal 0 1 (x i)
  have hA (i : Fin n) : 1 ≤ A i := by dsimp [A]; linarith [abs_nonneg (x i)]
  have hB (i : Fin n) : 1 ≤ B i := by dsimp [B]; linarith [norm_nonneg ((w i).restrict (Set.Icc 0 (1
    : ℝ≥0)))]
  have hG : 0 ≤ G := Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  have hg := abs_divided_gaps_le_coordinate_powers x
  have hv := brownianChamberPath_endpoint_vandermonde_bound x w
  have hn := brownianChamberPath_norm_le_product x w
  change |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / (1 * ((j : ℝ) - (i : ℝ)))| ≤ ∏ i,
    A i ^ (2 * n) at hg
  change |(Matrix.vandermonde (fun i => x i + w i 1)).det| ≤
    (∏ i, A i ^ (2 * n)) * (∏ i, B i ^ (2 * n)) at hv
  change ‖fun i => brownianChamberPath 1 (x i) (w i)‖ ≤ (n : ℝ) * (∏ i, A i) * (∏ i, B i) at hn
  have hpow : (∏ i, B i ^ (2 * n)) * (∏ i, B i) ≤ ∏ i, B i ^ (4 * n + 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i hi
      positivity
    · intro i hi
      rw [← pow_succ]
      exact pow_le_pow_right₀ (hB i) (by omega)
  have halg : (∏ i, A i ^ (2 * n)) * (∏ i, A i ^ (2 * n)) * (∏ i, A i) =
      ∏ i, A i ^ (4 * n + 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← pow_add, ← pow_succ]
    congr 1; omega
  -- Combine the three bounds and increase the row exponent.
  calc
    _ = (G * |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / (1 * ((j : ℝ) - (i : ℝ)))| *
        |(Matrix.vandermonde (fun i => x i + w i 1)).det|) * _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hG]
    _ ≤ (G * (∏ i, A i ^ (2 * n)) * ((∏ i, A i ^ (2 * n)) * (∏ i, B i ^ (2 * n)))) *
        ((n : ℝ) * (∏ i, A i) * (∏ i, B i)) := by
      gcongr
    _ = (n : ℝ) * G * ((∏ i, A i ^ (2 * n)) * (∏ i, A i ^ (2 * n)) * (∏ i, A i)) *
        ((∏ i, B i ^ (2 * n)) * (∏ i, B i)) := by ring
    _ ≤ (n : ℝ) * G * (∏ i, A i ^ (4 * n + 1)) * (∏ i, B i ^ (4 * n + 1)) := by
      rw [halg]
      gcongr
    _ = _ := by simp only [A, B, G, Finset.prod_mul_distrib]; ring


/-- The iterated entrance-window first moment is finite in every rank, by
`brownianChamberEntrance_unit_moment_eq` and
`gaussian_wiener_product_envelope_integrable`. -/
theorem brownianChamberEntrance_unit_moment {n : ℕ} :
    (∫⁻ x, ∫⁻ X, ENNReal.ofReal ‖X‖ ∂(brownianChamberDoobPathLaw 1 x)
      ∂(brownianChamberEntranceMeasure n 1)) < ⊤ := by
  let E : (Fin n → ℝ) × (Fin n → C(ℝ≥0, ℝ)) → ℝ := fun p =>
    (n : ℝ) * ((∏ i : Fin n, gaussianPDFReal 0 1 (p.1 i) * (1 + |p.1 i|) ^ (4 * n + 1)) *
      (∏ i : Fin n, (1 + ‖(p.2 i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (4 * n + 1)))
  let μ : Measure (Fin n → ℝ) := volume
  let ν : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  have hE : Integrable E (μ.prod ν) := by
    exact (gaussian_wiener_product_envelope_integrable n (4 * n + 1)).const_mul _
  have hfinite : (∫⁻ p, ENNReal.ofReal (E p) ∂(μ.prod ν)) < ⊤ :=
    (lintegral_ofReal_le_lintegral_eNorm E).trans_lt hE.2
  have hprod : (∫⁻ x, ∫⁻ w, ENNReal.ofReal (E (x, w)) ∂ν ∂μ) < ⊤ := by
    rw [← lintegral_prod _ hE.1.aemeasurable.ennreal_ofReal]
    exact hfinite
  -- Bound the restricted integrand pointwise by the joint envelope.
  rw [brownianChamberEntrance_unit_moment_eq]
  calc
    _ ≤ ∫⁻ x : BrownianChamber n, ∫⁻ w, ENNReal.ofReal (E (x.val, w)) ∂ν
        ∂(μ.comap Subtype.val) := by
      apply lintegral_mono
      intro x
      calc
        _ ≤ ∫⁻ w in {w : Fin n → C(ℝ≥0, ℝ) |
            (fun i => brownianChamberPath 1 (x.val i) (w i)) ∈ brownianChamberSurvival 1},
            ENNReal.ofReal (E (x.val, w)) ∂ν := by
          apply lintegral_mono
          intro w
          dsimp only
          calc
            _ ≤ ENNReal.ofReal |(∏ j : Fin n, gaussianPDFReal 0 1 (x.val j)) *
                  (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                    (x.val j - x.val i) / ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))) *
                  (Matrix.vandermonde (fun i => x.val i + w i 1)).det| * _ :=
              by gcongr; exact le_abs_self _
            _ = ENNReal.ofReal (_ * ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖) :=
              (ENNReal.ofReal_mul (abs_nonneg _)).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (brownianChamberEntrance_unit_moment_bound x.val w)
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    -- Drop the chamber restriction and apply the product lintegral.
    _ ≤ ∫⁻ x, ∫⁻ w, ENNReal.ofReal (E (x, w)) ∂ν ∂μ := by
      rw [lintegral_subtype_comap (μ := μ) (measurableSet_brownian_chamber n)
        (fun x => ∫⁻ w, ENNReal.ofReal (E (x, w)) ∂ν)]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ < ⊤ := hprod

end PathLaws
