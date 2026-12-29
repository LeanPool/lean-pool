/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceUnitMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianCoalescingBridgeNumerator
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceWindows

/-! # Reference moments for spaced Brownian chamber starts -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- At an ordered intermediate point, the Vandermonde in the Doob endpoint
 density cancels the denominator in the literal suffix tilt, as in
 `brownianChamber_entrance_doob_density_cancel`. -/
theorem spaced_doob_endpoint_suffix_density_cancel {n : ℕ}
    (a x : BrownianChamber n) (y : Fin n → ℝ) :
    (((Matrix.of fun (i j : Fin n) => gaussianPDFReal (a.val i) 1 (x.val j)).det *
      (Matrix.vandermonde x.val).det) / (Matrix.vandermonde a.val).det) *
      ((Matrix.vandermonde y).det / (Matrix.vandermonde x.val).det) =
    ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (a.val i) 1 (x.val j)).det /
      (Matrix.vandermonde a.val).det) * (Matrix.vandermonde y).det := by
  -- Strict ordering makes the intermediate determinant nonzero.
  have hx : (Matrix.vandermonde x.val).det ≠ 0 :=
    ne_of_gt (vandermonde_det_pos_of_strictMono x.val x.property)
  field_simp

/-- The compact Doob path first moment is finite in rank zero, using
`brownianChamberDoobPathLaw`. -/
theorem brownianChamberDoobPathLaw_unit_moment_zero (x : BrownianChamber 0) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw 1 x) < ⊤ := by
  -- The empty row product has only the zero path.
  have h (X : Fin 0 → C(Set.Icc (0 : ℝ) (1 : ℝ≥0), ℝ)) : X = 0 :=
    Subsingleton.elim _ _
  simp only [h, norm_zero, ENNReal.ofReal_zero, lintegral_zero]
  exact ENNReal.coe_lt_top

/-- The terminal Vandermonde times the compact path norm has a separated
polynomial bound, by `brownianChamberPath_endpoint_vandermonde_bound` and
`brownianChamberPath_norm_le_product`. -/
theorem brownianChamberPath_terminal_mul_norm_bound {n : ℕ}
    (x : BrownianChamber n) (w : Fin n → C(ℝ≥0, ℝ)) :
    |(Matrix.vandermonde (fun i => x.val i + w i 1)).det| *
      ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖ ≤
      (n : ℝ) * (∏ i : Fin n, (1 + |x.val i|) ^ (2 * n + 1)) *
      (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n + 1)) := by
  -- Combine the terminal and path bounds and collect coordinate powers.
  have hv := brownianChamberPath_endpoint_vandermonde_bound x.val w
  have hn := brownianChamberPath_norm_le_product x.val w
  change |(Matrix.vandermonde (fun i => x.val i + w i 1)).det| ≤ _ at hv
  calc
    _ ≤ ((∏ i : Fin n, (1 + |x.val i|) ^ (2 * n)) *
        (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n))) *
        ((n : ℝ) * (∏ i : Fin n, (1 + |x.val i|)) *
        (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖))) := by
      exact mul_le_mul hv hn (norm_nonneg _) (by positivity)
    _ = _ := by
      have hx : (∏ i : Fin n, (1 + |x.val i|) ^ (2 * n)) *
          (∏ i : Fin n, (1 + |x.val i|)) =
          ∏ i : Fin n, (1 + |x.val i|) ^ (2 * n + 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        rw [pow_succ]
      have hw : (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n)) *
          (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖)) =
          ∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n + 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        rw [pow_succ]
      calc
        _ = (n : ℝ) * ((∏ i : Fin n, (1 + |x.val i|) ^ (2 * n)) *
            (∏ i : Fin n, (1 + |x.val i|))) *
            ((∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n)) *
            (∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖))) := by ring
        _ = _ := by rw [hx, hw]

/-- For a fixed ordered start, the unit-time compact Doob path has a finite
first supremum moment, by `brownianChamberDoobPathLaw_lintegral` and
`standardWienerPathLaw_product_sup_envelope_integrable`. -/
theorem brownianChamberDoobPathLaw_unit_moment {n : ℕ} (x : BrownianChamber n) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw 1 x) < ⊤ := by
  classical
  let A : ℝ := ∏ i : Fin n, (1 + |x.val i|) ^ (2 * n + 1)
  let B : (Fin n → C(ℝ≥0, ℝ)) → ℝ := fun w =>
    ∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n + 1)
  let c : ℝ := (n : ℝ) * A / (Matrix.vandermonde x.val).det
  have hd : 0 < (Matrix.vandermonde x.val).det :=
    vandermonde_det_pos_of_strictMono x.val x.property
  have hI : Integrable (fun w => c * B w) (DL.brownianRowLaw n) := by
    exact (standardWienerPathLaw_product_sup_envelope_integrable n (2 * n + 1)).const_mul c
  have hfinite : (∫⁻ w, ENNReal.ofReal (c * B w) ∂DL.brownianRowLaw n) < ⊤ :=
    (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hI.2
  -- Combine the checked terminal Vandermonde and path supremum bounds.
  have hbound (w : Fin n → C(ℝ≥0, ℝ)) :=
    brownianChamberPath_terminal_mul_norm_bound x w
  -- Expand the literal tilt, dominate it, and discard the survival restriction.
  rw [brownianChamberDoobPathLaw_lintegral 1 x _ measurable_norm.ennreal_ofReal]
  calc
    _ ≤ ∫⁻ w in {w : Fin n → C(ℝ≥0, ℝ) |
        (fun i => brownianChamberPath 1 (x.val i) (w i)) ∈ brownianChamberSurvival 1},
        ENNReal.ofReal (c * B w) ∂DL.brownianRowLaw n := by
      apply lintegral_mono
      intro w
      calc
        _ ≤ ENNReal.ofReal (|(Matrix.vandermonde (fun i => x.val i + w i 1)).det| /
            (Matrix.vandermonde x.val).det) *
            ENNReal.ofReal ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖ := by
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right (le_abs_self _) hd.le)) bot_le
        _ = ENNReal.ofReal ((|(Matrix.vandermonde (fun i => x.val i + w i 1)).det| *
            ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖) /
            (Matrix.vandermonde x.val).det) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hd.le)]
          congr 1
          ring
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          exact (div_le_div_of_nonneg_right (hbound w) hd.le).trans_eq (by dsimp [c]; ring)
    _ ≤ ∫⁻ w, ENNReal.ofReal (c * B w) ∂DL.brownianRowLaw n :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ < ⊤ := hfinite

/-- The normalized spaced-start Gaussian determinant, multiplied by the
coordinate powers needed for a suffix moment, has a common integrable
majorant, by `abs_spaced_gaussian_det_div_vandermonde_le` and
`gaussian_product_envelope`. -/
theorem exists_spaced_gaussian_det_moment_majorant {n : ℕ} :
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M ∧ (∀ y, 0 ≤ M y) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Fin n → ℝ,
        |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) 1 (y j)).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det| *
          (∏ i : Fin n, (1 + |y i|) ^ (2 * n + 1)) ≤ M y := by
  classical
  let C : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    ((1 : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹
  have hC : 0 ≤ C := by
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    have hd : 0 < (j : ℝ) - (i : ℝ) :=
      sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
    positivity
  -- A Gaussian of twice the variance absorbs the linear exponential.
  let K : ℝ := (Real.sqrt (2 * Real.pi * (2 * (1 : ℝ))) /
    Real.sqrt (2 * Real.pi * (1 : ℝ))) * Real.exp (((2 * n : ℕ) : ℝ) ^ 2 * (1 : ℝ))
  obtain ⟨hI, hE⟩ := gaussian_product_envelope (n := n) (t := 1) (by norm_num)
    (((2 * n : ℕ) : ℝ) / (1 : ℝ)) (6 * n + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨fun y => C * ∏ i : Fin n, K *
    (gaussianPDFReal 0 2 (y i) * (1 + |y i|) ^ (6 * n + 1)), ?_, ?_, ?_⟩
  · simpa only [NNReal.coe_one, one_div, div_one, mul_one, K] using hI.const_mul C
  · intro y
    exact mul_nonneg hC (Finset.prod_nonneg (fun i _ =>
      mul_nonneg hK (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))))
  · intro ε hε hε1 y
    -- Bound the normalized determinant uniformly in the starting spacing.
    have hd := abs_spaced_gaussian_det_div_vandermonde_le (n := n) (t := 1)
      (by norm_num) hε hε1 y
    norm_num only [NNReal.coe_one, div_one, one_mul] at hd hE
    have hp : 0 ≤ ∏ i : Fin n, (1 + |y i|) ^ (2 * n + 1) :=
      Finset.prod_nonneg (fun i _ => by positivity)
    calc
      _ ≤ (C * (∏ i : Fin n, gaussianPDFReal 0 1 (y i) *
          Real.exp (((2 * n : ℕ) : ℝ) * |y i|) * (1 + |y i|) ^ (4 * n))) *
          (∏ i : Fin n, (1 + |y i|) ^ (2 * n + 1)) :=
        mul_le_mul_of_nonneg_right (by simpa only [C, one_mul] using hd) hp
      -- Combine both powers coordinate by coordinate.
      _ = C * ∏ i : Fin n, gaussianPDFReal 0 1 (y i) *
          Real.exp (((2 * n : ℕ) : ℝ) * |y i|) * (1 + |y i|) ^ (6 * n + 1) := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [NNReal.coe_one, div_one, mul_one, K] using hE y

/-- The literal shifted suffix moment is the moment of the compact unit Doob
law mixed against the actual unit endpoint, by
`brownianChamberDoobPathLaw_suffix` and `brownianChamberDoobPathKernel_apply`. -/
theorem brownianChamberDoobPathLaw_suffix_unit_moment_eq {n : ℕ}
    (x : BrownianChamber n) :
    (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix 1 1 X‖
      ∂brownianChamberDoobPathLaw (1 + 1) x) =
    ∫⁻ y, ∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw 1 y
      ∂brownianChamberDoobKernel 1 x := by
  -- Push the norm test through the suffix map and expand the kernel mixture.
  rw [← lintegral_map measurable_norm.ennreal_ofReal
    (measurable_brownianChamberPathSuffix 1 1),
    brownianChamberDoobPathLaw_suffix]
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) measurable_norm.ennreal_ofReal.aemeasurable]
  congr 1
  funext y
  rw [brownianChamberDoobPathKernel_apply]

/-- The literal shifted unit suffix has zero first moment in rank zero, by
`brownianChamberPathSuffix`. -/
theorem brownianChamberDoobPathLaw_suffix_unit_moment_zero
    (x : BrownianChamber 0) :
    (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix 1 1 X‖
      ∂brownianChamberDoobPathLaw (1 + 1) x) = 0 := by
  -- The shifted suffix is the unique empty row of paths.
  have h (X : Fin 0 → C(Set.Icc (0 : ℝ) (↑((1 : ℝ≥0) + 1) : ℝ), ℝ)) :
      brownianChamberPathSuffix 1 1 X = 0 := Subsingleton.elim _ _
  simp only [h, norm_zero, ENNReal.ofReal_zero, lintegral_zero]

/-- Integrating a chamber test against the unit Doob transition expands its
exact density, by `brownianChamberDoobKernel_map`. -/
theorem brownianChamberDoobKernel_one_lintegral {n : ℕ} (a : BrownianChamber n)
    (f : BrownianChamber n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂brownianChamberDoobKernel 1 a =
    ∫⁻ x : BrownianChamber n,
      ENNReal.ofReal (((Matrix.of fun (i j : Fin n) =>
        gaussianPDFReal (a.val i) 1 (x.val j)).det * (Matrix.vandermonde x.val).det) /
        (Matrix.vandermonde a.val).det) * f x
      ∂((volume : Measure (Fin n → ℝ)).comap Subtype.val) := by
  let ρ := fun y : Fin n → ℝ => ENNReal.ofReal
    (((Matrix.of fun (i j : Fin n) => gaussianPDFReal (a.val i) 1 (y j)).det *
      (Matrix.vandermonde y).det) / (Matrix.vandermonde a.val).det)
  let F : (Fin n → ℝ) → ℝ≥0∞ := Function.extend Subtype.val f (fun _ => 0)
  have hF : Measurable F :=
    (MeasurableEmbedding.subtypeVal (measurableSet_brownian_chamber n)).measurable_extend
      hf measurable_const
  have hFeq (x : BrownianChamber n) : F x.val = f x :=
    Subtype.val_injective.extend_apply f (fun _ => 0) x
  have hρ : Measurable ρ := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Measurable.mul
    · exact (continuous_brownian_chamber_det 1 a.val).measurable
    · simp_rw [Matrix.det_vandermonde]
      fun_prop
  -- Push the test to ambient coordinates and expand the density.
  have hmap := (MeasurableEmbedding.subtypeVal
    (measurableSet_brownian_chamber n)).lintegral_map
      (μ := brownianChamberDoobKernel 1 a) F
  rw [brownianChamberDoobKernel_map 1 (by norm_num) a] at hmap
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hρ hF
      (measurableSet_brownian_chamber n)] at hmap
  -- Pull the weighted test back to the ordered chamber.
  rw [← lintegral_subtype_comap (measurableSet_brownian_chamber n) (ρ * F)] at hmap
  simpa only [Pi.mul_apply, hFeq] using hmap.symm

/-- The spaced endpoint density cancels the initial suffix determinant in the
literal Doob first moment, by `brownianChamberDoobPathLaw_lintegral` and
`spaced_doob_endpoint_suffix_density_cancel`. -/
theorem spaced_doob_density_mul_first_moment {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : BrownianChamber n) :
    ENNReal.ofReal (((Matrix.of fun (i j : Fin n) =>
      gaussianPDFReal (ε * (i : ℝ)) 1 (x.val j)).det * (Matrix.vandermonde x.val).det) /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) *
      (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw 1 x) =
    ∫⁻ w in {w : Fin n → C(ℝ≥0, ℝ) |
        (fun i => brownianChamberPath 1 (x.val i) (w i)) ∈ brownianChamberSurvival 1},
      ENNReal.ofReal (((Matrix.of fun (i j : Fin n) =>
        gaussianPDFReal (ε * (i : ℝ)) 1 (x.val j)).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) *
        (Matrix.vandermonde (fun i => x.val i + w i 1)).det) *
      ENNReal.ofReal ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖
        ∂(DL.brownianRowLaw n) := by
  -- Expand the literal compact law, and move the finite density inside.
  rw [brownianChamberDoobPathLaw_lintegral 1 x _
    measurable_norm.ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  -- The spaced density is nonnegative on the ordered chamber.
  have hρ := spaced_gaussian_chamber_density_nonneg (n := n) (t := 1)
    (by norm_num) hε x.val x.property
  rw [← mul_assoc, ← ENNReal.ofReal_mul hρ]
  exact congrArg (fun z => ENNReal.ofReal z *
    ENNReal.ofReal ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖)
      (spaced_doob_endpoint_suffix_density_cancel
        ⟨fun i => ε * (i : ℝ), strictMono_spaced_start hε⟩ x _)

/-- The literal shifted suffix has a common finite first supremum moment for
spaced starts with spacing in `(0,1]`, by
`brownianChamberDoobPathLaw_suffix_unit_moment_eq`,
`spaced_doob_density_mul_first_moment`, and
`exists_spaced_gaussian_det_moment_majorant`. -/
theorem brownianChamberDoobPathLaw_spaced_suffix_unit_moment {n : ℕ} :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ 1 →
      (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix 1 1 X‖
        ∂brownianChamberDoobPathLaw (1 + 1)
          ⟨fun i : Fin n => ε * (i : ℝ), strictMono_spaced_start hε⟩) ≤ C := by
  classical
  obtain ⟨M, hM, _hM0, hMb⟩ := exists_spaced_gaussian_det_moment_majorant (n := n)
  let B : (Fin n → C(ℝ≥0, ℝ)) → ℝ := fun w =>
    ∏ i : Fin n, (1 + ‖(w i).restrict (Set.Icc 0 (1 : ℝ≥0))‖) ^ (2 * n + 1)
  let E : (Fin n → ℝ) × (Fin n → C(ℝ≥0, ℝ)) → ℝ :=
    fun p => (n : ℝ) * (M p.1 * B p.2)
  let μ : Measure (Fin n → ℝ) := volume
  let ν : Measure (Fin n → C(ℝ≥0, ℝ)) := DL.brownianRowLaw n
  have hB : Integrable B ν :=
    standardWienerPathLaw_product_sup_envelope_integrable n (2 * n + 1)
  have hE : Integrable E (μ.prod ν) := (hM.mul_prod hB).const_mul _
  have hfinite : (∫⁻ p, ENNReal.ofReal (E p) ∂(μ.prod ν)) < ⊤ :=
    (lintegral_ofReal_le_lintegral_eNorm E).trans_lt hE.2
  have hprod : (∫⁻ x, ∫⁻ w, ENNReal.ofReal (E (x, w)) ∂ν ∂μ) < ⊤ := by
    rw [← lintegral_prod _ hE.1.aemeasurable.ennreal_ofReal]
    exact hfinite
  refine ⟨∫⁻ x, ∫⁻ w, ENNReal.ofReal (E (x, w)) ∂ν ∂μ, hprod, ?_⟩
  intro ε hε hε1
  -- Express the shifted suffix through the exact endpoint density and tilt.
  rw [brownianChamberDoobPathLaw_suffix_unit_moment_eq,
    brownianChamberDoobKernel_one_lintegral _ _
      (measurable_brownianChamberDoobPathLaw_lintegral 1 _ measurable_norm.ennreal_ofReal)]
  simp_rw [spaced_doob_density_mul_first_moment hε]
  -- Bound the canceled density and terminal moment by the common product envelope.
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
          let D : ℝ := (Matrix.of fun (i j : Fin n) =>
            gaussianPDFReal (ε * (i : ℝ)) 1 (x.val j)).det /
              (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det
          let V : ℝ := (Matrix.vandermonde (fun i => x.val i + w i 1)).det
          let N : ℝ := ‖fun i => brownianChamberPath 1 (x.val i) (w i)‖
          have hD := hMb ε hε hε1 x.val
          have hVN := brownianChamberPath_terminal_mul_norm_bound x w
          have hB0 : 0 ≤ B w := Finset.prod_nonneg (fun i _ => by positivity)
          have hpoint : |D * V| * N ≤ E (x.val, w) := by
            rw [abs_mul]
            calc
              _ = |D| * (|V| * N) := by ring
              _ ≤ |D| * ((n : ℝ) * (∏ i : Fin n, (1 + |x.val i|) ^ (2 * n + 1)) * B w) :=
                mul_le_mul_of_nonneg_left hVN (abs_nonneg _)
              _ = (n : ℝ) * (|D| * (∏ i : Fin n, (1 + |x.val i|) ^ (2 * n + 1))) * B w := by ring
              _ ≤ (n : ℝ) * M x.val * B w := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)) hB0
              _ = E (x.val, w) := by dsimp [E]; ring
          calc
            _ ≤ ENNReal.ofReal |D * V| * ENNReal.ofReal N :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_abs_self _)) bot_le
            _ = ENNReal.ofReal (|D * V| * N) :=
              (ENNReal.ofReal_mul (abs_nonneg _)).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal hpoint
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    -- Drop the chamber restriction only after cancellation and domination.
    _ ≤ ∫⁻ x, ∫⁻ w, ENNReal.ofReal (E (x, w)) ∂ν ∂μ := by
      rw [lintegral_subtype_comap (μ := μ) (measurableSet_brownian_chamber n)
        (fun x => ∫⁻ w, ENNReal.ofReal (E (x, w)) ∂ν)]
      exact lintegral_mono' Measure.restrict_le_self le_rfl

end PathLaws
