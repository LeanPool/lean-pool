/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianDriftedChamberSurvival

import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.ChamberVandermonde

/-! # Equispaced Karlin–McGregor survival bound

Independent standard Wiener rows started at `ε i` (`i < n`) with drifts `ξ i` stay strictly
ordered on `[0, 1]` with probability at most `K ε^k (1 + R)^k`, where `k = n (n - 1) / 2` is the
number of ordered pairs and `R` bounds the shifted drifts `|ξ i + ε i|`. This is the
Karlin–McGregor/Vandermonde estimate used in [DZ, Lemma 4.3] (see [Ham22, Proposition 3.1]),
derived from the package formula `PathLaws.drifted_chamber_survival_integral`. -/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

/-- The number of ordered pairs `i < j` in `Fin n`, the degree of the Vandermonde factor. -/
@[expose] def chamberDegree (n : ℕ) : ℕ := ∑ i : Fin n, (Ioi i).card

/-- The drifted unit-time survival event of the Wiener rows is the package's killed path mass. -/
theorem rowLaw_survival_eq_kernel (n : ℕ) (x ξ : Fin n → ℝ) :
    (PathLaws.DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} =
    ((PathLaws.brownianChamberPathsKernel n 1 x).map
      (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩))
      (PathLaws.brownianChamberSurvival 1) := by
  classical
  let F := fun (w : Fin n → C(ℝ≥0, ℝ)) (i : Fin n) =>
    PathLaws.brownianChamberPath 1 (x i) (w i) +
      (⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩ :
        C(Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ))
  have hB : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) =>
      fun i => PathLaws.brownianChamberPath (1 : ℝ≥0) (x i) (w i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (PathLaws.continuous_brownianChamberPath_joint 1).measurable.comp
      (measurable_const.prodMk (measurable_pi_apply i))
  have hshift : Measurable (fun p : Fin n → C(Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ) =>
      fun i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩) := by
    fun_prop
  have hF : Measurable F := hshift.comp hB
  have hEeq : {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} =
      F ⁻¹' PathLaws.brownianChamberSurvival 1 := by
    ext w
    constructor
    · intro hw u
      exact hw ⟨u.val, u.property.1⟩ (by exact_mod_cast u.property.2)
    · intro hw t ht
      exact hw ⟨t, t.val_nonneg, by exact_mod_cast ht⟩
  have hbase : ((PathLaws.DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ))).map
      (fun w i => PathLaws.brownianChamberPath (1 : ℝ≥0) (x i) (w i))) =
      PathLaws.brownianChamberPathsKernel n 1 x := by
    rw [PathLaws.brownianChamberPathsKernel_apply]
    exact Measure.pi_map_pi (fun i =>
      ((PathLaws.continuous_brownianChamberPath_joint 1).measurable.comp
        (measurable_const.prodMk measurable_id)).aemeasurable)
  rw [hEeq, ← Measure.map_apply hF
    (show MeasurableSet (PathLaws.brownianChamberSurvival (n := n) 1) from
      PathLaws.measurableSet_ordered_paths),
    ← hbase, Measure.map_map hshift hB]
  rfl

/-- The drifted unit-time survival event of the Wiener rows is measurable. -/
theorem measurableSet_rowChamber (n : ℕ) (x ξ : Fin n → ℝ) :
    MeasurableSet {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} := by
  let F := fun (w : Fin n → C(ℝ≥0, ℝ)) (i : Fin n) =>
    PathLaws.brownianChamberPath 1 (x i) (w i) +
      (⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩ :
        C(Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ))
  have hB : Measurable (fun w : Fin n → C(ℝ≥0, ℝ) =>
      fun i => PathLaws.brownianChamberPath (1 : ℝ≥0) (x i) (w i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (PathLaws.continuous_brownianChamberPath_joint 1).measurable.comp
      (measurable_const.prodMk (measurable_pi_apply i))
  have hshift : Measurable (fun p : Fin n → C(Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ℝ) =>
      fun i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩) := by
    fun_prop
  have hF : Measurable F := hshift.comp hB
  have hEeq : {w : Fin n → C(ℝ≥0, ℝ) |
      ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} =
      F ⁻¹' PathLaws.brownianChamberSurvival 1 := by
    ext w
    constructor
    · intro hw u
      exact hw ⟨u.val, u.property.1⟩ (by exact_mod_cast u.property.2)
    · intro hw t ht
      exact hw ⟨t, t.val_nonneg, by exact_mod_cast ht⟩
  rw [hEeq]
  exact PathLaws.measurableSet_ordered_paths.preimage hF

private theorem chamberBound_measurableSet_strictMono (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
  change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem chamberBound_pairs_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (y : Fin n → ℝ)
    (hy : StrictMono y) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (ε * (y j - y i))) ≤
      (ε * (2 * ∑ i, |y i|)) ^ chamberDegree n := by
  have hS (i j : Fin n) : y j - y i ≤ 2 * ∑ l, |y l| := by
    have hj := Finset.single_le_sum (f := fun l => |y l|) (fun l _ => abs_nonneg (y l))
      (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun l => |y l|) (fun l _ => abs_nonneg (y l))
      (Finset.mem_univ i)
    have h1 := le_abs_self (y j)
    have h2 := neg_abs_le (y i)
    linarith
  calc (∏ i : Fin n, ∏ j ∈ Ioi i, (ε * (y j - y i)))
      ≤ ∏ i : Fin n, ∏ _j ∈ Ioi i, (ε * (2 * ∑ l, |y l|)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          apply Finset.prod_nonneg
          intro j hj
          exact mul_nonneg hε (sub_nonneg.2 (hy (mem_Ioi.1 hj)).le)
        · intro i _
          apply Finset.prod_le_prod₀
          · intro j hj
            exact mul_nonneg hε (sub_nonneg.2 (hy (mem_Ioi.1 hj)).le)
          · intro j _
            exact mul_le_mul_of_nonneg_left (hS i j) hε
    _ = (ε * (2 * ∑ i, |y i|)) ^ chamberDegree n := by
        simp only [Finset.prod_const, chamberDegree]
        rw [Finset.prod_pow_eq_pow_sum]

/-- Survival of equispaced drifted Wiener rows is bounded by a Gaussian moment of the
Vandermonde envelope `(ε ∑ |y i|)^k`. -/
theorem rowLaw_equispaced_survival_le_lintegral (n : ℕ) {ε : ℝ} (hε : 0 < ε) (ξ : Fin n → ℝ) :
    (PathLaws.DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, t ≤ 1 →
        StrictMono (fun i : Fin n => ε * ((i : ℕ) : ℝ) + w i t + ξ i * (t : ℝ))} ≤
    ∫⁻ y, ENNReal.ofReal ((ε * (2 * ∑ i, |y i|)) ^ chamberDegree n)
      ∂(Measure.pi fun i : Fin n => gaussianReal (ξ i + ε * ((i : ℕ) : ℝ)) 1) := by
  classical
  let x : Fin n → ℝ := fun i => ε * ((i : ℕ) : ℝ)
  have hx : StrictMono x := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) hε
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  have hC : MeasurableSet C := chamberBound_measurableSet_strictMono n
  let f : (Fin n → ℝ) → ℝ := fun y =>
    Real.exp (∑ i, (ξ i * (y i - x i) - ξ i ^ 2 * ((1 : ℝ≥0) : ℝ) / 2)) *
      Matrix.det (Matrix.of fun i j => gaussianPDFReal (x i) 1 (y j))
  let m : Fin n → ℝ := fun i => ξ i + ε * ((i : ℕ) : ℝ)
  let pdf : (Fin n → ℝ) → ℝ := fun y => ∏ i, gaussianPDFReal (m i) 1 (y i)
  let h : (Fin n → ℝ) → ℝ := fun y => (ε * (2 * ∑ i, |y i|)) ^ chamberDegree n
  have hmass := rowLaw_survival_eq_kernel n x ξ
  have hfin : ((PathLaws.brownianChamberPathsKernel n 1 x).map
      (fun p i => p i + ⟨fun s => ξ i * s.val, continuous_const.mul continuous_subtypeVal⟩))
      (PathLaws.brownianChamberSurvival 1) ≠ ∞ := by
    rw [← hmass]
    exact measure_ne_top _ _
  have hint := PathLaws.drifted_chamber_survival_integral 1 one_pos x ξ hx
  have hfi : IntegrableOn f C :=
    (PathLaws.integrable_drifted_chamber_determinant 1 one_pos x ξ).integrableOn
  have hfnn : 0 ≤ᵐ[volume.restrict C] f := by
    filter_upwards [ae_restrict_mem hC] with y hy
    exact mul_nonneg (Real.exp_nonneg _) (PathLaws.brownian_chamber_det_nonneg
      (fun _ => PathLaws.DL.standardWienerPathLaw)
      (fun _ => PathLaws.DL.standardWienerPathLaw_isBrownian) 1 one_pos x hx y hy)
  have hpdf_meas : Measurable (fun y => ENNReal.ofReal (pdf y)) := by
    simp only [pdf, gaussianPDFReal]
    fun_prop
  have hh_meas : Measurable (fun y => ENNReal.ofReal (h y)) := by
    simp only [h]
    fun_prop
  -- Pass to the nonnegative lower integral and bound the integrand on the chamber.
  change (PathLaws.DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))} ≤ _
  rw [hmass, ← ENNReal.ofReal_toReal hfin, hint]
  change ENNReal.ofReal (∫ y in C, f y) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hfi hfnn]
  calc ∫⁻ y in C, ENNReal.ofReal (f y)
      ≤ ∫⁻ y in C, ENNReal.ofReal (h y * pdf y) := by
        apply setLIntegral_mono' hC
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        have hb := equispaced_chamber_det_le hε.le ξ y hy
        have hp := chamberBound_pairs_le hε.le y hy
        have hpdf : 0 ≤ pdf y := Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
        exact hb.trans (mul_le_mul_of_nonneg_right hp hpdf)
    _ ≤ ∫⁻ y, ENNReal.ofReal (h y * pdf y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ENNReal.ofReal (h y) ∂(volume.withDensity fun y => ENNReal.ofReal (pdf y)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hpdf_meas hh_meas]
        apply lintegral_congr
        intro y
        rw [mul_comm, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
          gaussianPDFReal_nonneg _ _ _)]
        rfl
    _ = _ := by
        rw [← PathLaws.DL.brownian_endpoint_gaussian_product_density 1 one_pos m]

end KPZIdentification.DZ.Brownian
