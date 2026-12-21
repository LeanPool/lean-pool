/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Growth

/-! # Cutoff moments -/

@[expose] public section

/-!
# Uniform smooth-cutoff logarithm and endpoint bounds

R, `LP_logZRL` and `expec_Q`, with the absolute terminal cutoffs of
pinned ZH-E6. The unit plateau supplies the lower partition bound.
An exponential endpoint insertion followed by Jensen gives a polynomial
bound without exponentiating the final random majorant.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Moments

/-- The unit hard cutoff and uncut partition sandwich every smooth cutoff;
R, `LP_logZRL`, pinned ZH-E6 §4. -/
theorem cutoff_partition_bounds {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    IntegrableOn (weight β M.val u.val k)
      {γ | jump γ (Fin.last (n - k.val)) ≤ 1} (reference β (n - k.val)) ∧
    normalization β (n - k.val) *
        (∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ 1},
          weight β M.val u.val k γ ∂reference β (n - k.val)) ≤
      (cutoffPartition M A χ hχ L u k).val ∧
    (cutoffPartition M A χ hχ L u k).val ≤ Z M u.val k := by
  have hi := (cutoff_integral_domain M A χ hχ L u k).1
  have hn (γ : JumpTimes (n - k.val)) : 0 ≤ cutoffWeight M A χ L u k γ :=
    mul_nonneg (hχ.2.2.1 _).1 (Real.exp_nonneg _)
  have hN : 0 ≤ normalization β (n - k.val) := by
    exact inv_nonneg.mpr (pow_nonneg β.property.le _)
  refine ⟨(M.property u.val k).1.integrableOn, ?_⟩
  constructor
  · -- The absolute terminal cutoff is one on the unit displacement set.
    apply mul_le_mul_of_nonneg_left _ hN
    apply le_trans (integral_mono_ae (M.property u.val k).1.integrableOn hi.integrableOn ?_)
      (setIntegral_le_integral hi (Filter.Eventually.of_forall hn))
    have hS : MeasurableSet {γ : JumpTimes (n - k.val) |
        jump γ (Fin.last (n - k.val)) ≤ 1} := by
      unfold jump
      split <;> exact measurableSet_le (by fun_prop) measurable_const
    filter_upwards [(reference_ae_closedSimplex β (n - k.val)).filter_mono
      (ae_mono Measure.restrict_le_self), ae_restrict_mem hS] with γ hγ hγS
    have ht := (jump_bounds hγ (Fin.last (n - k.val))).1
    unfold cutoffWeight
    rw [cutoff_short_plateau A χ hχ L u _ ht hγS, one_mul]
  · -- The cutoff takes values in the unit interval.
    apply mul_le_mul_of_nonneg_left _ hN
    apply integral_mono hi (M.property u.val k).1
    intro γ
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (hχ.2.2.1 _).2

/-- Smooth-cutoff log partitions share the polynomial log bound of the
hard cutoff and uncut laws; R, `LP_logZRL`. -/
theorem uniform_cutoff_log_bound (β : PositiveReal) {n : ℕ}
    (k : Fin (n + 1)) (A : ℝ≥0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Model β n) (E : ℝ), 1 ≤ E →
      (∀ i t, |M.val i t| ≤ E * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
        (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A),
        |Real.log (cutoffPartition M A χ hχ L u k).val| ≤ D * (1 + E ^ 4) := by
  obtain ⟨D, hD, hfull⟩ := uniform_log_Z_bound β k A A.coe_nonneg
  obtain ⟨C, hC, hcut⟩ := uniform_log_Z_cutoff_bound β k A A.coe_nonneg
  refine ⟨D + C, add_pos hD hC, fun M E hE hb χ hχ L u => ?_⟩
  have hu : |u.val| ≤ (A : ℝ) := abs_le.mpr u.property
  have hc := hcut M E hE hb u.val hu 1 le_rfl
  have hp := (cutoffPartition M A χ hχ L u k).property
  have hs := cutoff_partition_bounds M A χ hχ L u k
  -- Take logarithms only after the three partitions are known positive.
  have hlo := Real.log_le_log hc.2.1 hs.2.1
  have hhi := Real.log_le_log hp hs.2.2
  have h₀ := hfull M E hE hb u.val hu
  have h₁ := hc.2.2
  have hD0 : 0 ≤ D * (1 + E ^ 4) := by positivity
  have hC0 : 0 ≤ C * (1 + E ^ 4) := by positivity
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo, hhi, hD0, hC0,
    neg_le_abs (Real.log (normalization β (n - k.val) *
      ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ 1},
        weight β M.val u.val k γ ∂reference β (n - k.val))),
    le_abs_self (Real.log (Z M u.val k)), h₀, h₁]

/-- A bounded cutoff preserves every continuous quenched-integrable
insertion; R, `int_uc` and `expec_Q`. -/
theorem cutoff_integrable_of_Q {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ)
    (hc : Continuous g) (hg : Integrable g (Q M u.val k)) :
    Integrable g (cutoffQ M A χ hχ L u k) := by
  have hn := (cutoff_probability M A χ hχ L u k).1
  unfold cutoffQ
  rw [integrable_withDensity_iff_integrable_smul₀'
    (cutoff_probability M A χ hχ L u k).2.1.aemeasurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  have hi := (integrable_Q_iff M u.val k g).mp hg
  have hci : Integrable (fun γ => cutoffWeight M A χ L u k γ * g γ)
      (reference β (n - k.val)) := by
    apply hi.norm.mono'
      ((cutoff_weight_continuous M A χ hχ L u k).mul hc).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun γ => by
      change ‖cutoffWeight M A χ L u k γ * g γ‖ ≤ ‖weight β M.val u.val k γ * g γ‖
      rw [norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold cutoffWeight weight StationaryOneLevel.scaledCutoff
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ.2.2.1 _).1 (Real.exp_nonneg _)),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (hχ.2.2.1 _).2
  have hi' := (hci.const_mul (normalization β (n - k.val))).div_const
    (cutoffPartition M A χ hχ L u k).val
  convert hi' using 1
  funext γ
  unfold cutoffDensity
  ring

/-- The cutoff expectation is its normalized inserted integral;
R, `expec_Q`, pinned ZH-E6 §4. -/
theorem integral_cutoff {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ)
    (hg : Integrable g (cutoffQ M A χ hχ L u k)) :
    Integrable (fun γ => cutoffWeight M A χ L u k γ * g γ)
      (reference β (n - k.val)) ∧
    (∫ γ, g γ ∂cutoffQ M A χ hχ L u k) =
      normalization β (n - k.val) *
        (∫ γ, cutoffWeight M A χ L u k γ * g γ ∂reference β (n - k.val)) /
          (cutoffPartition M A χ hχ L u k).val := by
  have hn := (cutoff_probability M A χ hχ L u k).1
  have hi : Integrable (fun γ => cutoffDensity M A χ hχ L u k γ * g γ)
      (reference β (n - k.val)) := by
    rw [cutoffQ, integrable_withDensity_iff_integrable_smul₀'
      (cutoff_probability M A χ hχ L u k).2.1.aemeasurable.ennreal_ofReal (by simp)] at hg
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] at hg
    exact hg
  have hc : normalization β (n - k.val) / (cutoffPartition M A χ hχ L u k).val ≠ 0 :=
    div_ne_zero (inv_ne_zero (pow_ne_zero _ β.property.ne'))
      (cutoffPartition M A χ hχ L u k).property.ne'
  have he (γ : JumpTimes (n - k.val)) : cutoffDensity M A χ hχ L u k γ * g γ =
      (normalization β (n - k.val) / (cutoffPartition M A χ hχ L u k).val) *
        (cutoffWeight M A χ L u k γ * g γ) := by unfold cutoffDensity; ring
  refine ⟨?_, ?_⟩
  · simp_rw [he] at hi
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hi
  · unfold cutoffQ
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (cutoff_probability M A χ hχ L u k).2.1.aemeasurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, he, integral_const_mul]
    ring

/-- A nonnegative insertion is bounded by the uncut expectation times
the partition ratio; R, `expec_Q`. -/
theorem integral_cutoff_le_Q {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ)
    (hc : Continuous g) (hg : Integrable g (Q M u.val k)) (hn : ∀ γ, 0 ≤ g γ) :
    Integrable g (cutoffQ M A χ hχ L u k) ∧
    (∫ γ, g γ ∂cutoffQ M A χ hχ L u k) ≤
      Z M u.val k / (cutoffPartition M A χ hχ L u k).val * ∫ γ, g γ ∂Q M u.val k := by
  have hi := cutoff_integrable_of_Q M A χ hχ L u k g hc hg
  have hcut := integral_cutoff M A χ hχ L u k g hi
  have hfull := integral_Q M u.val k g hg
  refine ⟨hi, ?_⟩
  rw [hcut.2, hfull.2]
  have hbound : (∫ γ, cutoffWeight M A χ L u k γ * g γ ∂reference β (n - k.val)) ≤
      ∫ γ, weight β M.val u.val k γ * g γ ∂reference β (n - k.val) := by
    apply integral_mono hcut.1 hfull.1
    intro γ
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.exp_nonneg _) (hχ.2.2.1 _).2) (hn γ)
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ normalization β (n - k.val) from inv_nonneg.mpr (pow_nonneg β.property.le _)))
      (cutoffPartition M A χ hχ L u k).property.le
  convert h using 1
  exact div_mul_div_cancel₀' (show Z M u.val k ≠ 0 from (M.property u.val k).2.ne') _ _

/-- Jensen turns the exponential endpoint insertion into a polynomial
first-moment bound, uniformly in the smooth cutoff; R, `expec_Q`. -/
theorem uniform_cutoff_endpoint_bound (β : PositiveReal) {n : ℕ}
    (k : Fin (n + 1)) (A : ℝ≥0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Model β n) (E : ℝ), 1 ≤ E →
      (∀ i t, |M.val i t| ≤ E * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
        (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A),
        Integrable (fun γ => jump γ (Fin.last (n - k.val))) (cutoffQ M A χ hχ L u k) ∧
        (∫ γ, jump γ (Fin.last (n - k.val)) ∂cutoffQ M A χ hχ L u k) ≤ D * (1 + E ^ 4) := by
  obtain ⟨C, hC, hmgf⟩ := Q_terminal_exponential_bound β k A A.coe_nonneg
  obtain ⟨D, hD, hlog⟩ := uniform_log_Z_bound β k A A.coe_nonneg
  obtain ⟨B, hB, hcut⟩ := uniform_cutoff_log_bound β k A
  let δ := β.val / 4
  have hδ : 0 < δ := div_pos β.property (by norm_num)
  refine ⟨(C + D + B) / δ, by positivity, fun M E hE hb χ hχ L u => ?_⟩
  let T : JumpTimes (n - k.val) → ℝ := fun γ => jump γ (Fin.last (n - k.val))
  have ht : Continuous T := by unfold T jump; split <;> fun_prop
  have hu : |u.val| ≤ (A : ℝ) := abs_le.mpr u.property
  have hi : Integrable T (Q M u.val k) := by
    simpa only [pow_one] using integrable_Q_terminal_pow_of_polynomial M E
      (zero_le_one.trans hE) hb u.val k 1
  have hit := cutoff_integrable_of_Q M A χ hχ L u k T ht hi
  have he := hmgf M E hE hb u.val hu
  -- Insert an exponential endpoint weight, with tilt strictly below beta.
  have hec := integral_cutoff_le_Q M A χ hχ L u k (fun γ => Real.exp (δ * T γ))
    (Real.continuous_exp.comp (ht.const_mul δ)) he.1 (fun _ => (Real.exp_pos _).le)
  -- The two logarithm bounds control the normalization ratio.
  have hratio : Z M u.val k / (cutoffPartition M A χ hχ L u k).val ≤
      Real.exp ((D + B) * (1 + E ^ 4)) := by
    apply le_trans (le_of_eq (Real.exp_log (div_pos (M.property u.val k).2
      (cutoffPartition M A χ hχ L u k).property)).symm)
    apply Real.exp_le_exp.mpr
    rw [Real.log_div (M.property u.val k).2.ne'
      (cutoffPartition M A χ hχ L u k).property.ne']
    change Real.log (Z M u.val k) - Real.log (cutoffPartition M A χ hχ L u k).val ≤ _
    have hf := hlog M E hE hb u.val hu
    have hl := hcut M E hE hb χ hχ L u
    nlinarith only [hf, hl, le_abs_self (Real.log (Z M u.val k)),
      neg_le_abs (Real.log (cutoffPartition M A χ hχ L u k).val)]
  have hbound : (∫ γ, Real.exp (δ * T γ) ∂cutoffQ M A χ hχ L u k) ≤
      Real.exp ((C + D + B) * (1 + E ^ 4)) := by
    apply hec.2.trans
    calc
      _ ≤ Real.exp ((D + B) * (1 + E ^ 4)) * Real.exp (C * (1 + E ^ 4)) :=
        mul_le_mul hratio he.2 (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have : IsProbabilityMeasure (cutoffQ M A χ hχ L u k) :=
    (cutoff_probability M A χ hχ L u k).2.2
  -- Jensen removes the exponential and leaves a polynomial envelope.
  have hj : Real.exp (∫ γ, δ * T γ ∂cutoffQ M A χ hχ L u k) ≤
      ∫ γ, Real.exp (δ * T γ) ∂cutoffQ M A χ hχ L u k :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) (hit.const_mul δ) hec.1
  have hh := Real.exp_le_exp.mp (hj.trans hbound)
  rw [integral_const_mul] at hh
  refine ⟨hit, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hδ).2
  convert hh using 1
  ring

end PathLaws.StationaryOCY.BF.Moments
