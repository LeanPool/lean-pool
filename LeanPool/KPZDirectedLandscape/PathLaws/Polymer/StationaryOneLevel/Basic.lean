/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.BasicAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Basic -/

@[expose] public section

/-!
# One-level path-integral identities

Providers for the panel-approved one-jump statements, following Z `eq:Z`,
`eq:Q`, `eq:top`, `eq:vertical` and R `B_poly`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- The terminal level has no path integral; Z, `eq:top`. -/
theorem terminal_level_provider {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x : ℝ) :
    Z M ε x 1 = Real.exp (β.val * environment M ε 1 x) ∧
      F M ε x 1 = environment M ε 1 x ∧ Q M ε x 1 = Measure.dirac 0 := by
  -- The reference at level one is the point mass at the zero jump.
  have hz : Z M ε x 1 = Real.exp (β.val * environment M ε 1 x) := by
    simp [Z, partition, normalization, reference, weight, fullCutoff, hamiltonian]
  refine ⟨hz, ?_, ?_⟩
  · rw [F, hz, Real.log_exp]
    exact inv_mul_cancel_left₀ β.property.ne' _
  · -- At the only point charged by the reference, the Gibbs density is one.
    have hd : density M ε x 1 fullCutoff (zeroTilt β) 0 = 1 := by
      change normalization β 1 * weight β (environment M ε) x 1 fullCutoff (zeroTilt β) 0 /
        Z M ε x 1 = 1
      rw [hz]
      simp [normalization, weight, zeroTilt, hamiltonian, fullCutoff, (Real.exp_pos _).ne']
    simp only [Q, truncatedQ, reference, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      dirac_withDensity, hd, ENNReal.ofReal_one, one_smul]

/-- The ratio agrees with the exponential of the vertical increment;
Z, `eq:vertical`. -/
theorem vertical_ratio_provider {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x : ℝ) :
    0 < G M ε x ∧ G M ε x = Real.exp (β.val * V M ε x) ∧
      V M ε x = β.val⁻¹ * Real.log (G M ε x) := by
  have hz (k : Fin 2) : 0 < Z M ε x k :=
    (partition_pos_provider M ε x k fullCutoff (zeroTilt β)).2
  have hg : 0 < G M ε x := div_pos (hz 1) (hz 0)
  -- Subtract the two logarithms before exponentiating the free-energy increment.
  have hv : V M ε x = β.val⁻¹ * Real.log (G M ε x) := by
    unfold V F G
    rw [Real.log_div (hz 1).ne' (hz 0).ne', mul_sub]
  refine ⟨hg, ?_, hv⟩
  rw [hv, ← mul_assoc, mul_inv_cancel₀ β.property.ne', one_mul, Real.exp_log hg]

/-- The nonterminal jump is positive and atomless, unlike the terminal point
mass; Z, `eq:reference`, `eq:mixed-sign-identification`. -/
theorem endpoint_atomless_provider {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x : ℝ)
  :
    (Q M ε x 0) (Ioi 0) = 1 ∧ NullSingletonClass (Q M ε x 0) := by
  -- Both density changes preserve absolute continuity and hence the positive support.
  have hac : Q M ε x 0 ≪ volume.restrict (Ioi (0 : ℝ)) := by
    change ((reference β 0).withDensity _) ≪ _
    apply (withDensity_absolutelyContinuous _ _).trans
    change ((volume.restrict (Ioi (0 : ℝ))).withDensity _) ≪ _
    exact withDensity_absolutelyContinuous _ _
  have hs : ∀ᵐ γ ∂Q M ε x 0, γ ∈ Ioi (0 : ℝ) :=
    hac.ae_le (ae_restrict_mem measurableSet_Ioi)
  have : IsProbabilityMeasure (Q M ε x 0) :=
    (truncatedQ_probability_provider M ε x 0 fullCutoff (zeroTilt β)).2
  refine ⟨?_, ?_⟩
  · have hm : (Q M ε x 0).restrict (Ioi 0) univ = 1 := by
      rw [Measure.restrict_eq_self_of_ae_mem hs, measure_univ]
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hm
  · -- The base restricted Lebesgue measure has no atoms.
    refine ⟨fun γ => hac ?_⟩
    exact measure_singleton γ

/-- Evaluation of the continuous original path is measurable; pinned ZH-E6 §7.3. -/
theorem measurable_originalPath {β : PositiveReal} {φ : ℝ → ℝ} (i : Fin 2) :
    Measurable (fun M : Model β φ => originalPath M i) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_subtype_coe)

/-- The extended polynomial envelope is measurable; pinned ZH-E6 (2). -/
theorem measurable_polynomialEnvelope {β : PositiveReal} {φ : ℝ → ℝ} :
    Measurable (fun M : Model β φ => polynomialEnvelope M) := by
  let θ : PathLaws.BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  exact PathLaws.measurable_polynomialBrownianEnvelope_provider θ
    (fun i M => originalPath M i) measurable_originalPath

/-- Brownian inputs have a finite envelope on one event and the displayed
sub-Gaussian tail; pinned ZH-E6 §7.1, (2), from R `B_poly`. -/
theorem polynomial_envelope_tail_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M i) P) :
    (∀ᵐ M ∂P, polynomialEnvelope M < ∞) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      P {M | ENNReal.ofReal u < polynomialEnvelope M} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2))
        := by
  -- Reuse the dyadic reflection estimate of R `B_poly` at exponent three quarters.
  let θ : PathLaws.BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  obtain ⟨c, hc, C, hC, h⟩ := PathLaws.polynomial_brownian_envelope_tail_provider θ 1
  obtain ⟨_, hfin, htail⟩ := h (Model β φ) P (fun i M => originalPath M i) hB
  exact ⟨hfin.mono fun _ hm => lt_top_iff_ne_top.mpr hm, c, C, hc, hC, htail⟩

/-- Restricting to the finite-envelope event preserves the Brownian law;
pinned ZH-E6 §7.1, the common event used throughout (2)–(39). -/
theorem polynomial_model_law_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M i) P) :
    ∃! ν : Measure (PolynomialModel β φ), IsProbabilityMeasure ν ∧ ν.map Subtype.val = P ∧
      ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M.val i) ν := by
  -- Pull the law back to the measurable common full-measure event.
  have hs : MeasurableSet {M : Model β φ | polynomialEnvelope M < ∞} :=
    measurable_polynomialEnvelope measurableSet_Iio
  let ν : Measure (PolynomialModel β φ) := P.comap Subtype.val
  have hm : ν.map Subtype.val = P := by
    exact (map_comap_subtype_coe hs P).trans
      (Measure.restrict_eq_self_of_ae_mem (polynomial_envelope_tail_provider P hB).1)
  have hn : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    measurable_subtype_coe.aemeasurable).mp (hm.symm ▸ inferInstance)
  have hf : ProbabilityTheory.HasLaw (Subtype.val : PolynomialModel β φ → Model β φ) P ν :=
    ⟨measurable_subtype_coe.aemeasurable, hm⟩
  refine ⟨ν, ⟨hn, hm, fun i => ?_⟩, ?_⟩
  · -- All finite Brownian laws transport through the inclusion.
    constructor
    · refine ⟨⟨fun I => (hB i).1.toIsPreBrownianReal.hasLaw I |>.comp hf⟩,
        Eventually.of_forall fun M => ?_⟩
      exact (originalPath M.val i).continuous.comp NNReal.continuous_coe
    constructor
    · refine ⟨⟨fun I => (hB i).2.1.toIsPreBrownianReal.hasLaw I |>.comp hf⟩,
        Eventually.of_forall fun M => ?_⟩
      exact (originalPath M.val i).continuous.comp NNReal.continuous_coe.neg
    · -- The two half-lines remain independent under the same pushforward law.
      let p : Model β φ → ℝ≥0 → ℝ := fun M t => originalPath M i t
      let n : Model β φ → ℝ≥0 → ℝ := fun M t => originalPath M i (-(t : ℝ))
      have hp : Measurable p := Measurable.of_eval fun t =>
        (ContinuousMap.measurable_eval (t : ℝ)).comp (measurable_originalPath i)
      have hneg : Measurable n := Measurable.of_eval fun t =>
        (ContinuousMap.measurable_eval (-(t : ℝ))).comp (measurable_originalPath i)
      apply ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro s t hsm htm
      have he := (hB i).2.2.measure_inter_preimage_eq_mul s t hsm htm
      rw [← hm, Measure.map_apply measurable_subtype_coe ((hp hsm).inter (hneg htm)),
        Measure.map_apply measurable_subtype_coe (hp hsm),
        Measure.map_apply measurable_subtype_coe (hneg htm)] at he
      exact he
  · intro ν' hν'
    exact (MeasurableEmbedding.subtype_coe hs).map_injective (hν'.2.1.trans hm.symm)

/-- The finite-envelope domain carries every linear exponential moment;
pinned ZH-E6 (2)–(3). -/
theorem integrable_exp_envelope {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (PolynomialModel β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (a : ℝ) : Integrable (fun M => Real.exp (a * envelope M)) P := by
  let θ : PathLaws.BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  obtain ⟨c, hc, C, hC, ht⟩ := PathLaws.polynomial_brownian_envelope_tail_provider θ 1
  obtain ⟨_, _, htail⟩ := ht (PolynomialModel β φ) P (fun i M => originalPath M.val i) hB
  have hm : Measurable (fun M : PolynomialModel β φ => envelope M) :=
    (measurable_polynomialEnvelope.comp measurable_subtype_coe).ennreal_toReal
  apply PathLaws.integrable_exp_of_gaussian_upper_tail P _ hm.aemeasurable
    (fun _ => ENNReal.toReal_nonneg) c C hc hC _ a
  intro t ht1
  apply (measure_mono ?_).trans (htail t ht1)
  intro M hM
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (zero_le_one.trans ht1)).2 hM).trans_le
    ENNReal.ofReal_toReal_le

/-- All polynomial and linear-exponential envelope moments needed for cutoff
removal, including `M^9` and `(1+M^4)exp(cM)`; pinned ZH-E6 §7.1, (3), (32). -/
theorem envelope_moments_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (PolynomialModel β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M.val i) P)
    (q c : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    Integrable (fun M => (1 + envelope M) ^ q * Real.exp (c * envelope M)) P := by
  -- Absorb polynomial growth between two neighboring exponential moments.
  have he (a : ℝ) : Integrable (fun M => Real.exp (a * (1 + envelope M))) P := by
    have h := (integrable_exp_envelope P hB a).const_mul (Real.exp a)
    convert h using 1
    ext M
    rw [mul_add, mul_one, Real.exp_add]
  have h := ProbabilityTheory.integrable_rpow_mul_exp_of_integrable_exp_mul
    (X := fun M : PolynomialModel β φ => 1 + envelope M) (v := c) (t := c + 1)
    (add_pos_of_nonneg_of_pos hc zero_lt_one).ne' (he _) (he _) hq
  have hf (M : PolynomialModel β φ) :
      Real.exp (-c) * ((1 + envelope M) ^ q * Real.exp (c * (1 + envelope M))) =
        (1 + envelope M) ^ q * Real.exp (c * envelope M) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  exact (h.const_mul (Real.exp (-c))).congr (Eventually.of_forall hf)

/-- The compact maximum has all exponential moments by reflection on both
half-lines; pinned ZH-E6 §7.2, (10). -/
theorem integrable_exp_compactMaximum {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (R : ℝ≥0) (a : ℝ) : Integrable (fun M => Real.exp (a * compactMaximum M R)) P := by
  -- Bundle the four Brownian half-lines; reflection supplies their exponential maxima.
  let W (j : Fin 2 × Bool) (M : Model β φ) : C(ℝ≥0, ℝ) :=
    ⟨fun u => originalPath M j.1 (if j.2 then (u : ℝ) else -(u : ℝ)), by
      cases j.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (originalPath M j.1).continuous.comp NNReal.continuous_coe.neg
      · exact (originalPath M j.1).continuous.comp NNReal.continuous_coe⟩
  have hw (j : Fin 2 × Bool) :
      ProbabilityTheory.IsBrownianReal (fun u M => W j M u) P := by
    rcases j with ⟨i, b⟩
    cases b
    · exact (hB i).2.1
    · exact (hB i).1
  let L (M : Model β φ) := PathLaws.pathL1Max R (fun _ : Fin 2 × Bool => 0) (fun j => W j M)
  have hbound (M : Model β φ) : compactMaximum M R ≤ L M := by
    have hl0 : 0 ≤ L M := by
      have hb := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).bddAbove_image
        (by fun_prop : Continuous (fun u => ∑ j : Fin 2 × Bool, |(0 : ℝ) + W j M u|)).continuousOn
      exact (Finset.sum_nonneg (fun j _ => abs_nonneg ((0 : ℝ) + W j M 0))).trans
        (le_csSup hb ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩)
    have hpoint (i : Fin 2) (t : Icc (-(R : ℝ)) R) : |originalPath M i t| ≤ L M := by
      let u : ℝ≥0 := ⟨|t.val|, abs_nonneg _⟩
      have hu : u ≤ R := abs_le.mpr t.property
      have hs := (PathLaws.pathL1Max_le_iff_provider R (fun _ : Fin 2 × Bool => 0)
        (fun j => W j M) (L M)).1 le_rfl u hu
      have hi (b : Bool) : |W (i, b) M u| ≤ L M := by
        simpa only [zero_add] using
          (Finset.single_le_sum (fun j _ => abs_nonneg ((0 : ℝ) + W j M u))
            (Finset.mem_univ (i, b))).trans hs
      by_cases ht : 0 ≤ t.val
      · have h := hi true
        change |originalPath M i (|t.val|)| ≤ L M at h
        rwa [abs_of_nonneg ht] at h
      · have h := hi false
        change |originalPath M i (-|t.val|)| ≤ L M at h
        rwa [abs_of_nonpos (le_of_not_ge ht), neg_neg] at h
    exact max_le ((ContinuousMap.norm_le _ hl0).2 fun t => by
      simpa only [Real.norm_eq_abs, ContinuousMap.restrict_apply] using hpoint 0 t)
      ((ContinuousMap.norm_le _ hl0).2 fun t => by
        simpa only [Real.norm_eq_abs, ContinuousMap.restrict_apply] using hpoint 1 t)
  have hm : Measurable (fun M : Model β φ => compactMaximum M R) :=
    (((ContinuousMap.continuous_restrict _).norm.measurable.comp (measurable_originalPath 0)).max
      ((ContinuousMap.continuous_restrict _).norm.measurable.comp (measurable_originalPath 1)))
  have hi := (PathLaws.brownian_exp_l1_max_moment_provider P W hw R |a|
    (fun _ => 0)).1
  apply hi.mono' (hm.const_mul a).exp.aestronglyMeasurable
  exact Eventually.of_forall fun M => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self a)
      (le_max_of_le_left (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hbound M) (abs_nonneg a)))

/-- Polynomial factors times a compact-maximum exponential are integrable;
pinned ZH-E6 §7.2, (10), (13), (17). -/
theorem compact_maximum_moments_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (R : ℝ≥0) (q c : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    Integrable (fun M => (1 + compactMaximum M R) ^ q * Real.exp (c * compactMaximum M R)) P := by
  -- Polynomial factors are absorbed between neighboring exponential moments.
  have he (a : ℝ) : Integrable (fun M => Real.exp (a * (1 + compactMaximum M R))) P := by
    have h := (integrable_exp_compactMaximum P hB R a).const_mul (Real.exp a)
    convert h using 1
    ext M
    rw [mul_add, mul_one, Real.exp_add]
  have h := ProbabilityTheory.integrable_rpow_mul_exp_of_integrable_exp_mul
    (X := fun M : Model β φ => 1 + compactMaximum M R) (v := c) (t := c + 1)
    (add_pos_of_nonneg_of_pos hc zero_lt_one).ne' (he _) (he _) hq
  apply (h.const_mul (Real.exp (-c))).congr
  apply Eventually.of_forall
  intro M
  change Real.exp (-c) * ((1 + compactMaximum M R) ^ q * Real.exp (c * (1 + compactMaximum M R)))
    = _
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The one-jump endpoint density relative to restricted Lebesgue measure;
Z `eq:Q`, retaining the printed factor in `eq:Z`. -/
theorem Q_eq_withDensity {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (x : ℝ) :
    Q M 0 x 0 = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun γ => ENNReal.ofReal (Real.exp (β.val * (hamiltonian M.val x 0 γ - γ)) / Z M 0 x 0)) := by
  have hc : Continuous (hamiltonian M.val x 0) := by
    unfold hamiltonian
    simp only [↓reduceIte]
    exact ((M.property.1 1).comp (continuous_const.add continuous_id)).add
      (((M.property.1 0).comp (continuous_const.add continuous_id)).sub continuous_const)
  have hd (γ : ℝ) : density M 0 x 0 fullCutoff (zeroTilt β) γ =
      β.val⁻¹ * Real.exp (β.val * hamiltonian M.val x 0 γ) / Z M 0 x 0 := by
    simp [density, normalization, weight, zeroTilt, environment, fullCutoff, Z]
  have hdm : Measurable (fun γ => ENNReal.ofReal (density M 0 x 0 fullCutoff (zeroTilt β) γ)) := by
    simp_rw [hd]
    exact (((Real.continuous_exp.comp (hc.const_mul _)).const_mul _).div_const
      _).measurable.ennreal_ofReal
  change (((volume.restrict (Ioi (0 : ℝ))).withDensity _).withDensity _) = _
  rw [← withDensity_mul _ (by fun_prop) hdm]
  apply congrArg (Measure.withDensity (volume.restrict (Ioi (0 : ℝ))))
  funext γ
  rw [Pi.mul_apply, hd, ← ENNReal.ofReal_mul (mul_nonneg β.property.le (Real.exp_nonneg _))]
  congr 1
  have he : Real.exp (-β.val * γ) * Real.exp (β.val * hamiltonian M.val x 0 γ) =
      Real.exp (β.val * (hamiltonian M.val x 0 γ - γ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (β.val * β.val⁻¹) *
        (Real.exp (-β.val * γ) * Real.exp (β.val * hamiltonian M.val x 0 γ)) / Z M 0 x 0 := by ring
    _ = _ := by rw [mul_inv_cancel₀ β.property.ne', one_mul, he]

/-- On the event that the earlier jump lies past the later start, the remaining
one-jump law is the later-start law; Z, `eq:mixed-sign-identification`, R, `quen_c`. -/
theorem one_jump_switch_provider {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (x y : ℝ) (hxy : x <
  y) :
    (Q M 0 x 0).restrict (Ioi (y - x)) =
      ENNReal.ofReal (entranceProbability M 0 x y 1) •
        (Q M 0 y 0).map (fun η => η + y - x) := by
  let d := y - x
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight d
  let f (a γ : ℝ) := ENNReal.ofReal (Real.exp (β.val * (hamiltonian M.val a 0 γ - γ)) / Z M 0 a 0)
  let A := Real.exp (β.val * (M.val 0 y - M.val 0 x - d)) * Z M 0 y 0 / Z M 0 x 0
  have hz (a : ℝ) : 0 < Z M 0 a 0 :=
    (partition_pos_provider M 0 a 0 fullCutoff (zeroTilt β)).2
  have hA : 0 < A := div_pos (mul_pos (Real.exp_pos _) (hz y)) (hz x)
  have hfm (a : ℝ) : Measurable (f a) := by
    have hh : Continuous (hamiltonian M.val a 0) := by
      unfold hamiltonian
      simp only [↓reduceIte]
      exact ((M.property.1 1).comp (continuous_const.add continuous_id)).add
        (((M.property.1 0).comp (continuous_const.add continuous_id)).sub continuous_const)
    exact ((Real.continuous_exp.comp ((hh.sub continuous_id).const_mul _)).div_const
      _).measurable.ennreal_ofReal
  -- Translation preserves Lebesgue measure and sends positive jumps past the later start.
  have hepre : e ⁻¹' Ioi d = Ioi (0 : ℝ) := by
    ext γ
    change d < γ + d ↔ 0 < γ
    constructor <;> intro h <;> linarith only [h]
  have hev : (volume.restrict (Ioi (0 : ℝ))).map e = volume.restrict (Ioi d) := by
    rw [← hepre, ← e.restrict_map]
    exact congrArg (fun μ : Measure ℝ => μ.restrict (Ioi d)) (map_add_right_eq_self volume d)
  -- The Hamiltonian splits into the later-start Hamiltonian plus a constant.
  have hfac (γ : ℝ) : f x γ = ENNReal.ofReal A * f y (e.symm γ) := by
    have hh : hamiltonian M.val x 0 γ - γ =
        hamiltonian M.val y 0 (γ - d) - (γ - d) + (M.val 0 y - M.val 0 x - d) := by
      have ht : y + (γ - d) = x + γ := by dsimp only [d]; ring
      simp only [hamiltonian, ↓reduceIte, ht]
      ring
    change ENNReal.ofReal _ = ENNReal.ofReal A * ENNReal.ofReal
      (Real.exp (β.val * (hamiltonian M.val y 0 (γ - d) - (γ - d))) / Z M 0 y 0)
    rw [← ENNReal.ofReal_mul hA.le, hh, mul_add, Real.exp_add]
    congr 1
    dsimp only [A]
    field_simp [(hz y).ne']
  have hp : IsProbabilityMeasure (Q M 0 y 0) :=
    (truncatedQ_probability_provider M 0 y 0 fullCutoff (zeroTilt β)).2
  have hinter : Ioi d ∩ Ioi (0 : ℝ) = Ioi d :=
    inter_eq_left.mpr (fun γ hγ => lt_trans (sub_pos.mpr hxy) hγ)
  have heq : (Q M 0 x 0).restrict (Ioi d) = ENNReal.ofReal A • (Q M 0 y 0).map e := by
    rw [Q_eq_withDensity M x, restrict_withDensity measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      hinter, Q_eq_withDensity M y,
      PathLaws.map_withDensity_equiv _ e _ (hfm y), hev,
      ← withDensity_smul' (ENNReal.ofReal A) _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    exact Eventually.of_forall hfac
  -- Total mass identifies the constant as the entrance probability.
  have hmass : (Q M 0 x 0) (Ioi d) = ENNReal.ofReal A := by
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply,
      smul_eq_mul, measure_univ, mul_one] using congrArg (fun μ : Measure ℝ => μ univ) heq
  have heA : ENNReal.ofReal (entranceProbability M 0 x y 1) = ENNReal.ofReal A := by
    unfold entranceProbability
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    change ENNReal.ofReal ((Q M 0 x 0) (Ioi d)).toReal = _
    rw [hmass, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  rw [heA]
  convert heq using 1
  congr 2
  funext η
  change η + y - x = η + (y - x)
  ring

/-- A compact-maximum bound for both continuous convolution versions, used
before finite-cutoff differentiation; pinned ZH-E6 §7.3, (13), and after (27). -/
theorem compact_mollification_bound_provider (φ : ℝ → ℝ) (hφ : is_mollifier φ) (ε : PositiveReal)
    (R : ℝ≥0) (hR : tsupport φ ⊆ Icc (-(R : ℝ)) R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : PositiveReal) (M : Model β φ) (T : ℝ≥0) (i : Fin 2) (t : ℝ),
      |t| ≤ T → |environment M ⟨ε.val, ε.property.le⟩ i t| + |noise M ε i t| ≤
        C * compactMaximum M (T + R * ⟨ε.val, ε.property.le⟩) := by
  let k : ℝ → ℝ := fun r => ε.val⁻¹ * φ (r / ε.val)
  let d : ℝ → ℝ := fun r => (ε.val⁻¹) ^ 2 * deriv φ (r / ε.val)
  obtain ⟨hkc, hk, hdc, hdcnt, _⟩ := mollifier_kernel_calculus φ hφ ε
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hdi : Integrable d := hdcnt.integrable_of_hasCompactSupport hdc
  let C := 2 * (∫ r, |k r|) + (∫ r, |d r|) + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro β M T i t ht
  let S := compactMaximum M (T + R * ⟨ε.val, ε.property.le⟩)
  have hS : 0 ≤ S := le_max_of_le_left (norm_nonneg _)
  -- Every spatial evaluation in the support lies in the enlarged compact interval.
  have hpoint (u : ℝ) (hu : |u| ≤ T + R * ε.val) : |M.val i u| ≤ S := by
    have hnorm : |M.val i u| ≤ ‖(originalPath M i).restrict
        (Icc (-((T : ℝ) + R * ε.val)) ((T : ℝ) + R * ε.val))‖ := by
      simpa only [Real.norm_eq_abs, ContinuousMap.restrict_apply, originalPath,
        ContinuousMap.coe_mk] using
        ((originalPath M i).restrict (Icc (-((T : ℝ) + R * ε.val)) ((T : ℝ) + R *
          ε.val))).norm_coe_le_norm
          ⟨u, abs_le.mp hu⟩
    fin_cases i
    · exact hnorm.trans (le_max_left _ _)
    · exact hnorm.trans (le_max_right _ _)
  have hsupport (r : ℝ) (hr : r / ε.val ∈ tsupport φ) : |r| ≤ R * ε.val := by
    have h := abs_le.mpr (hR hr)
    rw [abs_div, abs_of_pos ε.property] at h
    exact (div_le_iff₀ ε.property).mp h
  have hsp (r : ℝ) (hr : |r| ≤ R * ε.val) :
      |M.val i (t - r)| ≤ S ∧ |M.val i (-r)| ≤ S := by
    exact ⟨hpoint _ ((abs_sub _ _).trans (add_le_add ht hr)),
      hpoint _ (by rw [abs_neg]; exact hr.trans (le_add_of_nonneg_left T.coe_nonneg))⟩
  have hkb (r : ℝ) : |k r * (M.val i (t - r) - M.val i (-r))| ≤ |k r| * (2 * S) := by
    by_cases hr : φ (r / ε.val) = 0
    · simp only [k, hr, mul_zero, abs_zero, zero_mul, le_refl]
    · have hp := hsp r (hsupport r (subset_tsupport φ (show r / ε.val ∈ Function.support φ from
      hr)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hp.1,
        hp.2])) (abs_nonneg _)
  have hdb (r : ℝ) : |d r * M.val i (t - r)| ≤ |d r| * S := by
    by_cases hr : deriv φ (r / ε.val) = 0
    · simp only [d, hr, mul_zero, abs_zero, zero_mul, le_refl]
    · have hs := support_deriv_subset hr
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hsp r (hsupport r hs)).1 (abs_nonneg _)
  have hb := norm_integral_le_of_norm_le
    (f := fun r => k r * (M.val i (t - r) - M.val i (-r))) (hki.norm.mul_const (2 * S))
    (Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using hkb r)
  have hn := norm_integral_le_of_norm_le (f := fun r => d r * M.val i (t - r)) (hdi.norm.mul_const
    S)
    (Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using hdb r)
  rw [integral_mul_const] at hb hn
  have he : environment M ⟨ε.val, ε.property.le⟩ i t =
      ∫ r, k r * (M.val i (t - r) - M.val i (-r)) := by
    simp only [environment, ε.property.ne', ↓reduceDIte, mollifiedEnvironment, smoothingIntegrand]
    rfl
  have hnoise : noise M ε i t = ∫ r, d r * M.val i (t - r) := by
    have h := integral_sub_left_eq_self (fun r => d r * M.val i (t - r)) volume t
    simpa only [sub_sub_cancel, d, noise, slopeIntegrand] using h
  rw [he, hnoise]
  change |∫ r, k r * (M.val i (t - r) - M.val i (-r))| + |∫ r, d r * M.val i (t - r)| ≤ C * S
  simp only [Real.norm_eq_abs] at hb hn
  dsimp only [C]
  nlinarith only [hb, hn, hS]

/-- The finite polynomial envelope bounds every compact maximum;
pinned ZH-E6 (2), (10). -/
theorem compactMaximum_le_envelope {β : PositiveReal} {φ : ℝ → ℝ}
    (M : PolynomialModel β φ) (T : ℝ≥0) :
    compactMaximum M.val T ≤ envelope M * (1 + (T : ℝ) ^ (3 / 4 : ℝ)) := by
  let θ : PathLaws.BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  have h := PathLaws.polynomialBrownianEnvelope_bound_provider θ
    (fun i => originalPath M.val i) M.property.ne
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have hn (i : Fin 2) : ‖(originalPath M.val i).restrict (Icc (-(T : ℝ)) T)‖ ≤
      envelope M * (1 + (T : ℝ) ^ (3 / 4 : ℝ)) := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hE
      (by positivity : 0 ≤ 1 + (T : ℝ) ^ (3 / 4 : ℝ)))).2
    intro t
    change |M.val.val i t.val| ≤ _
    exact (h.2 i t.val).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr t.property)
        (show (0 : ℝ) ≤ 3 / 4 by norm_num))) hE)
  exact max_le (hn 0) (hn 1)

/-- The smoothed paths and noise have polynomial growth for every fixed
positive scale; pinned ZH-E6 §7.3, (4). The constant is independent of `β`. -/
theorem mollified_polynomial_growth_provider (φ : ℝ → ℝ) (hφ : is_mollifier φ) (ε : PositiveReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : PositiveReal) (M : PolynomialModel β φ) (i : Fin 2) (t : ℝ),
      |environment M.val ⟨ε.val, ε.property.le⟩ i t| + |noise M.val ε i t| ≤
        C * envelope M * (1 + |t| ^ (3 / 4 : ℝ)) := by
  -- Compact support reduces convolution estimates to an enlarged path maximum.
  obtain ⟨r, hr, hs⟩ := hφ.2.2.1.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : tsupport φ ⊆ Icc (-(R : ℝ)) R := by
    intro u hu
    change -r ≤ u ∧ u ≤ r
    exact abs_le.mp (by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hs hu)
  obtain ⟨A, hA, hbound⟩ := compact_mollification_bound_provider φ hφ ε R hR
  let D := 1 + ((R : ℝ) * ε.val) ^ (3 / 4 : ℝ)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.rpow_nonneg (mul_nonneg R.coe_nonneg ε.property.le) _)
  refine ⟨A * D, mul_pos hA hD, fun β M i t => ?_⟩
  have hg : 1 + (|t| + R * ε.val) ^ (3 / 4 : ℝ) ≤ (1 + |t| ^ (3 / 4 : ℝ)) * D := by
    have ha := Real.rpow_add_le_add_rpow (abs_nonneg t) (mul_nonneg R.coe_nonneg ε.property.le)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hp := mul_nonneg (Real.rpow_nonneg (abs_nonneg t) (3 / 4 : ℝ))
      (Real.rpow_nonneg (mul_nonneg R.coe_nonneg ε.property.le) (3 / 4 : ℝ))
    dsimp only [D]
    nlinarith only [ha, hp]
  calc
    _ ≤ A * compactMaximum M.val (⟨|t|, abs_nonneg t⟩ + R * ⟨ε.val, ε.property.le⟩) :=
      hbound β M.val ⟨|t|, abs_nonneg t⟩ i t le_rfl
    _ ≤ A * (envelope M * (1 + (|t| + R * ε.val) ^ (3 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (compactMaximum_le_envelope M _) hA.le
    _ ≤ A * (envelope M * ((1 + |t| ^ (3 / 4 : ℝ)) * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg ENNReal.toReal_nonneg) hA.le
    _ = _ := by ring

/-- The weighted spatial-insertion tail before Jensen is invoked;
pinned ZH-E6 §7.3, (5a). The random majorant is only pathwise. -/
theorem weighted_spatial_tail_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (ε : PositiveReal) (K : Set ℝ) (hK : IsCompact K) (ℓ : Tilt β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ) (a : ℝ), a ∈ K → ∀ t : ℝ, 0 ≤ t →
      Real.exp (ℓ.val * t + β.val * (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t -
        t)) *
        (1 + |noise M.val ε 0 (a + t) - noise M.val ε 0 a + noise M.val ε 1 (a + t)|) ≤
      C * (1 + envelope M) * Real.exp (C * envelope M + C * envelope M ^ 4) *
        (1 + t ^ (3 / 4 : ℝ)) * Real.exp (-(β.val - ℓ.val) * t / 2) := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  obtain ⟨A, hA, hg⟩ := mollified_polynomial_growth_provider φ hφ ε
  let D := 3 * A * (1 + R ^ (3 / 4 : ℝ))
  let b := β.val * D
  let δ := (β.val - ℓ.val) / 2
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) hA) (by positivity)
  have hb : 0 < b := mul_pos β.property hD
  have hδ : 0 < δ := half_pos (sub_pos.mpr ℓ.property.2)
  have hrem : 0 ≤ b ^ 4 / δ ^ 3 := div_nonneg (pow_nonneg hb.le _) (pow_nonneg hδ.le _)
  let C := 1 + D + b + b ^ 4 / δ ^ 3
  have hC : 0 < C := by dsimp only [C]; linarith only [hD, hb, hrem]
  have hCD : 1 + D ≤ C := by dsimp only [C]; linarith only [hb, hrem]
  have hCb : b ≤ C := by dsimp only [C]; linarith only [hD, hrem]
  have hCr : b ^ 4 / δ ^ 3 ≤ C := by dsimp only [C]; linarith only [hD, hb]
  refine ⟨C, hC, fun M a ha t ht => ?_⟩
  let E := envelope M
  let H := hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) a 0 t
  let N := noise M.val ε 0 (a + t) - noise M.val ε 0 a + noise M.val ε 1 (a + t)
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hp : 0 ≤ t ^ (3 / 4 : ℝ) := Real.rpow_nonneg ht _
  have haR : |a| ≤ R := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKR ha
  have hpow : |a + t| ^ (3 / 4 : ℝ) ≤ R ^ (3 / 4 : ℝ) + t ^ (3 / 4 : ℝ) :=
    (Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le a t).trans (by
      rw [abs_of_nonneg ht]
      exact add_le_add haR le_rfl))
      (by norm_num)).trans (Real.rpow_add_le_add_rpow hR.le ht (by norm_num) (by norm_num))
  have hpa := Real.rpow_le_rpow (abs_nonneg a) haR (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  -- Sum the three path/noise bounds along the one-jump Hamiltonian.
  have hbound : |H| + |N| ≤ D * E * (1 + t ^ (3 / 4 : ℝ)) := by
    have h0 := hg β M 0 (a + t)
    have h1 := hg β M 1 (a + t)
    have h2 := hg β M 0 a
    have hs : 0 ≤ R ^ (3 / 4 : ℝ) := Real.rpow_nonneg hR.le _
    have hpoly : 2 * (1 + |a + t| ^ (3 / 4 : ℝ)) + (1 + |a| ^ (3 / 4 : ℝ)) ≤
        3 * (1 + R ^ (3 / 4 : ℝ)) * (1 + t ^ (3 / 4 : ℝ)) := by
      nlinarith only [hpow, hpa, hp, mul_nonneg hs hp]
    have hm := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hA.le hE)
    have hh := abs_add_le (environment M.val ⟨ε.val, ε.property.le⟩ 1 (a + t))
      (environment M.val ⟨ε.val, ε.property.le⟩ 0 (a + t) - environment M.val ⟨ε.val, ε.property.le⟩
        0 a)
    have hh' := abs_sub (environment M.val ⟨ε.val, ε.property.le⟩ 0 (a + t)) (environment M.val
      ⟨ε.val, ε.property.le⟩ 0 a)
    have hn := abs_add_le (noise M.val ε 0 (a + t) - noise M.val ε 0 a) (noise M.val ε 1 (a + t))
    have hn' := abs_sub (noise M.val ε 0 (a + t)) (noise M.val ε 0 a)
    dsimp only [H, hamiltonian, N, D]
    simp only [↓reduceIte]
    nlinarith only [h0, h1, h2, hm, hh, hh', hn, hn']
  have hHB : H ≤ D * E * (1 + t ^ (3 / 4 : ℝ)) :=
    (le_abs_self H).trans ((le_add_of_nonneg_right (abs_nonneg N)).trans hbound)
  have hNB : |N| ≤ D * E * (1 + t ^ (3 / 4 : ℝ)) :=
    (le_add_of_nonneg_left (abs_nonneg H)).trans hbound
  -- Young's inequality leaves half of the strictly positive exponential decay.
  have hy := PathLaws.mul_rpow_three_quarters_le (b * E) δ t (mul_nonneg hb.le hE) hδ ht
  have he : ℓ.val * t + β.val * (H - t) ≤ C * E + C * E ^ 4 - δ * t := by
    have hh := mul_le_mul_of_nonneg_left hHB β.property.le
    have hc1 := mul_le_mul_of_nonneg_right hCb hE
    have hc4 := mul_le_mul_of_nonneg_right hCr (pow_nonneg hE 4)
    dsimp only [b, δ] at hy ⊢
    rw [mul_pow, mul_div_right_comm] at hy
    dsimp only [b, δ] at hc1 hc4
    nlinarith only [hh, hy, hc1, hc4]
  have hi : 1 + |N| ≤ C * (1 + E) * (1 + t ^ (3 / 4 : ℝ)) := by
    have hc := mul_le_mul_of_nonneg_right hCD (show 0 ≤ 1 + E by positivity)
    have hh : 1 + D * E ≤ C * (1 + E) := by nlinarith only [hc, hE, hD]
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1 + t ^ (3 / 4 : ℝ) by positivity)
    nlinarith only [hNB, hm, hp]
  have heq : Real.exp (C * E + C * E ^ 4 - δ * t) =
      Real.exp (C * E + C * E ^ 4) * Real.exp (-(β.val - ℓ.val) * t / 2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [δ]
    ring
  change Real.exp (ℓ.val * t + β.val * (H - t)) * (1 + |N|) ≤ _
  calc
    _ ≤ Real.exp (C * E + C * E ^ 4 - δ * t) * (C * (1 + E) * (1 + t ^ (3 / 4 : ℝ))) :=
      mul_le_mul (Real.exp_le_exp.mpr he) hi (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [heq]; ring

end PathLaws.StationaryOneLevel
