/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P18ExplicitDensity.DriftCorrectedProcess
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P18ExplicitDensity.CompensatedBrownianExponential
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ExplicitDensityProduct
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.Process.Stopping

/-! # Explicit density -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology



/-- Bayes' formula transfers a reference martingale weighted by the conditional density to a true
martingale under the density measure; [BI-4.5]. -/
theorem martingale_withDensity_of_density_smul_provider {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace
    E] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (ρ : Ω → ℝ) (hρint
      : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω)
    (hρone : (∫ ω, ρ ω ∂P) = 1) (L : Iic T → Ω → ℝ) (hLcond : ∀ u : Iic T, P[ρ | ℱ u.val] =ᵐ[P] L u)
      (X : Iic T → Ω → E) (hXmeas : ∀ u,
    StronglyMeasurable[ℱ u.val] (X u)) (hLX : Martingale (fun u ω => L u ω • X u ω)
      (finiteHorizonFiltration ℱ T) P) : Martingale X
    (finiteHorizonFiltration ℱ T) (P.withDensity (fun ω => ENNReal.ofReal (ρ ω))) ∧ ∀ u : Iic T,
      Integrable (X u) (P.withDensity (fun ω =>
    ENNReal.ofReal (ρ ω))) := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (ρ ω))
  have hQ : IsProbabilityMeasure Q := (probability_and_equivalence_of_density hρint hρpos hρone).1
  -- The time-u weighted integrability transfers to the terminal density law.
  have hint (u : Iic T) : Integrable (X u) Q := by
    apply integrable_density_of_integrable_condExp_smul (ℱ.le u.val) hρint hρpos (hXmeas u)
    exact (hLX.integrable u).congr ((hLcond u).symm.smul EventuallyEq.rfl)
  refine ⟨⟨hXmeas, ?_⟩, hint⟩
  intro s t hst
  -- Bayes reduces the Q-conditional expectation to a weighted P-expectation.
  have hbayes := (condExp_withDensity_bayes_provider (ℱ s.val) (ℱ.le s.val) ρ hρint hρpos hρone
      (X t)
    (hint t)).2
  have hρXt := (integrable_positive_density_iff hρint hρpos (X t)).mp (hint t)
  have hpull : P[(fun ω => ρ ω • X t ω) | ℱ t.val] =ᵐ[P] fun ω => L t ω • X t ω
    := (condExp_smul_of_aestronglyMeasurable_right hρint hρXt
      (hXmeas t).aestronglyMeasurable).trans ((hLcond t).smul EventuallyEq.rfl)
  -- The tower property and the reference martingale identify the numerator.
  have hnum : P[(fun ω => ρ ω • X t ω) | ℱ s.val] =ᵐ[P] fun ω => L s ω • X s ω
    := (condExp_condExp_of_le (ℱ.mono hst) (ℱ.le t.val)).symm.trans
      ((condExp_congr_ae hpull).trans (hLX.condExp_ae_eq hst))
  apply (withDensity_absolutelyContinuous P _).ae_eq
  filter_upwards [hbayes, hnum, hLcond s,
      condExp_pos_of_ae_pos (ℱ.le s.val) hρint hρpos] with ω hb hn
    hl hp
  change Q[X t | ℱ s.val] ω = X s ω
  rw [hb, hn, ← hl, smul_smul, inv_mul_cancel₀ (ne_of_gt hp), one_smul]


/-- The drift correction uses ordinary integrable time sections at every sample and endpoint; no
exceptional or out-of-domain value is needed; [BI-4.5]. -/
theorem driftCorrectedProcess_time_integrable_provider {Ω E : Type*} [NormedAddCommGroup E]
 {T : ℝ≥0} (U : Ω →
    C(Iic T, E)) (u : Iic T) (ω : Ω) : Integrable (fun v : Iic T => U ω v) ((occupationTimeMeasure
      T).restrict {v | v ≤ u}) := by
  -- A continuous function on the compact time carrier is integrable for
  -- the finite occupation measure and every restricted endpoint measure.
  exact (U ω).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The compensated exponential has its deterministic Gaussian modulus, uniformly over samples, and
is bounded on the finite time interval; [BI-4.5]. -/
theorem compensatedBrownianExponential_norm_provider {Ω ι : Type*} [Fintype ι] {T : ℝ≥0} (X : Iic T
  → Ω → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι)
    (u : Iic T) (ω : Ω) : ‖compensatedBrownianExponential X θ u ω‖ = Real.exp (‖θ‖ ^ 2 *
        (u.val : ℝ) /
      2) ∧ ‖compensatedBrownianExponential X θ u ω‖ ≤
    Real.exp (‖θ‖ ^ 2 * (T : ℝ) / 2) := by
  -- The imaginary inner product has zero real part.
  have hn : ‖compensatedBrownianExponential X θ u ω‖ = Real.exp (‖θ‖ ^ 2 * (u.val : ℝ) / 2) := by
    rw [compensatedBrownianExponential, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add]
  refine ⟨hn, ?_⟩
  -- The squared norm is nonnegative, so the modulus increases with time.
  rw [hn]
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr u.property)
      (sq_nonneg
    ‖θ‖)) (by norm_num)

/-- Continuous adapted drift paths give an adapted corrected process in the original filtration, as
required in [BI-4.5]. -/
theorem driftCorrectedProcess_measurable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup
  E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
      (B : Iic T → Ω → E) (hB : ∀ u, Measurable[ℱ u.val]
    (B u)) (U : Ω → C(Iic T, E)) (hU : ∀ u, Measurable[ℱ u.val] (fun ω => U ω u)) (u : Iic T) :
      Measurable[ℱ u.val] (driftCorrectedProcess B U u) := by
  exact (hB u).sub (measurable_time_integral_of_continuous_adapted U hU u)

/-- The ordinary integrated drift has continuous paths, so subtracting it preserves almost sure
continuity; [BI-4.5]. -/
theorem driftCorrectedProcess_continuous {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup
  E] [NormedSpace ℝ E] {T : ℝ≥0}
    {P : Measure Ω} (B : Iic T → Ω → E) (hB : ∀ᵐ ω ∂P, Continuous (fun u => B u ω)) (U : Ω → C(Iic
      T, E)) : ∀ᵐ ω ∂P, Continuous (fun u =>
    driftCorrectedProcess B U u ω) := by
  filter_upwards [hB] with ω hω using hω.sub (continuous_time_cumulative (U ω) (U ω).continuous).2

/-- The negative integrated drift is a continuous adapted process of finite variation, so it is a
permitted state correction in Itô's formula; [BI-4.5]. -/
theorem integratedDrift_finiteVariation {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {ℱ :
  Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} (U : Ω →
    C(Iic T, EuclideanSpace ℝ ι)) (hU : ∀ u, Measurable[ℱ u.val] (fun ω => U ω u)) :
      IsContinuousFiniteVariationProcess (fun u ω => -(∫ v in Iic u, U ω
    v ∂occupationTimeMeasure T)) P := by
  refine ⟨fun u => ((measurable_time_integral_of_continuous_adapted U hU u).neg).mono (ℱ.le u.val)
    le_rfl, ?_, ?_⟩
  · exact Eventually.of_forall (fun ω =>
      (continuous_time_cumulative (U ω) (U ω).continuous).2.neg)
  · exact Eventually.of_forall (fun ω =>
      (isometry_neg : Isometry (fun x : EuclideanSpace ℝ ι
        => -x)).lipschitzWith.comp_boundedVariationOn
        (boundedVariation_time_cumulative_of_integrable (U ω)
          ((U ω).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))))

/-- The integrated drift vanishes at the initial endpoint, including a zero horizon, so the
correction preserves a zero starting point; [BI-4.5]. -/
theorem driftCorrectedProcess_zero {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {T : ℝ≥0} (B : Iic T → Ω → E) (U : Ω →
    C(Iic T, E)) (ω : Ω) : driftCorrectedProcess B U ⟨0, T.val_nonneg⟩ ω = B
        ⟨0, T.val_nonneg⟩ ω := by
  have hs : (Iic (⟨0, T.val_nonneg⟩ : Iic T)) = {⟨0, T.val_nonneg⟩} := by
    ext v
    exact ⟨fun hv => Subtype.ext (le_antisymm hv (bot_le : 0 ≤ v.val)), fun hv => by
        have hv' : v = ⟨0, T.val_nonneg⟩ := Set.mem_singleton_iff.mp hv
        subst v
        exact le_rfl⟩
  change B ⟨0, T.val_nonneg⟩ ω - ∫ v in Iic (⟨0,
      T.val_nonneg⟩ : Iic T), U ω v ∂occupationTimeMeasure T = B ⟨0, T.val_nonneg⟩ ω
  rw [hs, integral_singleton, measureReal_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
    sub_zero]

/-- A compensated-exponential martingale determines the conditional Gaussian characteristic function
of each increment; [BI-4.5]. -/
theorem conditional_charFun_of_compensated_martingale {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] {P : Measure Ω} {ℱ :
    Filtration ℝ≥0 mΩ} {T : ℝ≥0} (X : Iic T → Ω → EuclideanSpace ℝ ι) (hX : ∀ u, Measurable[ℱ u.val]
      (X u)) (θ : EuclideanSpace ℝ ι) (hM : Martingale
    (compensatedBrownianExponential X θ) (finiteHorizonFiltration ℱ T) P) (s t : Iic T) (hst : s
      ≤ t) : Integrable (fun ω => Complex.exp (Complex.I *
    (inner ℝ θ (X t ω - X s ω) : ℂ))) P ∧ P[(fun ω => Complex.exp (Complex.I * (inner ℝ θ (X t ω - X
      s ω) : ℂ))) | ℱ s.val] =ᵐ[P] fun _ => (Real.exp
    (-(((t.val : ℝ) - (s.val : ℝ)) * ‖θ‖ ^ 2) / 2) : ℂ) := by
  let c := fun u : Iic T => ‖θ‖ ^ 2 * (u.val : ℝ) / 2
  let q := fun ω => Complex.exp (-Complex.I * (inner ℝ θ (X s ω) : ℂ) - (c t : ℂ))
  have hq : StronglyMeasurable[ℱ s.val] q := by
    apply Measurable.stronglyMeasurable
    exact Complex.continuous_exp.measurable.comp ((measurable_const.mul ((continuous_const.inner
      continuous_id).measurable.comp
        (hX s)).complex_ofReal).sub measurable_const)
  -- The past factor has a deterministic modulus, so its product is integrable.
  have hqn (ω : Ω) : ‖q ω‖ = Real.exp (-c t) := by
    rw [Complex.norm_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
      Complex.neg_im, Complex.I_im, Complex.ofReal_im,
      neg_zero, zero_mul, mul_zero, sub_zero, zero_sub]
  have hprod : Integrable (fun ω => q ω * compensatedBrownianExponential X θ t ω) P :=
    (hM.integrable t).bdd_mul (hq.mono (ℱ.le s.val)).aestronglyMeasurable (Eventually.of_forall
        (fun ω
      => (hqn ω).le))
  -- Multiplying by the past factor removes the compensation at the right endpoint.
  have heq (ω : Ω) : q ω * compensatedBrownianExponential X θ t ω = Complex.exp (Complex.I * (inner
    ℝ θ (X t ω - X s ω) : ℂ)) := by
    rw [compensatedBrownianExponential, ← Complex.exp_add, inner_sub_right]
    congr 1
    dsimp only [c]
    push_cast
    ring
  have hchar : Integrable (fun ω => Complex.exp (Complex.I * (inner ℝ θ (X t ω - X s ω) : ℂ))) P
    := hprod.congr (Eventually.of_forall heq)
  refine ⟨hchar, ?_⟩
  -- Pull the past factor outside the martingale conditional expectation.
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hq hprod
    (hM.integrable t)
  have hm : P[compensatedBrownianExponential X θ t | ℱ s.val] =ᵐ[P] compensatedBrownianExponential X
      θ
    s := hM.condExp_ae_eq hst
  have hpast (ω : Ω) : q ω * compensatedBrownianExponential X θ s ω =
      (Real.exp (-(((t.val : ℝ) - (s.val
    : ℝ)) * ‖θ‖ ^ 2) / 2) : ℂ) := by
    rw [compensatedBrownianExponential, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    dsimp only [q, c]
    push_cast
    ring
  refine (condExp_congr_ae (Eventually.of_forall heq)).symm.trans ?_
  filter_upwards [hpull, hm] with ω hp hmω
  change P[(fun ω => q ω * compensatedBrownianExponential X θ t ω) | ℱ s.val] ω = _
  change P[(fun ω => q ω * compensatedBrownianExponential X θ t ω) | ℱ s.val] ω = q ω *
    P[compensatedBrownianExponential X θ t | ℱ s.val] ω at hp
  rw [hp, hmω, hpast]

/-- Deterministic conditional characteristic functions identify a vector law and its independence of
the conditioning sigma-algebra; [BI-4.5]. -/
theorem hasLaw_and_indep_of_conditional_charFun {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℳ :
    MeasurableSpace Ω} (hℳ : ℳ ≤ mΩ) (X : Ω → EuclideanSpace ℝ ι) (hX : Measurable[mΩ] X) (ν :
      Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (hc : ∀ θ : EuclideanSpace ℝ ι, Integrable (fun ω => Complex.exp ((inner ℝ (X ω) θ : ℂ) *
      Complex.I)) P ∧ P[(fun ω => Complex.exp ((inner ℝ (X ω)
    θ : ℂ) * Complex.I)) | ℳ] =ᵐ[P] fun _ => charFun ν θ) : HasLaw X ν P ∧ Indep
      (MeasurableSpace.comap X inferInstance) ℳ P := by
  let : MeasurableSpace Ω := mΩ
  -- Restrict to each past event and identify the resulting finite measure
  -- by all its characteristic functions.
  have hmap (A : Set Ω) (hA : MeasurableSet[ℳ] A) : (P.restrict A).map X = (P A).toNNReal • ν := by
    apply Measure.ext_of_charFun
    funext θ; rw [charFun_apply, integral_map (hX.aemeasurable.restrict) (by fun_prop),
      charFun_apply, integral_smul_nnreal_measure]
    have hset := setIntegral_condExp hℳ (hc θ).1 hA
    rw [integral_congr_ae (ae_restrict_of_ae (hc θ).2), setIntegral_const] at hset; exact hset.symm
  -- The event of probability one gives the unconditional law.
  have hlaw : HasLaw X ν P := by
    refine { aemeasurable := hX.aemeasurable, map_eq := ?_ }
    simpa only [Measure.restrict_univ, measure_univ, ENNReal.toNNReal_one, one_smul] using hmap
      Set.univ MeasurableSet.univ
  refine ⟨hlaw, (Indep_iff _ _ P).mpr ?_⟩
  -- Evaluation on a measurable target set gives the rectangle identity.
  rintro _ A ⟨D, hD, rfl⟩ hA
  have he := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) => μ D) (hmap A hA)
  rw [Measure.map_apply hX hD, Measure.restrict_apply (hX hD), smul_apply] at he
  change P (X ⁻¹' D ∩ A) = ((P A).toNNReal : ℝ≥0∞) * ν D at he
  rw [ENNReal.coe_toNNReal (measure_ne_top P A)] at he
  have hDlaw : P (X ⁻¹' D) = ν D := by
    rw [← hlaw.map_eq, Measure.map_apply hX hD]
  rw [hDlaw, mul_comm]; exact he

/-- Continuous adapted processes starting at zero are standard vector Brownian motions when every
compensated exponential is a martingale; [BI-4.5]. -/
theorem isBrownianVectorOn_of_compensated_martingale {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype
  ι] [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (X : Iic T → Ω → EuclideanSpace ℝ ι)
      (hzero : ∀ᵐ ω ∂P, X ⟨0, T.val_nonneg⟩ ω = 0) (hmeas : ∀ u,
    Measurable[ℱ u.val] (X u)) (hcont : ∀ᵐ ω ∂P, Continuous (fun u => X u ω)) (hM : ∀ θ,
      Martingale (compensatedBrownianExponential X θ)
    (finiteHorizonFiltration ℱ T) P) : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T X P := by
  -- The conditional characteristic functions identify each increment law
  -- and its independence of the original specified past.
  have hinc (s t : Iic T) (hst : s ≤ t) := by
    let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) (((t.val : ℝ) - (s.val : ℝ)) •
        (1 : Matrix ι
      ι ℝ))
    have hpos : (((t.val : ℝ) - (s.val : ℝ)) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
    have hgauss (θ : EuclideanSpace ℝ ι) : charFun ν θ = (Real.exp (-(((t.val : ℝ) - (s.val : ℝ)) *
        ‖θ‖
      ^ 2) / 2) : ℂ) := by
      have hquad : dotProduct θ (Matrix.mulVec (((t.val : ℝ) - (s.val : ℝ)) • (1 : Matrix ι ι ℝ)) θ)
        = ((t.val : ℝ) - (s.val : ℝ)) * ‖θ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [charFun_multivariateGaussian hpos, inner_zero_right, hquad, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hchar (θ : EuclideanSpace ℝ ι) := conditional_charFun_of_compensated_martingale X hmeas θ
      (hM θ) s t hst
    have htest (θ : EuclideanSpace ℝ ι) : (fun ω => Complex.exp ((inner ℝ (X t ω - X s ω) θ : ℂ) *
      Complex.I)) =
        (fun ω => Complex.exp (Complex.I * (inner ℝ θ (X t ω - X s ω) : ℂ))) := by
      funext ω; rw [real_inner_comm, mul_comm]
    exact hasLaw_and_indep_of_conditional_charFun (ℱ.le s.val) (fun ω => X t ω - X s ω)
      (((hmeas t).mono (ℱ.le t.val) le_rfl).sub ((hmeas s).mono (ℱ.le s.val) le_rfl)) ν
      (fun θ => by
        rw [htest θ]; exact ⟨(hchar θ).1, (hchar θ).2.trans (Eventually.of_forall (fun _ => (hgauss
          θ).symm))⟩)
  exact ⟨inferInstance, Matrix.PosSemidef.one, hzero, hmeas, hcont, fun s t hst => (hinc s t hst).1,
    fun s t hst => (hinc s t hst).2⟩

/-- The positive time compensation cancels the Brownian covariance contraction for the imaginary
linear exponential test; [BI-4.5]. -/
theorem complexExpLinearC12_brownian_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (θ
  : EuclideanSpace ℝ ι) (u : Iic T) (x :
    EuclideanSpace ℝ ι) : (complexExpLinearC12 T (‖θ‖ ^ 2 / 2) (Complex.I • (Complex.ofRealCLM.comp
      (innerSL ℝ θ)))).generator (1 : Matrix ι ι ℝ) u x
    = 0 := by
  let l := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ θ))
  have hl (i : ι) : l (EuclideanSpace.single i 1) = Complex.I * (θ i : ℂ) := by
    simp only [l, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul]
  rw [complexExpLinearC12_generator]
  change _ + (1 / 2 : ℂ) * ∑ i, ∑ j, ((1 : Matrix ι ι ℝ) i j : ℂ) *
    (Complex.exp _ * l (EuclideanSpace.single i 1) * l (EuclideanSpace.single j 1)) = 0
  simp only [Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hl]
  let z := Complex.exp (((‖θ‖ ^ 2 / 2 * (u.val : ℝ) : ℝ) : ℂ) + l x)
  have hterm (i : ι) : z * (Complex.I * (θ i : ℂ)) * (Complex.I * (θ i : ℂ)) = -z * ((θ i : ℂ) ^ 2)
    := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  change ((‖θ‖ ^ 2 / 2 : ℝ) : ℂ) * z + (1 / 2 : ℂ) * ∑ i, z * (Complex.I * (θ i : ℂ)) * (Complex.I *
    (θ i : ℂ)) = 0
  simp_rw [hterm, ← Complex.ofReal_pow]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

/-- The corrected compensated exponential has the local Brownian integrals and Stieltjes drift given
by Itô's formula; [BI-4.5]. -/
theorem exists_compensated_exponential_local_integrals {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hU : ∀ u, Measurable[ℱ u.val] (fun ω => U ω u))
    (θ : EuclideanSpace ℝ ι) :
    let A := fun u ω => -(∫ v in Iic u, U ω v ∂occupationTimeMeasure T)
    let E := compensatedBrownianExponential (driftCorrectedProcess B U) θ
    let l := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ θ))
    ∃ J K : ι → Iic T → Ω → ℝ, (∀ i, IsLocalBrownianIntegral hB i (fun u ω => (E u ω * l
      (EuclideanSpace.single i 1)).re) (J i)) ∧
      (∀ i, IsLocalBrownianIntegral hB i (fun u ω => (E u ω * l (EuclideanSpace.single i 1)).im) (K
        i)) ∧
      ∀ᵐ ω ∂P, ∃ hv : BoundedVariationOn (fun u => A u ω) univ, hv.vectorMeasure.Integrable (fun u
        => E u ω • l) ∧
        ∀ s t : Iic T, s ≤ t → E t ω - E s ω = (∑ i, (((J i t ω - J i s ω : ℝ) : ℂ) + Complex.I *
          ((K i t ω - K i s ω : ℝ) : ℂ))) +
          ∫ᵛ v in Ioc s t, E v ω • l ∂[(ContinuousLinearMap.apply ℝ ℂ).flip; hv.vectorMeasure] := by
  let A := fun u ω => -(∫ v in Iic u, U ω v ∂occupationTimeMeasure T)
  let E := compensatedBrownianExponential (driftCorrectedProcess B U) θ
  let l := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ θ))
  let F := complexExpLinearC12 T (‖θ‖ ^ 2 / 2) l
  have hA := integratedDrift_finiteVariation U hU (P := P)
  have hAa (u : Iic T) : Measurable[ℱ u.val] (A u) :=
      (measurable_time_integral_of_continuous_adapted
    U hU u).neg
  have hstate (u : Iic T) (ω : Ω) : B u ω + A u ω = driftCorrectedProcess B U u ω := by
    rw [driftCorrectedProcess, sub_eq_add_neg]; rfl
  have heval (u : Iic T) (ω : Ω) : F.eval u (B u ω + A u ω) = E u ω := by
    rw [complexExpLinearC12_eval, hstate]
    dsimp only [E, compensatedBrownianExponential, l]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    congr 1
    push_cast
    ring
  have hgrad (u : Iic T) (ω : Ω) : F.gradient u (B u ω + A u ω) = E u ω • l := by
    ext v
    rw [complexExpLinearC12_gradient, ← heval u ω, complexExpLinearC12_eval]; rfl
  have hgen (u : Iic T) (x : EuclideanSpace ℝ ι) : F.generator 1 u x = 0 :=
    complexExpLinearC12_brownian_generator θ u x
  -- Apply the real and imaginary Itô formulas on the same event.
  obtain ⟨J, K, hJ, hK, hformula⟩ := ito_complex_provider hB A hA hAa F
  have hJ' i : IsLocalBrownianIntegral hB i (fun u ω => (E u ω * l (EuclideanSpace.single i 1)).re)
    (J i) := by
    have he u ω := congrArg (fun M => (M (EuclideanSpace.single i 1)).re) (hgrad u ω)
    simp only [ComplexC12Function.gradient_re, smul_apply, smul_eq_mul] at he
    simpa only [he] using hJ i
  have hK' i : IsLocalBrownianIntegral hB i (fun u ω => (E u ω * l (EuclideanSpace.single i 1)).im)
    (K i) := by
    have he u ω := congrArg (fun M => (M (EuclideanSpace.single i 1)).im) (hgrad u ω)
    simp only [ComplexC12Function.gradient_im, smul_apply, smul_eq_mul] at he
    simpa only [he] using hK i
  refine ⟨J, K, hJ', hK', ?_⟩
  filter_upwards [hformula] with ω hω
  obtain ⟨hv, hLint, _, heq⟩ := hω
  simp only [hgrad] at hLint
  refine ⟨hv, hLint, ?_⟩
  intro s t hst
  have hh := heq s t hst
  simp only [heval, hgrad, hgen, integral_zero, add_zero] at hh
  exact hh

/-- The Stieltjes term in the exponential Itô formula is its ordinary integrable drift, with the
negative integrated drift of [BI-4.5]. -/
theorem compensated_exponential_ordinary_integrals {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype
  ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hU : ∀ u, Measurable[ℱ u.val] (fun ω => U ω u)) (θ : EuclideanSpace ℝ ι) :
    let E := compensatedBrownianExponential (driftCorrectedProcess B U) θ
    let l := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ θ))
    ∃ J K : ι → Iic T → Ω → ℝ, (∀ i, IsLocalBrownianIntegral hB i (fun u ω => (E u ω * l
      (EuclideanSpace.single i 1)).re) (J i)) ∧
      (∀ i, IsLocalBrownianIntegral hB i (fun u ω => (E u ω * l (EuclideanSpace.single i 1)).im) (K
        i)) ∧
      ∀ᵐ ω ∂P, Integrable (fun u => -E u ω * l (U ω u)) (occupationTimeMeasure T) ∧ ∀ s t : Iic T,
        s ≤ t → E t ω - E s ω =
          (∑ i, (((J i t ω - J i s ω : ℝ) : ℂ) + Complex.I * ((K i t ω - K i s ω : ℝ) : ℂ))) +
          ∫ v in Ioc s t, -E v ω * l (U ω v) ∂occupationTimeMeasure T := by
  let E := compensatedBrownianExponential (driftCorrectedProcess B U) θ
  let l := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ θ))
  have hEc : ∀ᵐ ω ∂P, Continuous (fun u => E u ω) := by
    filter_upwards [driftCorrectedProcess_continuous B hB.continuous U] with ω hc
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      ((innerSL ℝ θ).continuous.comp hc))).add
        (Complex.continuous_ofReal.comp (by fun_prop)))
  obtain ⟨J, K, hJ, hK, hh⟩ := exists_compensated_exponential_local_integrals hB U hU θ
  refine ⟨J, K, hJ, hK, ?_⟩
  filter_upwards [hh, hEc] with ω hω hc
  obtain ⟨hv, _, he⟩ := hω
  have hg : Integrable (fun v => -U ω v) (occupationTimeMeasure T) :=
    ((U ω).continuous.neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpath : (fun u => ∫ v in Iic u, -U ω v ∂occupationTimeMeasure T) = (fun u => -(∫ v in Iic u,
    U ω v ∂occupationTimeMeasure T)) := by
    funext u; exact integral_neg _
  have hv' := boundedVariation_time_cumulative_of_integrable (fun v => -U ω v) hg
  have hp : (⟨_, hv'⟩ : {H : Iic T → EuclideanSpace ℝ ι // BoundedVariationOn H univ}) = ⟨_,
    hv⟩ := Subtype.ext hpath
  have hvec : hv'.vectorMeasure = hv.vectorMeasure := congrArg (fun p : {H : Iic T → EuclideanSpace
    ℝ ι // BoundedVariationOn H univ} =>
      p.property.vectorMeasure) hp
  have hLc : Continuous (fun v => E v ω • l) := hc.smul continuous_const
  refine ⟨(hc.neg.mul (l.continuous.comp (U ω).continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  intro s t hst
  have hstieltjes := stieltjes_time_cumulative_on (fun v => -U ω v) hg hv' (fun v => E v ω • l) hLc
    (Ioc s t) measurableSet_Ioc
  rw [hvec] at hstieltjes
  refine (he s t hst).trans (congrArg (fun z : ℂ => _ + z) (hstieltjes.trans ?_))
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    change (E v ω • l) (-U ω v) = -E v ω * l (U ω v)
    simp only [smul_apply, map_neg, smul_eq_mul, neg_mul])

/-- The product rule on real components cancels the drift and covariation; [BI-4.5]. -/
theorem martingale_density_component {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq
  ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure
    Ω} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P) (L
      : Iic T → Ω → ℝ) (hLm : Martingale L
    (finiteHorizonFiltration ℱ T) P) (U : Ω → C(Iic T, EuclideanSpace ℝ ι)) (hU : ∀ u, Measurable[ℱ
      u.val] (fun ω
    => U ω u)) (f : ι → elementaryIntegralDomain ℱ T P) (hf : ∀ i, ∀ᵐ z ∂timeProbabilityMeasure T P,
      ∀ hz : z.1 ≤ T, (f i).val z = L ⟨z.1, hz⟩ z.2 * U
    z.2 ⟨z.1, hz⟩ i) (I : ι → Iic T → Ω → ℝ) (hI : ∀ i, IsContinuousBrownianIntegral hB i (f i) (I
      i)) (hLrep : ∀ᵐ ω ∂P, ∀ u : Iic T, L u ω = 1 + ∑ i, I i u ω) (E : Iic T → Ω → ℂ) (hEm : ∀ u,
      Measurable[ℱ u.val] (E u)) (hEc : ∀ᵐ ω ∂P, Continuous (fun u => E u ω)) (M : ℝ) (hM : 0
      ≤ M) (hEb
    : ∀ u ω, ‖E u ω‖ ≤ M) (l : EuclideanSpace ℝ ι →L[ℝ] ℂ) (r : ℂ →L[ℝ] ℝ) (J : ι → Iic T → Ω
      → ℝ) (hJlocal : ∀ i, IsLocalBrownianIntegral hB i (fun u
    ω => r (E u ω * l (EuclideanSpace.single i 1))) (J i)) (hYe : ∀ᵐ ω ∂P, Integrable (fun u => -E u
      ω * l (U ω u)) (occupationTimeMeasure T) ∧ ∀ s t
    : Iic T, s ≤ t → r (E t ω) - r (E s ω) = (∑ i, (J i t ω - J i s ω)) + r (∫ u in Ioc s t,
      -E u ω * l (U ω u) ∂occupationTimeMeasure T)) :
    Martingale (fun u ω => L u ω * r (E u ω)) (finiteHorizonFiltration ℱ T) P := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let Y := fun u ω => r (E u ω)
  let H := fun i u ω => L u ω * U ω u i
  let K := fun i u ω => r (E u ω * l (EuclideanSpace.single i 1))
  let D := fun u ω => r (-E u ω * l (U ω u))
  have hLa u : Measurable[ℱ u.val] (L u) := (hLm.stronglyMeasurable u).measurable
  have hLc : ∀ᵐ ω ∂P, Continuous (fun u => L u ω) := by
    filter_upwards [hLrep, ae_all_iff.mpr (fun i => (hI i).2.1)] with ω he hc
    have hh : (fun u => L u ω) = fun u => 1 + ∑ i, I i u ω := funext he
    rw [hh]
    exact continuous_const.add (continuous_finsetSum _ (fun i _ => hc i))
  have htop : L ⟨T, le_rfl⟩ =ᵐ[P] (fun ω => 1 + ∑ i, I i ⟨T, le_rfl⟩ ω) :=
    hLrep.mono (fun _ h => h ⟨T, le_rfl⟩)
  have hL2 : MemLp (L ⟨T, le_rfl⟩) 2 P := ((memLp_const (1 : ℝ)).add
    (memLp_finsetSum Finset.univ (fun i _ => (hI i).memLp_and_zero_provider.1 ⟨T, le_rfl⟩))).ae_eq
      htop.symm
  have hYa u : Measurable[ℱ u.val] (Y u) := r.continuous.measurable.comp (hEm u)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun u => Y u ω) := hEc.mono (fun _ hc => r.continuous.comp hc)
  have hYb : ∀ᵐ ω ∂P, ∀ u, |Y u ω| ≤ ‖r‖ * M := Eventually.of_forall (fun ω u => by
    calc
      _ = ‖r (E u ω)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖r‖ * ‖E u ω‖ := r.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hEb u ω) (norm_nonneg _))
  have hHa i u : Measurable[ℱ u.val] (H i u) := (hLa u).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hU u))
  have hHc i : ∀ᵐ ω ∂P, Continuous (fun u => H i u ω) := hLc.mono (fun ω hc =>
    hc.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (U ω).continuous))
  have hKa i u : Measurable[ℱ u.val] (K i u) := r.continuous.measurable.comp ((hEm u).mul_const _)
  have hKc i : ∀ᵐ ω ∂P, Continuous (fun u => K i u ω) :=
    hEc.mono (fun _ hc => r.continuous.comp (hc.mul continuous_const))
  let C := fun i => ‖r‖ * (M * ‖l (EuclideanSpace.single i 1)‖)
  have hC i : 0 ≤ C i := mul_nonneg (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
  have hKb i : ∀ᵐ ω ∂P, ∀ u, |K i u ω| ≤ C i := Eventually.of_forall (fun ω u => by
    calc
      _ = ‖K i u ω‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖r‖ * ‖E u ω * l (EuclideanSpace.single i 1)‖ := r.le_opNorm _
      _ ≤ _ := by
        change ‖r‖ * ‖E u ω * l (EuclideanSpace.single i 1)‖ ≤ ‖r‖ * (M * ‖l (EuclideanSpace.single
          i 1)‖)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hEb u ω) (norm_nonneg _))
          (norm_nonneg _))
  -- Bounded exponential coefficients turn their local integrals into true L² integrals.
  choose g hg hJ _ using fun i => (hJlocal i).of_integrable_sq_provider (hKa i) (hKc i)
    (integrable_sq_of_bounded_continuous_adapted (K i) (hKa i) (hKc i) (C i) (hC i) (hKb i))
  let LG := fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then L ⟨z.1, hz⟩ z.2 else 0
  have hmLG : AEStronglyMeasurable LG (timeProbabilityMeasure T P) :=
    aestronglyMeasurable_finiteHorizon_extension L hLa hLc
  have hLG : MemLp LG 2 (timeProbabilityMeasure T P) := by
    apply (memLp_two_iff_integrable_sq hmLG).mpr
    apply (martingale_integrable_sq_time hLm hLc hL2).congr
    exact Eventually.of_forall (fun z => by dsimp only [LG]; split <;> simp only [zero_pow (by
      decide : 2 ≠ 0)])
  let fL := hLG.toLp LG
  have hPa i u : Measurable[ℱ u.val] (fun ω => Y u ω * H i u ω) := (hYa u).mul (hHa i u)
  have hPc i : ∀ᵐ ω ∂P, Continuous (fun u => Y u ω * H i u ω) :=
    hYc.and (hHc i) |>.mono (fun _ h => h.1.mul h.2)
  have hQa j u : Measurable[ℱ u.val] (fun ω => L u ω * K j u ω) := (hLa u).mul (hKa j u)
  have hQc j : ∀ᵐ ω ∂P, Continuous (fun u => L u ω * K j u ω) :=
    hLc.and (hKc j) |>.mono (fun _ h => h.1.mul h.2)
  -- The two product coefficients are dominated respectively by f_i and the density L.
  have hPsq i := integrable_sq_of_continuous_adapted_dominated (fun u ω => Y u ω * H i u ω)
    (hPa i) (hPc i) (f i).val (‖r‖ * M) (mul_nonneg (norm_nonneg _) hM) (by
      filter_upwards [hf i, Measure.quasiMeasurePreserving_snd.tendsto_ae hYb] with z hfz hb hz
      rw [abs_mul, hfz hz]
      exact mul_le_mul_of_nonneg_right (hb ⟨z.1, hz⟩) (abs_nonneg _))
  have hQsq j := integrable_sq_of_continuous_adapted_dominated (fun u ω => L u ω * K j u ω)
    (hQa j) (hQc j) fL (C j) (hC j) (by
      filter_upwards [hLG.coeFn_toLp, Measure.quasiMeasurePreserving_snd.tendsto_ae (hKb j)] with z
        he hb hz
      have he' : fL z = L ⟨z.1, hz⟩ z.2 := by simpa only [LG, dite_eq_left hz] using he
      rw [abs_mul, he', mul_comm (C j)]
      exact mul_le_mul_of_nonneg_left (hb ⟨z.1, hz⟩) (abs_nonneg _))
  choose JP hPlocal using fun i => exists_localBrownianIntegral_of_continuous_adapted_provider hB i
    (fun u ω => Y u ω * H i u ω) (hPa i) (hPc i)
  choose JQ hQlocal using fun j => exists_localBrownianIntegral_of_continuous_adapted_provider hB j
    (fun u ω => L u ω * K j u ω) (hQa j) (hQc j)
  choose fp hfp hP _ using fun i => (hPlocal i).of_integrable_sq_provider (hPa i) (hPc i) (hPsq i)
  choose fq hfq hQ _ using fun j => (hQlocal j).of_integrable_sq_provider (hQa j) (hQc j) (hQsq j)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun u => D u ω) := hEc.mono (fun ω hc =>
    r.continuous.comp (hc.neg.mul (l.continuous.comp (U ω).continuous)))
  have hMe : ∀ᵐ ω ∂P, ∀ s t : Iic T, s ≤ t → L t ω - L s ω = ∑ i, (I i t ω - I i s ω) := by
    filter_upwards [hLrep] with ω he s t _
    rw [he s, he t, Finset.sum_sub_distrib]
    ring
  have hYeq : ∀ᵐ ω ∂P, Integrable (fun u => D u ω) (occupationTimeMeasure T) ∧
      ∀ s t : Iic T, s ≤ t → Y t ω - Y s ω = (∑ i, (J i t ω - J i s ω)) +
        ∫ u in Ioc s t, D u ω ∂occupationTimeMeasure T := by
    filter_upwards [hYe] with ω hy
    refine ⟨r.integrable_comp hy.1, ?_⟩
    intro s t hst
    rw [hy.2 s t hst, ← r.integral_comp_comm hy.1.integrableOn]
  have hcancel : ∀ᵐ ω ∂P, ∀ u, L u ω * D u ω +
      ∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j * (H i u ω * K j u ω) = 0 := by
    exact Eventually.of_forall (fun ω u => by
      have hx : (∑ i, U ω u i • EuclideanSpace.single i 1) = U ω u := by
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun ι ℝ).sum_repr (U ω u)
      have hl : E u ω * l (U ω u) = ∑ i, U ω u i • (E u ω * l (EuclideanSpace.single i 1)) := by
        calc
          _ = E u ω * l (∑ i, U ω u i • EuclideanSpace.single i 1) := by rw [hx]
          _ = _ := by
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, mul_smul_comm])
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      change L u ω * r (-E u ω * l (U ω u)) + ∑ i, (L u ω * U ω u i) * r (E u ω * l
        (EuclideanSpace.single i 1)) = 0
      rw [neg_mul, map_neg, mul_neg, hl, map_sum, Finset.mul_sum]
      simp only [map_smul, smul_eq_mul]
      have he : (∑ i, L u ω * (U ω u i * r (E u ω * l (EuclideanSpace.single i 1)))) =
          ∑ i, (L u ω * U ω u i) * r (E u ω * l (EuclideanSpace.single i 1)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [he, neg_add_cancel])
  have hrep := density_product_representation_of_ito hB L Y hLa hYa hLc H K hHa hKa hHc hKc
    f g fp fq I J JP JQ hI hJ hP hQ hf hg hfp hfq hYc D hMe hYeq hDc hcancel
  -- The product has only the two square-integrable stochastic sums left.
  have hsum (S : Finset ι) : Martingale (fun u ω => ∑ i ∈ S, (JP i u ω + JQ i u ω))
    (finiteHorizonFiltration ℱ T) P := by
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        martingale_const (finiteHorizonFiltration ℱ T) P (0 : ℝ)
    | @insert i S hi hs =>
      simpa only [Finset.sum_insert hi, Pi.add_def] using ((hP i).martingale_provider.1.add (hQ
        i).martingale_provider.1).add hs
  have hinit : Integrable (fun ω => L ⟨0, T.val_nonneg⟩ ω * Y ⟨0, T.val_nonneg⟩ ω) P :=
    (hLm.integrable _).mul_bdd (((hYa _).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
      (hYb.mono (fun ω hb => by simpa only [Real.norm_eq_abs] using hb ⟨0, T.val_nonneg⟩))
  have hi := martingale_const_fun (finiteHorizonFiltration ℱ T) P
    ((hLa ⟨0, T.val_nonneg⟩).stronglyMeasurable.mul (hYa ⟨0,
        T.val_nonneg⟩).stronglyMeasurable) hinit
  apply (hi.add (hsum Finset.univ)).congr
    (fun u => ((hLa u).mul (hYa u)).stronglyMeasurable)
  intro u
  filter_upwards [hrep u] with ω hω
  change L ⟨0, T.val_nonneg⟩ ω * Y ⟨0, T.val_nonneg⟩ ω + (∑ i, (JP i u ω + JQ i u ω)) = L u ω *
      Y u ω
  rw [Finset.sum_add_distrib]
  linarith only [hω]


/-- The reference density times the compensated exponential is a true martingale; [BI-4.5]. -/
theorem explicitDensity_exponential_martingale_provider {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T
    : ℝ≥0} {P : Measure Ω} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn ℱ (1 :
      Matrix ι ι ℝ) T B P) (L : Iic T → Ω → ℝ) (hLmeas : ∀
    u, Measurable[ℱ u.val] (L u)) (hLpos : ∀ᵐ ω ∂P, ∀ u : Iic T, 0 < L u ω) (U : Ω → C(Iic T,
      EuclideanSpace ℝ ι)) (hU : ∀ u : Iic T, Measurable[ℱ u.val]
    (fun ω => U ω u)) (f : ι → elementaryIntegralDomain ℱ T P) (hf : ∀ i, ∀ᵐ z
      ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, (f i).val z = L ⟨z.1, hz⟩
    z.2 * U z.2 ⟨z.1, hz⟩ i) (I : ι → Iic T → Ω → ℝ) (hI : ∀ i, IsContinuousBrownianIntegral hB i (f
      i) (I i)) (hLint : ∀ᵐ ω ∂P, ∀ u : Iic T, L u ω =
    1 + ∑ i, I i u ω) (θ : EuclideanSpace ℝ ι) : Martingale (fun u ω => (L u ω : ℂ) *
      compensatedBrownianExponential (driftCorrectedProcess B U) θ u
    ω) (finiteHorizonFiltration ℱ T) P ∧ Martingale (compensatedBrownianExponential
      (driftCorrectedProcess B U) θ) (finiteHorizonFiltration ℱ T)
    (P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))) := by
  have : IsProbabilityMeasure P := hB.probability
  let E := compensatedBrownianExponential (driftCorrectedProcess B U) θ
  let l := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ θ))
  -- The explicit density is a true mean-one martingale.
  have hL := explicitDensity_true_martingale_provider hB L hLmeas hLpos f I hI hLint
  have hEm (u : Iic T) : Measurable[ℱ u.val] (E u) := Complex.continuous_exp.measurable.comp
    ((measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((innerSL ℝ θ).continuous.measurable.comp
        (driftCorrectedProcess_measurable B hB.adapted U hU u)))).add measurable_const)
  have hEc : ∀ᵐ ω ∂P, Continuous (fun u => E u ω) := by
    filter_upwards [driftCorrectedProcess_continuous B hB.continuous U] with ω hc
    exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      ((innerSL ℝ θ).continuous.comp hc))).add
        (Complex.continuous_ofReal.comp (by fun_prop)))
  have hb (u : Iic T) (ω : Ω) : ‖E u ω‖ ≤ Real.exp (‖θ‖ ^ 2 * (T : ℝ) / 2) :=
    (compensatedBrownianExponential_norm_provider _ θ u ω).2
  -- Itô gives the exponential drift and Brownian coefficients.
  obtain ⟨J, K, hJ, hK, hEq⟩ := compensated_exponential_ordinary_integrals hB U hU θ
  -- The product rule cancels the drift; the product coefficients are square integrable.
  have hcomponent (r : ℂ →L[ℝ] ℝ) (W : ι → Iic T → Ω → ℝ) (hW : ∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => r (E u ω * l (EuclideanSpace.single i 1))) (W i))
      (hproj : ∀ ω s t, r (∑ i, (((J i t ω - J i s ω : ℝ) : ℂ) + Complex.I * ((K i t ω - K i s ω :
        ℝ) : ℂ))) = ∑ i, (W i t ω - W i s ω)) :
      Martingale (fun u ω => L u ω * r (E u ω)) (finiteHorizonFiltration ℱ T) P := by
    apply martingale_density_component hB L hL.1 U hU f hf I hI hLint E hEm hEc _
      (Real.exp_pos _).le hb l r W hW
    filter_upwards [hEq] with ω he
    refine ⟨he.1, ?_⟩
    intro s t hst
    have hh := congrArg r (he.2 s t hst)
    rw [map_sub, map_add, hproj] at hh; exact hh
  have hmre := hcomponent Complex.reCLM J hJ (fun ω s t => by
    simp only [map_sum, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero])
  have hmim := hcomponent Complex.imCLM K hK (fun ω s t => by
    simp only [map_sum, Complex.imCLM_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add])
  -- Combine the two real martingales into the complex product.
  have hm := (martingale_map_clm hmre Complex.ofRealCLM).add
    (martingale_map_clm (martingale_map_clm hmim Complex.ofRealCLM) (ContinuousLinearMap.mul ℝ ℂ
      Complex.I))
  have hprod : Martingale (fun u ω => (L u ω : ℂ) * E u ω) (finiteHorizonFiltration ℱ T) P := by
    apply hm.congr (fun u => ((hLmeas u).complex_ofReal.mul (hEm u)).stronglyMeasurable)
    intro u; exact Eventually.of_forall (fun ω => by
      change ((L u ω * (E u ω).re : ℝ) : ℂ) + Complex.I * ((L u ω * (E u ω).im : ℝ) : ℂ) = (L u ω :
        ℂ) * E u ω
      calc
        _ = (L u ω : ℂ) * ((E u ω).re + Complex.I * (E u ω).im) := by push_cast; ring
        _ = _ := by rw [mul_comm Complex.I, Complex.re_add_im])
  -- Bayes transfers the product martingale to the terminal density law.
  refine ⟨hprod, ?_⟩
  have hsmul : Martingale (fun u ω => L u ω • E u ω) (finiteHorizonFiltration ℱ T) P := by
    simpa only [Complex.real_smul] using hprod
  exact (martingale_withDensity_of_density_smul_provider ℱ T (L ⟨T, le_rfl⟩)
    (hL.1.integrable _) (hLpos.mono (fun _ h => h ⟨T, le_rfl⟩)) (hL.2.2.1 _).2.2.1
    L (fun u => (hL.2.2.1 u).2.2.2) E (fun u => (hEm u).stronglyMeasurable) hsmul).1

/-- The corrected increments have the conditional Gaussian characteristic function; [BI-4.5]. -/
theorem explicitDensity_conditional_charFun_provider {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype
  ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T :
    ℝ≥0} {P : Measure Ω} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn ℱ (1 : Matrix
      ι ι ℝ) T B P) (L : Iic T → Ω → ℝ) (hLmeas : ∀ u,
    Measurable[ℱ u.val] (L u)) (hLpos : ∀ᵐ ω ∂P, ∀ u : Iic T, 0 < L u ω) (U : Ω → C(Iic T,
      EuclideanSpace ℝ ι)) (hU : ∀ u : Iic T, Measurable[ℱ u.val]
    (fun ω => U ω u)) (f : ι → elementaryIntegralDomain ℱ T P) (hf : ∀ i, ∀ᵐ z
      ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, (f i).val z = L ⟨z.1, hz⟩
    z.2 * U z.2 ⟨z.1, hz⟩ i) (I : ι → Iic T → Ω → ℝ) (hI : ∀ i, IsContinuousBrownianIntegral hB i (f
      i) (I i)) (hLint : ∀ᵐ ω ∂P, ∀ u : Iic T, L u ω =
    1 + ∑ i, I i u ω) (s t : Iic T) (hst : s ≤ t) (θ : EuclideanSpace ℝ ι) : Integrable (fun ω
      => Complex.exp (Complex.I * (inner ℝ θ
    (driftCorrectedProcess B U t ω - driftCorrectedProcess B U s ω) : ℂ))) (P.withDensity (fun ω
      => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))) ∧
    MeasureTheory.condExp (ℱ s.val) (P.withDensity (fun ω => ENNReal.ofReal (L ⟨T,
        le_rfl⟩ ω))) (fun ω
      => Complex.exp (Complex.I * (inner ℝ θ
    (driftCorrectedProcess B U t ω - driftCorrectedProcess B U s ω) : ℂ))) =ᵐ[P.withDensity (fun ω
      => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))] fun _ =>
    (Real.exp (-(((t.val : ℝ) - (s.val : ℝ)) * ‖θ‖ ^ 2) / 2) : ℂ) := by
  have : IsProbabilityMeasure P := hB.probability
  have hL := explicitDensity_true_martingale_provider hB L hLmeas hLpos f I hI hLint
  let Q := P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))
  have : IsProbabilityMeasure Q := hL.2.2.2.1
  exact conditional_charFun_of_compensated_martingale (P := Q) (driftCorrectedProcess B U)
    (driftCorrectedProcess_measurable B hB.adapted U hU) θ
    (explicitDensity_exponential_martingale_provider hB L hLmeas hLpos U hU f hf I hI hLint θ).2 s t
      hst

/-- The corrected process is Brownian under the explicit terminal density; [BI-4.5]. -/
theorem isBrownianVectorOn_of_explicitDensity_provider {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T :
    ℝ≥0} {P : Measure Ω} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn ℱ (1 : Matrix
      ι ι ℝ) T B P) (L : Iic T → Ω → ℝ) (hLmeas : ∀ u,
    Measurable[ℱ u.val] (L u)) (hLpos : ∀ᵐ ω ∂P, ∀ u : Iic T, 0 < L u ω) (U : Ω → C(Iic T,
      EuclideanSpace ℝ ι)) (hU : ∀ u : Iic T, Measurable[ℱ u.val]
    (fun ω => U ω u)) (f : ι → elementaryIntegralDomain ℱ T P) (hf : ∀ i, ∀ᵐ z
      ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, (f i).val z = L ⟨z.1, hz⟩
    z.2 * U z.2 ⟨z.1, hz⟩ i) (I : ι → Iic T → Ω → ℝ) (hI : ∀ i, IsContinuousBrownianIntegral hB i (f
      i) (I i)) (hLint : ∀ᵐ ω ∂P, ∀ u : Iic T, L u ω =
    1 + ∑ i, I i u ω) : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T (driftCorrectedProcess B U)
      (P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩
    ω))) := by
  have : IsProbabilityMeasure P := hB.probability
  have hL := explicitDensity_true_martingale_provider hB L hLmeas hLpos f I hI hLint
  let Q := P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))
  have : IsProbabilityMeasure Q := hL.2.2.2.1
  apply isBrownianVectorOn_of_compensated_martingale (P := Q) (driftCorrectedProcess B U)
  · apply (withDensity_absolutelyContinuous P _).ae_eq
    filter_upwards [hB.zero] with ω hω
    rw [driftCorrectedProcess_zero, hω]
  · exact driftCorrectedProcess_measurable B hB.adapted U hU
  · exact (withDensity_absolutelyContinuous P _).ae_le (driftCorrectedProcess_continuous B
    hB.continuous U)
  · intro θ
    exact (explicitDensity_exponential_martingale_provider hB L hLmeas hLpos U hU f hf I hI hLint
      θ).2

end PathLaws
end
