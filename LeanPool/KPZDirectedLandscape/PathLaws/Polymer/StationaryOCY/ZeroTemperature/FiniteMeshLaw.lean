/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Moments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Exponential

/-! # Finite mesh law -/

@[expose] public section

/-!
# Finite meshes in the zero-temperature limit

The finite-dimensional limiting operations in Z, `cor:BLPP-Burke` and
`eq:finite-mesh-zero-temperature`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BLPP

/-- Last-passage evaluations are measurable on their bounded supremum domain;
Z, `eq:BLPP-value`. -/
theorem measurable_L_eval {n : ℕ} (u : ℝ) (k : Fin (n + 1)) :
    Measurable (fun M : LastPassageModel n => L M u k) := by
  have hc (γ : closedSimplex (n - k.val)) :
      Continuous (fun M : LastPassageModel n => lastPassageEnergy M.val u k γ) := by
    exact (((continuous_H_joint k).comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk
        continuous_const)).sub continuous_const)
  exact (lowerSemicontinuous_ciSup (fun M => M.property u k)
    (fun γ => (hc γ).lowerSemicontinuous)).measurable

/-- Positive-temperature evaluations are measurable; Z,
`eq:finite-mesh-zero-temperature`. -/
theorem measurable_F_eval {β : PositiveReal} {n : ℕ} (u : ℝ) (k : Fin (n + 1)) :
    Measurable (fun M : Model β n => F M u k) :=
  (measurable_Z_F k).2.comp (measurable_id.prodMk measurable_const)

/-- The stationary R realization has the same environment at positive
temperature; Z, `eq:shifted-zero-temperature-limit`. -/
theorem terminalEnvironment_one {n : ℕ} (B : Environment n) :
    R.terminalEnvironment 1 B = B := by
  funext i
  simp only [R.terminalEnvironment, one_smul, ite_self]

/-- The common R realization maps measurably to every positive temperature;
Z, `eq:shifted-zero-temperature-limit`. -/
theorem measurable_atTemperature {n : ℕ} (β : PositiveReal) :
    Measurable (fun M : R.Model 1 n => R.atTemperature M β) := by
  apply Measurable.subtype_mk
  simpa only [R.atTemperature, terminalEnvironment_one] using
    (measurable_subtype_coe : Measurable (Subtype.val : R.Model 1 n → Environment n))

/-- The zero-temperature realization preserves the common environment
measurably; Z, `eq:BLPP-value`. -/
theorem measurable_atZero {n : ℕ} :
    Measurable (R.atZero : R.Model 1 n → LastPassageModel n) := by
  apply Measurable.subtype_mk
  simpa only [R.atZero, terminalEnvironment_one] using
    (measurable_subtype_coe : Measurable (Subtype.val : R.Model 1 n → Environment n))

/-- A compact supremum error bounds each of its evaluations; Z,
`eq:finite-mesh-zero-temperature`. -/
theorem point_error_le {n : ℕ} (M : R.Model 1 n) (β : PositiveReal)
    (k : Fin (n + 1)) {J : Set ℝ} {u : ℝ} (hu : u ∈ J) :
    ‖F (R.atTemperature M β) u k - L (R.atZero M) u k‖ₑ ≤
      R.uniformError M β k J := by
  rw [Real.eNorm_eq_ofReal_abs]
  exact le_iSup_of_le ⟨u, hu⟩ le_rfl

/-- An integrable compact error tending to zero gives pointwise convergence
in probability; Z, `eq:finite-mesh-zero-temperature`. -/
theorem point_tendstoInMeasure {n : ℕ} (P : Measure (R.Model 1 n))
    (k : Fin (n + 1)) {J : Set ℝ} {u : ℝ} (hu : u ∈ J)
    (herror : Tendsto (fun β : PositiveReal => ∫⁻ M, R.uniformError M β k J ∂P)
      R.zeroTemperatureLimit (𝓝 0)) :
    TendstoInMeasure P (fun β M => F (R.atTemperature M β) u k)
      R.zeroTemperatureLimit (fun M => L (R.atZero M) u k) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herror
    (fun _ => zero_le)
  intro β
  have hm : AEStronglyMeasurable (fun M : R.Model 1 n =>
      F (R.atTemperature M β) u k - L (R.atZero M) u k) P :=
    (((measurable_F_eval u k).comp (measurable_atTemperature β)).sub
      ((measurable_L_eval u k).comp measurable_atZero)).aestronglyMeasurable
  change eLpNorm (fun M : R.Model 1 n =>
    F (R.atTemperature M β) u k - L (R.atZero M) u k) 1 P ≤ _
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  exact lintegral_mono (fun M => point_error_le M β k hu)

/-- Finite vectors converge in probability when their coordinates do;
Z, `eq:finite-mesh-zero-temperature`, finite union step. -/
theorem pi_tendstoInMeasure {Ω ι τ : Type*} [MeasurableSpace Ω]
    [Fintype ι] {E : ι → Type*} [∀ i, PseudoEMetricSpace (E i)]
    (P : Measure Ω) {l : Filter τ}
    {f : τ → Ω → ∀ i, E i} {g : Ω → ∀ i, E i}
    (h : ∀ i, TendstoInMeasure P (fun a ω => f a ω i) l (fun ω => g ω i)) :
    TendstoInMeasure P f l g := by
  classical
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => h i ε hε)
  simp only [Finset.sum_const_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le)
  intro a
  calc
    P {ω | ε ≤ edist (f a ω) (g ω)} ≤
        P (⋃ i : ι, {ω | ε ≤ edist (f a ω i) (g ω i)}) := by
      apply measure_mono
      intro ω hω
      simp only [mem_iUnion, mem_ofPred_eq]
      by_contra! hn
      have hlt : edist (f a ω) (g ω) < ε := by
        rw [edist_pi_def]
        exact (Finset.sup_lt_iff hε).2 (fun i _ => hn i)
      exact (not_lt_of_ge hω) hlt
    _ ≤ ∑ i : ι, P {ω | ε ≤ edist (f a ω i) (g ω i)} := measure_iUnion_fintype_le P _

/-- The bounded characteristic test passes through convergence in
probability; Z, `eq:BLPP-product-transform`. -/
theorem tendsto_charFunDual {Ω τ E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] {l : Filter τ}
    [l.NeBot] [l.IsCountablyGenerated]
    {f : τ → Ω → E} {g : Ω → E}
    (hf : ∀ a, AEMeasurable (f a) P) (hg : AEMeasurable g P)
    (h : TendstoInMeasure P f l g) (L : StrongDual ℝ E) :
    Tendsto (fun a => charFunDual (P.map (f a)) L) l
      (𝓝 (charFunDual (P.map g) L)) := by
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto
    ℂ hf hg).mp (h.tendstoInDistribution hf) (BoundedContinuousFunction.probCharDual L)
  have hm (a : τ) : charFunDual (P.map (f a)) L =
      ∫ ω, BoundedContinuousFunction.probCharDual L (f a ω) ∂P :=
    integral_map (hf a) (by fun_prop)
  have hm' : charFunDual (P.map g) L =
      ∫ ω, BoundedContinuousFunction.probCharDual L (g ω) ∂P :=
    integral_map hg (by fun_prop)
  simpa only [hm, hm'] using ht

/-- Continuous operations on a finite vector preserve convergence in
probability; Z, `eq:finite-mesh-zero-temperature`. -/
theorem continuous_comp_tendstoInMeasure {Ω E D : Type*}
    [MeasurableSpace Ω] [PseudoEMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    [PseudoEMetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] (P : Measure Ω) [IsFiniteMeasure P]
    {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ a, AEMeasurable (f a) P)
    (h : TendstoInMeasure P f atTop g) {T : E → D} (hT : Continuous T) :
    TendstoInMeasure P (fun a ω => T (f a ω)) atTop (fun ω => T (g ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun a => (hT.measurable.comp_aemeasurable (hf a)).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨ms, hms, hconv⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hconv] with ω hω
  exact (hT.tendsto (g ω)).comp hω

/-- Finite independent vectors retain their independence in the probability
limit, by factoring and taking limits of characteristic functions;
Z, `eq:BLPP-product-transform`. -/
theorem independent_limit {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : ℕ → (i : ι) → Ω → E i} {g : (i : ι) → Ω → E i}
    (hf : ∀ a i, AEMeasurable (f a i) P)
    (hg : ∀ i, AEMeasurable (g i) P)
    (hconv : ∀ i, TendstoInMeasure P (fun a => f a i) atTop (g i))
    (hind : ∀ a, iIndepFun (f a) P) : iIndepFun g P := by
  classical
  let _ := Fintype.ofFinite ι
  -- The whole finite vector and each marginal have convergent transforms.
  have hjoint := pi_tendstoInMeasure P hconv
  apply (iIndepFun_iff_charFunDual_pi hg).2
  intro L
  have hleft := tendsto_charFunDual P
    (fun a => aemeasurable_pi_iff.mpr (hf a))
    (aemeasurable_pi_iff.mpr hg) hjoint L
  have hright := tendsto_finsetProd Finset.univ (fun i _ =>
    tendsto_charFunDual P (fun a => hf a i) (hg i) (hconv i)
      (L.comp (ContinuousLinearMap.single ℝ E i)))
  -- At each positive temperature the transform is a product.
  have heq (a : ℕ) := (iIndepFun_iff_charFunDual_pi (hf a)).1 (hind a) L
  exact tendsto_nhds_unique hleft (hright.congr (fun a => (heq a).symm))

/-- A fixed finite-dimensional law is retained under convergence in
probability, by characteristic-function uniqueness; Z,
`eq:BLPP-product-transform`. -/
theorem hasLaw_limit {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : Measure E}
    [IsProbabilityMeasure ν] {f : ℕ → Ω → E} {g : Ω → E}
    (hg : AEMeasurable g P) (hconv : TendstoInMeasure P f atTop g)
    (hlaw : ∀ a, HasLaw (f a) ν P) : HasLaw g ν P := by
  refine ⟨hg, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  have h := tendsto_charFunDual P (fun a => (hlaw a).aemeasurable) hg hconv L
  simp only [(hlaw _).map_eq] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Taking a difference preserves finite-dimensional probability convergence;
Z, `eq:finite-mesh-zero-temperature`. -/
theorem sub_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {f h : ℕ → Ω → ℝ} {g k : Ω → ℝ}
    (hf : ∀ a, Measurable (f a)) (hh : ∀ a, Measurable (h a))
    (hfg : TendstoInMeasure P f atTop g) (hhk : TendstoInMeasure P h atTop k) :
    TendstoInMeasure P (fun a ω => f a ω - h a ω) atTop (fun ω => g ω - k ω) := by
  let v (a : ℕ) (ω : Ω) : Fin 2 → ℝ := ![f a ω, h a ω]
  let w (ω : Ω) : Fin 2 → ℝ := ![g ω, k ω]
  have hm (a : ℕ) : Measurable (v a) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact hf a
    · exact hh a
  have hv : TendstoInMeasure P v atTop w := by
    apply pi_tendstoInMeasure
    intro i
    fin_cases i
    · exact hfg
    · exact hhk
  exact continuous_comp_tendstoInMeasure P (fun a => (hm a).aemeasurable) hv
    (T := fun z : Fin 2 → ℝ => z 0 - z 1) (by fun_prop)

/-- Finite-temperature output coordinates are measurable; Z,
`eq:finite-mesh-zero-temperature`. -/
theorem measurable_freeEnergyOutput {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) (j : Fin (n.val + 1) ⊕ Fin n.val) :
    Measurable (freeEnergyOutput (β := β) x j) := by
  cases j with
  | inl k =>
    apply Measurable.of_eval
    intro s
    change Measurable (fun M => horizontal M x k s)
    unfold horizontal horizontalAlong
    split_ifs <;> exact (measurable_F_eval _ _).sub (measurable_F_eval _ _)
  | inr i => exact (measurable_F_eval _ _).sub (measurable_F_eval _ _)

/-- Last-passage output coordinates are measurable; Z,
`eq:BLPP-value` and `eq:BLPP-vertical`. -/
theorem measurable_lppOutput {n : ℕ+} (x : DownRightPath n)
    (j : Fin (n.val + 1) ⊕ Fin n.val) : Measurable (lppOutput x j) := by
  cases j with
  | inl k =>
    apply Measurable.of_eval
    intro s
    change Measurable (fun M => horizontalAlong (fun k u => L M u k) x k s)
    unfold horizontalAlong
    split_ifs <;> exact (measurable_L_eval _ _).sub (measurable_L_eval _ _)
  | inr i => exact (measurable_L_eval _ _).sub (measurable_L_eval _ _)

/-- Horizontal evaluations converge when the common free-energy evaluations
converge; Z, `eq:finite-mesh-zero-temperature`. -/
theorem horizontal_tendstoInMeasure {n : ℕ+} (P : Measure (R.Model 1 n.val))
    [IsProbabilityMeasure P] (β : ℕ → PositiveReal)
    (hconv : ∀ k u, TendstoInMeasure P
      (fun a M => F (R.atTemperature M (β a)) u k) atTop
      (fun M => L (R.atZero M) u k))
    (x : DownRightPath n) (k : Fin (n.val + 1)) (s : horizontalInterval x k) :
    TendstoInMeasure P (fun a M => horizontal (R.atTemperature M (β a)) x k s)
      atTop (fun M => horizontalAlong (fun k u => L (R.atZero M) u k) x k s) := by
  unfold horizontal horizontalAlong
  split_ifs
  all_goals
    exact sub_tendstoInMeasure P
      (fun a => (measurable_F_eval _ _).comp (measurable_atTemperature (β a)))
      (fun a => (measurable_F_eval _ _).comp (measurable_atTemperature (β a)))
      (hconv _ _) (hconv _ _)

/-- Vertical evaluations converge jointly on the common environment;
Z, `eq:finite-mesh-zero-temperature`. -/
theorem vertical_tendstoInMeasure {n : ℕ+} (P : Measure (R.Model 1 n.val))
    [IsProbabilityMeasure P] (β : ℕ → PositiveReal)
    (hconv : ∀ k u, TendstoInMeasure P
      (fun a M => F (R.atTemperature M (β a)) u k) atTop
      (fun M => L (R.atZero M) u k)) (u : ℝ) (i : Fin n.val) :
    TendstoInMeasure P (fun a M => V (R.atTemperature M (β a)) u i) atTop
      (fun M => lppVertical (R.atZero M) u i) :=
  sub_tendstoInMeasure P
    (fun a => (measurable_F_eval _ _).comp (measurable_atTemperature (β a)))
    (fun a => (measurable_F_eval _ _).comp (measurable_atTemperature (β a)))
    (hconv _ _) (hconv _ _)

/-- Independence is transported through a measurable realization;
Z, `cor:BLPP-Burke`, common-environment passage. -/
theorem independent_map_iff {Ω E ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (P : Measure Ω) {T : Ω → E} (hT : Measurable T)
    (f : (i : ι) → E → D i) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω => f i (T ω)) P ↔ iIndepFun f (P.map T) := by
  simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have hm (S : Finset ι) (A : (i : ι) → Set (D i))
      (hA : ∀ i ∈ S, MeasurableSet (A i)) :
      MeasurableSet (⋂ i ∈ S, f i ⁻¹' A i) :=
    Finset.measurableSet_biInter S (fun i hi => hf i (hA i hi))
  have hp (S : Finset ι) (A : (i : ι) → Set (D i))
      (hA : ∀ i ∈ S, MeasurableSet (A i)) :
      (∏ i ∈ S, (P.map T) (f i ⁻¹' A i)) =
        ∏ i ∈ S, P ((fun ω => f i (T ω)) ⁻¹' A i) :=
    Finset.prod_congr rfl (fun i hi => Measure.map_apply hT (hf i (hA i hi)))
  constructor
  · intro h S A hA
    rw [Measure.map_apply hT (hm S A hA), hp S A hA]
    simpa only [preimage_iInter, ← preimage_comp, Function.comp_def] using h S hA
  · intro h S A hA
    have hh := h S hA
    rw [Measure.map_apply hT (hm S A hA), hp S A hA] at hh
    simpa only [preimage_iInter, ← preimage_comp, Function.comp_def] using hh

/-- The negative unit exponential has the limiting vertical transform;
Z, `eq:BLPP-product-transform`. -/
theorem negative_exponential_transform (r : ℝ) :
    Integrable (fun z : ℝ => Complex.exp (Complex.I * (r : ℂ) * (-z : ℝ)))
      (expMeasure 1) ∧
    (∫ z : ℝ, Complex.exp (Complex.I * (r : ℂ) * (-z : ℝ)) ∂expMeasure 1) =
      (1 + Complex.I * (r : ℂ))⁻¹ := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  constructor
  · refine ⟨by fun_prop, .of_bounded (C := 1) (.of_forall (fun z => ?_))⟩
    simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
      Real.exp_zero, le_refl]
  have hpdf : gammaPDF 1 1 = fun z => ENNReal.ofReal (gammaPDFReal 1 1 z) := rfl
  rw [expMeasure, gammaMeasure, hpdf]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal 1 1).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have heq (z : ℝ) : (ENNReal.ofReal (gammaPDFReal 1 1 z)).toReal •
      Complex.exp (Complex.I * (r : ℂ) * (-z : ℝ)) =
      (Ici (0 : ℝ)).indicator
        (fun z => Complex.exp ((-(1 + Complex.I * (r : ℂ))) * z)) z := by
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one zero_lt_one z)]
    by_cases hz : 0 ≤ z
    · rw [indicator_of_mem (show z ∈ Ici (0 : ℝ) from hz), gammaPDFReal, ite_eq_left hz]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
        mul_one, one_mul, Complex.real_smul, Complex.ofReal_exp]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [indicator_of_notMem (show z ∉ Ici (0 : ℝ) from hz),
        gammaPDFReal, ite_eq_right hz, zero_smul]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have ha : (-(1 + Complex.I * (r : ℂ))).re < 0 := by simp
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- The scalar characteristic function agrees with the transform convention
in Z, `eq:BLPP-product-transform`. -/
theorem charFun_eq_transform (ν : Measure ℝ) [IsFiniteMeasure ν] (r : ℝ) :
    Integrable (fun z : ℝ => Complex.exp (Complex.I * (r : ℂ) * z)) ν ∧
      charFun ν r = ∫ z : ℝ, Complex.exp (Complex.I * (r : ℂ) * z) ∂ν := by
  constructor
  · refine ⟨by fun_prop, .of_bounded (C := 1) (.of_forall (fun z => ?_))⟩
    simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
      Real.exp_zero, le_refl]
  rw [charFun_apply_real]
  congr 1
  funext z
  congr 1
  ring

/-- The limiting vertical transform identifies the negative exponential law;
Z, `eq:BLPP-product-transform`, uniqueness step. -/
theorem negative_exponential_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → ℝ) (hg : Measurable g)
    (hcf : ∀ r : ℝ, charFun (P.map g) r = (1 + Complex.I * (r : ℂ))⁻¹) :
    HasLaw (fun ω => -g ω) (expMeasure 1) P := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hlaw : HasLaw g ((expMeasure 1).map (fun z : ℝ => -z)) P := by
    refine ⟨hg.aemeasurable, Measure.ext_of_charFun (funext fun r => ?_)⟩
    rw [hcf r, (charFun_eq_transform _ r).2,
      integral_map (by fun_prop : AEMeasurable (fun z : ℝ => -z) (expMeasure 1))
        (by fun_prop), (negative_exponential_transform r).2]
  have hm : Measurable (fun z : ℝ => -z) := measurable_neg
  have hmap : (((expMeasure 1).map (fun z : ℝ => -z)).map (fun z : ℝ => -z)) =
      expMeasure 1 := by
    rw [Measure.map_map hm hm]
    simp only [Function.comp_def, neg_neg]
    exact Measure.map_id
  have h := (hasLaw_map (P := (expMeasure 1).map (fun z : ℝ => -z)) hm.aemeasurable).fun_comp hlaw
  exact hmap ▸ h

/-- The log-Gamma marginal converges to a negative exponential on the common
environment; Z, `cor:BLPP-Burke`, transform calculation and uniqueness. -/
theorem vertical_law_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : ℕ → PositiveReal)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hg : Measurable g)
    (hconv : TendstoInMeasure P f atTop g)
    (hlaw : ∀ a, HasLaw (f a) (scaledLogGammaLaw (β a)) P)
    (hlog : ∀ r : ℝ,
      (∀ a, Integrable (fun z : ℝ => Complex.exp (Complex.I * (r : ℂ) * z))
        (scaledLogGammaLaw (β a))) ∧
      Tendsto (fun a => ∫ z : ℝ,
      Complex.exp (Complex.I * (r : ℂ) * z) ∂scaledLogGammaLaw (β a))
      atTop (𝓝 ((1 + Complex.I * (r : ℂ))⁻¹))) :
    HasLaw (fun ω => -g ω) (expMeasure 1) P := by
  apply negative_exponential_law P g hg
  intro r
  have hleft := tendsto_charFunDual P (fun a => (hlaw a).aemeasurable)
    hg.aemeasurable hconv (InnerProductSpace.toDualMap ℝ ℝ r)
  have hcf : Tendsto (fun a => charFun (P.map (f a)) r) atTop
      (𝓝 (charFun (P.map g) r)) := by
    simpa only [charFun_eq_charFunDual_toDualMap] using hleft
  have hright := (hlog r).2
  have heq (a : ℕ) : charFun (P.map (f a)) r =
      ∫ z : ℝ, Complex.exp (Complex.I * (r : ℂ) * z) ∂scaledLogGammaLaw (β a) := by
    rw [(charFun_eq_transform _ r).2, (hlaw a).map_eq]
  simp only [← heq] at hright
  exact tendsto_nhds_unique hcf hright

end PathLaws.StationaryOCY.BLPP

end
