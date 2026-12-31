/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Continuous
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoHorizon
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Explicit density aux -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
/-- A strictly positive integrable variable has strictly positive conditional expectation in every
sub-sigma-algebra; the positivity step of [BI-4.5]. -/
theorem condExp_pos_of_ae_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure
  P] {ℳ : MeasurableSpace Ω} (hℳ : ℳ ≤ mΩ) {ρ : Ω →
    ℝ} (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) : ∀ᵐ ω ∂P, 0 < P[ρ | ℳ] ω := by
  let D := {ω | P[ρ | ℳ] ω ≤ 0}
  have hD : MeasurableSet[ℳ] D := measurableSet_le stronglyMeasurable_condExp.measurable
    measurable_const
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ P[ρ | ℳ] ω := condExp_nonneg (hρpos.mono (fun _ h => h.le))
  -- On the zero set of the conditional density, its integral vanishes.
  have hzero : (∫ ω in D, ρ ω ∂P) = 0 := by
    rw [← setIntegral_condExp hℳ hρint hD]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hnonneg, ae_restrict_mem (hℳ _ hD)] with ω hn hd using
      le_antisymm hd hn
  have hz : ∀ᵐ ω ∂P.restrict D, ρ ω = 0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (hρpos.mono (fun _ h => h.le))) hρint.integrableOn).mp hzero
  have hnull : P D = 0 := by
    have hfalse : ∀ᵐ ω ∂P.restrict D, False := by
      filter_upwards [hz, ae_restrict_of_ae hρpos] with ω he hp using (ne_of_gt hp) he
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
      hfalse
  have hout : ∀ᵐ ω ∂P, ω ∉ D := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  exact hout.mono (fun _ h => lt_of_not_ge h)
/-- A positive, integrable density of mean one defines an equivalent probability measure, as used in
[BI-4.5]. -/
theorem probability_and_equivalence_of_density {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ρ : Ω → ℝ} (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω
    ∂P, 0 < ρ ω) (hρone : (∫ ω, ρ ω ∂P) = 1) : IsProbabilityMeasure (P.withDensity (fun ω
      => ENNReal.ofReal (ρ ω))) ∧ P ≪ P.withDensity (fun ω =>
    ENNReal.ofReal (ρ ω)) ∧ P.withDensity (fun ω => ENNReal.ofReal (ρ ω)) ≪ P := by
  have hmeas := hρint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hnz : ∀ᵐ ω ∂P, ENNReal.ofReal (ρ ω) ≠ 0 := hρpos.mono (fun _ h => ne_of_gt
    (ENNReal.ofReal_pos.mpr h))
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous' hmeas hnz, withDensity_absolutelyContinuous _ _⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρint (hρpos.mono (fun _ h => h.le)),
    hρone, ENNReal.ofReal_one]
/-- Integrability under a positive density is weighted reference integrability; [BI-4.5]. -/
theorem integrable_positive_density_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup
  E] [NormedSpace ℝ E] {P : Measure Ω} {ρ : Ω → ℝ}
    (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) (X : Ω → E) : Integrable X (P.withDensity
      (fun ω => ENNReal.ofReal (ρ ω))) ↔ Integrable (fun ω
    => ρ ω • X ω) P := by
  rw [integrable_withDensity_iff_integrable_smul₀'
    hρint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [hρpos] with ω hω
  rw [ENNReal.toReal_ofReal hω.le]
/-- The set integral under a positive density is the reference integral with that density inserted;
[BI-4.5]. -/
theorem setIntegral_positive_density {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P : Measure Ω}
    {ρ : Ω → ℝ} (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) (X : Ω → E) (hX : Integrable X
      (P.withDensity (fun ω => ENNReal.ofReal (ρ ω)))) {s
    : Set Ω} (hs : MeasurableSet s) : Integrable (fun ω => ρ ω • X ω) P ∧ (∫ ω in s,
      X ω ∂P.withDensity (fun ω => ENNReal.ofReal (ρ ω))) = ∫ ω in s, ρ
    ω • X ω ∂P := by
  refine ⟨(integrable_positive_density_iff hρint hρpos X).mp hX, ?_⟩
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hρint.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) X hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hρpos] with ω hω
  rw [ENNReal.toReal_ofReal hω.le]
/-- On a sub-sigma-algebra, a density and its conditional expectation define the same measure; the
integrability transfer in [BI-4.5]. -/
theorem trim_density_eq_trim_condExp_density {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {ℳ : MeasurableSpace Ω} (hℳ : ℳ
    ≤ mΩ) {ρ : Ω → ℝ} (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) : (P.withDensity (fun ω
      => ENNReal.ofReal (ρ ω))).trim hℳ = (P.withDensity
    (fun ω => ENNReal.ofReal (P[ρ | ℳ] ω))).trim hℳ := by
  -- The two densities have equal integrals on every measurable past event.
  apply Measure.ext
  intro s hs; rw [trim_measurableSet_eq hℳ hs, trim_measurableSet_eq hℳ hs, withDensity_apply _ (hℳ
    _ hs), withDensity_apply _ (hℳ _ hs),
    ← ofReal_integral_eq_lintegral_ofReal hρint.integrableOn (ae_restrict_of_ae (hρpos.mono (fun _ h
      => h.le))),
    ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae
      (condExp_nonneg (hρpos.mono (fun _ h => h.le)))),
    setIntegral_condExp hℳ hρint hs]
/-- A measurable variable integrable after multiplication by the current density is integrable under
the terminal density measure; [BI-4.5]. -/
theorem integrable_density_of_integrable_condExp_smul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω}
    [IsFiniteMeasure P] {ℳ : MeasurableSpace Ω} (hℳ : ℳ ≤ mΩ) {ρ : Ω → ℝ} (hρint : Integrable ρ P)
      (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) {X : Ω → E} (hX :
    StronglyMeasurable[ℳ] X) (hint : Integrable (fun ω => P[ρ | ℳ] ω • X ω) P) : Integrable X
      (P.withDensity (fun ω => ENNReal.ofReal (ρ ω))) := by
  have hweighted := (integrable_positive_density_iff (integrable_condExp (μ := P) (m := ℳ) (f := ρ))
    (condExp_pos_of_ae_pos hℳ hρint hρpos) X).mpr hint
  have htrim := hweighted.trim hℳ hX
  rw [← trim_density_eq_trim_condExp_density hℳ hρint hρpos] at htrim; exact
    integrable_of_integrable_trim hℳ htrim
/-- Ordinary time integration preserves adaptedness for continuous paths on a finite horizon;
[BI-4.5]. -/
theorem measurable_time_integral_of_continuous_adapted {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (U : Ω → C(Iic T, E))
    (hU : ∀ u : Iic T, Measurable[ℱ u.val] (fun ω => U ω u)) (u : Iic T) :
    Measurable[ℱ u.val] (fun ω => ∫ v in Iic u, U ω v ∂occupationTimeMeasure T) := by
  -- Extend only the observed past path by holding its value constant after u.
  let V : Ω → C(Iic T, E) := fun ω =>
    (U ω).comp ⟨fun v => min v u, continuous_id.min continuous_const⟩
  have hV : Measurable[ℱ u.val] V := by
    let : MeasurableSpace Ω := ℱ u.val
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v; exact (hU (min v u)).mono (ℱ.mono (min_le_right v u)) le_rfl
  -- The parameterized Bochner integral is measurable on the continuous path space.
  have hInt : Measurable (fun g : C(Iic T, E) =>
      ∫ v in Iic u, g v ∂occupationTimeMeasure T) := by
    have heval : StronglyMeasurable (fun z : C(Iic T, E) × Iic T => z.1 z.2)
      := continuous_eval.measurable.stronglyMeasurable
    exact heval.integral_prod_right'.measurable
  have heq (ω : Ω) : (∫ v in Iic u, V ω v ∂occupationTimeMeasure T) = ∫ v in Iic u,
    U ω v ∂occupationTimeMeasure T := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro v hv; change U ω (min v u) = U ω v
    rw [min_eq_left (show v ≤ u from hv)]
  have hcomp := hInt.comp hV
  simp only [Function.comp_def, heq] at hcomp
  exact hcomp
/-- Integrable time sections have continuous cumulative integrals for the atomless finite time
measure; [BI-4.5]. -/
theorem continuous_time_cumulative_of_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ
  E] {T : ℝ≥0} (g : Iic T → E) (hg
    : Integrable g (occupationTimeMeasure T)) : Continuous (fun u => ∫ v in Iic u,
      g v ∂occupationTimeMeasure T) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro u; simp_rw [← integral_indicator measurableSet_Iic]
  apply continuousAt_of_dominated (μ := occupationTimeMeasure T) (bound := fun v => ‖g v‖)
  · exact Eventually.of_forall (fun t => hg.aestronglyMeasurable.indicator measurableSet_Iic)
  · exact Eventually.of_forall (fun t => Eventually.of_forall (fun v => norm_indicator_le_norm_self
    _ _))
  · exact hg.norm
  · filter_upwards [(occupationTimeMeasure T).ae_ne u] with v hv
    exact continuousAt_Iic_indicator_endpoint g u v hv

/-- Integrating a continuous time section gives a path of bounded variation; [BI-4.5]. -/
theorem boundedVariation_time_cumulative_of_integrable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {T : ℝ≥0} (g : Iic T →
    E) (hg : Integrable g (occupationTimeMeasure T)) : BoundedVariationOn (fun u => ∫ v in Iic u,
      g v ∂occupationTimeMeasure T) univ := by
  let μ := occupationTimeMeasure T
  have hinc (s t : Iic T) (hst : s ≤ t) : (∫ v in Iic t, g v ∂μ) - (∫ v in Iic s, g v ∂μ) = ∫ v in
    Ioc s t, g v ∂μ := by
    rw [← setIntegral_sdiff measurableSet_Iic hg.integrableOn (Iic_subset_Iic.mpr hst)]
    rw [Iic_sdiff_Iic]
  have hbound : eVariationOn (fun u => ∫ v in Iic u, g v ∂μ) univ ≤ ∫⁻ v, ‖g v‖ₑ ∂μ := by
    simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]
    intro n u ⟨hu, _⟩
    let ν := μ.withDensity (fun v => ‖g v‖ₑ)
    calc
      _ ≤ ∑ i ∈ Finset.range n, ν (Ioc (u i) (u (i + 1))) := by
        apply Finset.sum_le_sum
        intro i _; rw [eDist_eq_eNorm_sub, hinc _ _ (hu (Nat.le_succ i))]
        rw [withDensity_apply _ measurableSet_Ioc]; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ν univ := by
        apply sum_measure_le_measure_univ (fun _ _ => measurableSet_Ioc.nullMeasurableSet)
        intro i _ j _ hij
        rcases lt_or_gt_of_ne hij with h | h
        · apply Disjoint.aedisjoint
          exact disjoint_left.mpr (fun v hvi hvj =>
            (not_lt_of_ge (hvi.2.trans (hu h))) hvj.1)
        · apply Disjoint.aedisjoint
          exact disjoint_left.mpr (fun v hvi hvj =>
            (not_lt_of_ge (hvj.2.trans (hu h))) hvi.1)
      _ = _ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ne_top_of_le_ne_top hg.2.ne hbound

/-- The Stieltjes differential of an ordinary integrated continuous drift is the time measure with
that drift as density; [BI-4.5]. -/
theorem vectorMeasure_time_cumulative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {T : ℝ≥0} (g : Iic T → E) (hg :
    Integrable g (occupationTimeMeasure T)) (hv : BoundedVariationOn (fun u => ∫ v in Iic u,
      g v ∂occupationTimeMeasure T) univ) : hv.vectorMeasure =
    (occupationTimeMeasure T).withDensityᵥ g := by
  have hc := continuous_time_cumulative_of_integrable g hg
  apply VectorMeasure.ext_of_Icc
  intro s t hst; rw [hv.vectorMeasure_Icc hst, hc.continuousAt.continuousWithinAt.rightLim_eq,
    hc.continuousAt.continuousWithinAt.leftLim_eq,
    withDensityᵥ_apply hg measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← setIntegral_sdiff measurableSet_Iic hg.integrableOn (Iic_subset_Iic.mpr hst)]
  rw [Iic_sdiff_Iic]

private theorem fderiv_complex_exp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r :
  ℂ →L[ℝ] ℝ) (z : ℂ) (l : E →L[ℝ] ℂ) (x : E) :
    fderiv ℝ (fun y => r (Complex.exp (z + l y))) x = r.comp (Complex.exp (z + l x) • l) := by
  exact (r.hasFDerivAt.comp x ((l.hasFDerivAt.const_add z).cexp)).fderiv

private theorem fderiv_fderiv_complex_exp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ
  E] (r : ℂ →L[ℝ] ℝ) (z : ℂ) (l : E →L[ℝ] ℂ) (x : E)
    : fderiv ℝ (fderiv ℝ (fun y => r (Complex.exp (z + l y)))) x = (ContinuousLinearMap.compL ℝ E ℂ
      ℝ r).comp ((Complex.exp (z + l x) • l).smulRight
    l) := by
  have hgrad : fderiv ℝ (fun y => r (Complex.exp (z + l y))) = fun y => r.comp (Complex.exp (z + l
    y) • l) :=
    funext (fderiv_complex_exp_linear r z l)
  rw [hgrad]; exact ((ContinuousLinearMap.compL ℝ E ℂ ℝ r).hasFDerivAt.comp x
    (((l.hasFDerivAt.const_add z).cexp).smul_const l)).fderiv

/-- Real linear components of an exponential of a linear spatial test and a linear time compensation
are closed-horizon C12 functions; [BI-4.5]. -/
noncomputable def expLinearC12 {ι : Type*} [Fintype ι] (T : ℝ≥0) (r : ℂ →L[ℝ] ℝ) (c : ℝ) (l :
  EuclideanSpace ℝ ι →L[ℝ] ℂ) : C12Function ι T where
  toFun := fun t x => r (Complex.exp ((c * t : ℝ) + l x))
  timeDeriv := fun t x => r ((c : ℂ) * Complex.exp ((c * t : ℝ) + l x))
  spatialC2 := by
    constructor
    · intro u
      exact r.contDiff.comp ((contDiff_const.add l.contDiff).cexp)
    · simp_rw [fderiv_fderiv_complex_exp_linear]
      have hs (z : ℂ) : (z • l).smulRight l = z • l.smulRight l := by
        ext v w
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
        ring
      simp_rw [hs]
      fun_prop
  continuous := by fun_prop
  continuous_gradient := by
    simp_rw [fderiv_complex_exp_linear]
    fun_prop
  continuous_timeDeriv := by fun_prop
  hasDerivWithinAt := by
    intro u x
    have hd : HasDerivAt (fun t : ℝ => (c * t : ℝ)) c (u.val : ℝ) := by
        convert! (hasDerivAt_id (u.val : ℝ)).const_mul c using 1
        simp only [mul_one]
    have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (u.val : ℝ) hd
    have he := (hdc.add_const (l x)).cexp
    have hr := r.hasFDerivAt.comp_hasDerivAt (u.val : ℝ) he
    convert! hr.hasDerivWithinAt using 1
    simp only [Function.comp_def, Complex.ofRealCLM_apply, mul_comm]

/-- The spatial differential of the real linear component of an exponential test, used in the
product calculation of [BI-4.5]. -/
theorem expLinearC12_gradient {ι : Type*} [Fintype ι] {T : ℝ≥0} (r : ℂ →L[ℝ] ℝ) (c : ℝ) (l :
  EuclideanSpace ℝ ι →L[ℝ] ℂ) (u : Iic T) (x v :
    EuclideanSpace ℝ ι) : (expLinearC12 T r c l).gradient u x v = r (Complex.exp ((c * (u.val : ℝ) :
      ℝ) + l x) * l v) := by
  dsimp only [C12Function.gradient, expLinearC12]
  rw [fderiv_complex_exp_linear]; rfl

/-- A complex exponential with linear time compensation, represented by its two real C12 components
for Itô's formula in [BI-4.5]. -/
noncomputable def complexExpLinearC12 {ι : Type*} [Fintype ι] (T : ℝ≥0) (c : ℝ) (l : EuclideanSpace
  ℝ ι →L[ℝ] ℂ) : ComplexC12Function ι T :=
  ⟨expLinearC12 T Complex.reCLM c l, expLinearC12 T Complex.imCLM c l⟩

/-- Evaluation of the C12 exponential test is the ordinary complex exponential; [BI-4.5]. -/
theorem complexExpLinearC12_eval {ι : Type*} [Fintype ι] {T : ℝ≥0} (c : ℝ) (l : EuclideanSpace ℝ ι
  →L[ℝ] ℂ) (u : Iic T) (x : EuclideanSpace ℝ ι) :
    (complexExpLinearC12 T c l).eval u x = Complex.exp ((c * (u.val : ℝ) : ℝ) + l x) := by
  change ((Complex.exp ((c * (u.val : ℝ) : ℝ) + l x)).re : ℂ) + Complex.I *
      ((Complex.exp ((c * (u.val :
    ℝ) : ℝ) + l x)).im : ℂ) = _
  simpa only [mul_comm] using Complex.re_add_im (Complex.exp ((c * (u.val : ℝ) : ℝ) + l x))

/-- The differential of a complex linear exponential is the exponential times its linear spatial
test; [BI-4.5]. -/
theorem complexExpLinearC12_gradient {ι : Type*} [Fintype ι] {T : ℝ≥0} (c : ℝ) (l : EuclideanSpace ℝ
  ι →L[ℝ] ℂ) (u : Iic T) (x v : EuclideanSpace ℝ ι)
    : (complexExpLinearC12 T c l).gradient u x v = Complex.exp ((c * (u.val : ℝ) : ℝ) + l x) * l v
      := by
  change (((expLinearC12 T Complex.reCLM c l).gradient u x v : ℝ) : ℂ) + Complex.I * (((expLinearC12
    T Complex.imCLM c l).gradient u x v : ℝ) : ℂ) = _
  rw [expLinearC12_gradient, expLinearC12_gradient]
  simpa only [Complex.reCLM_apply, Complex.imCLM_apply, mul_comm] using Complex.re_add_im
    (Complex.exp ((c * (u.val : ℝ) : ℝ) + l x) * l v)

private theorem expLinearC12_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (r : ℂ
  →L[ℝ] ℝ) (c : ℝ) (l : EuclideanSpace ℝ ι →L[ℝ] ℂ) (a :
    Matrix ι ι ℝ) (u : Iic T) (x : EuclideanSpace ℝ ι) : (expLinearC12 T r c l).generator a u x
      = r ((c : ℂ) * Complex.exp ((c * (u.val : ℝ) : ℝ) + l
    x)) + (1 / 2 : ℝ) * ∑ i, ∑ j, a i j * r (Complex.exp ((c * (u.val : ℝ) : ℝ) + l x) * l
      (EuclideanSpace.single i 1) * l (EuclideanSpace.single j 1))
    := by
  dsimp only [C12Function.generator, expLinearC12, spatialHessian]
  simp_rw [fderiv_fderiv_complex_exp_linear]
  rfl

/-- The generator of a complex linear exponential contains its time compensation and the bilinear
covariance contraction, without complex conjugation; [BI-4.5]. -/
theorem complexExpLinearC12_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (c : ℝ) (l :
  EuclideanSpace ℝ ι →L[ℝ] ℂ) (a : Matrix ι ι ℝ) (u
    : Iic T) (x : EuclideanSpace ℝ ι) : (complexExpLinearC12 T c l).generator a u x = (c : ℂ) *
      Complex.exp ((c * (u.val : ℝ) : ℝ) + l x) + (1 / 2 : ℂ)
    * ∑ i, ∑ j, (a i j : ℂ) * (Complex.exp ((c * (u.val : ℝ) : ℝ) + l x) *
        l (EuclideanSpace.single i
      1) * l (EuclideanSpace.single j 1)) := by
  change (((expLinearC12 T Complex.reCLM c l).generator a u x : ℝ) : ℂ) +
    Complex.I * (((expLinearC12 T Complex.imCLM c l).generator a u x : ℝ) : ℂ) = _
  rw [expLinearC12_generator, expLinearC12_generator]
  apply Complex.ext
  · simp
  · simp

/-- Stieltjes integration against an integrated continuous drift agrees with ordinary time
integration; [BI-4.5]. -/
theorem stieltjes_time_cumulative {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {T : ℝ≥0} (g : Iic T → E) (hg : Integrable g (occupationTimeMeasure T)) (hv :
      BoundedVariationOn (fun u => ∫ v in Iic u, g v
    ∂occupationTimeMeasure T) univ) (L : Iic T → E →L[ℝ] G) (hL : Continuous L) :
      hv.vectorMeasure.Integrable L ∧ (∫ᵛ v, L v
    ∂[(ContinuousLinearMap.apply ℝ G).flip; hv.vectorMeasure]) = ∫ v, L v (g v)
      ∂occupationTimeMeasure T := by
  classical
  let μ := occupationTimeMeasure T
  let A := fun u => ∫ v in Iic u, g v ∂μ
  let p := TimePartition.uniform T
  have hp := TimePartition.tendsto_mesh_uniform T
  have hc : Continuous A := continuous_time_cumulative_of_integrable g hg
  have hs := TimePartition.tendsto_stieltjesSum p hp A hc hv L hL
  let F := fun n v => (p n).leftStep L v (g v)
  have hpos : ∀ᵐ v ∂μ, (0 : ℝ≥0) < v.val := by
    filter_upwards [μ.ae_ne (⟨0, T.val_nonneg⟩ : Iic T)] with v hv0 using pos_iff_ne_zero.mpr
        (fun he => hv0
      (Subtype.ext he))
  have hstep (n : ℕ) : StronglyMeasurable ((p n).leftStep L) := by
    unfold TimePartition.leftStep
    exact Finset.stronglyMeasurable_fun_sum _ (fun _ _ =>
      stronglyMeasurable_const.indicator measurableSet_Ioc)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  have hbound (n : ℕ) : ∀ᵐ v ∂μ, ‖F n v‖ ≤ C * ‖g v‖ := by
    filter_upwards [hpos] with v hv0
    obtain ⟨k, hk⟩ := (p n).exists_cell v hv0
    change ‖((p n).leftStep L v) (g v)‖ ≤ _
    rw [(p n).leftStep_eq L v k hk]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ (mem_univ _)) (norm_nonneg _))
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun n => F n v) atTop (𝓝 (L v (g v))) := by
    filter_upwards [hpos] with v hv0
    exact ((ContinuousLinearMap.apply ℝ G (g v)).continuous.tendsto (L v)).comp
      (TimePartition.tendsto_leftStep p hp L hL v hv0)
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ := (isBoundedBilinearMap_apply (𝕜
    := ℝ)).continuous.comp_aestronglyMeasurable
      ((hstep n).aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have heq (n : ℕ) : (∫ v, F n v ∂μ) = ∑ k : Fin (p n).count, L ((p n).point k.castSucc) (A ((p
    n).point k.succ) - A ((p n).point k.castSucc)) := by
    have hfun : F n = fun v => ∑ k : Fin (p n).count, (Ioc ((p n).point k.castSucc) ((p n).point
      k.succ)).indicator
          (fun v => L ((p n).point k.castSucc) (g v)) v := by
      funext v
      dsimp only [F, TimePartition.leftStep]
      rw [sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hvk : v ∈ Ioc ((p n).point k.castSucc) ((p n).point k.succ)
      · simp only [indicator_of_mem hvk]
      · simp only [indicator_of_notMem hvk, zero_apply]
    rw [hfun, integral_finsetSum _ (fun k _ =>
      ((L ((p n).point k.castSucc)).integrable_comp hg).indicator measurableSet_Ioc)]
    apply Finset.sum_congr rfl
    intro k _; rw [integral_indicator measurableSet_Ioc, (L ((p n).point
      k.castSucc)).integral_comp_comm hg.integrableOn]
    congr 1
    rw [← setIntegral_sdiff measurableSet_Iic hg.integrableOn (Iic_subset_Iic.mpr ((p
      n).monotone_point (Fin.castSucc_le_succ k))), Iic_sdiff_Iic]
  have ht := tendsto_integral_of_dominated_convergence (fun v => C * ‖g v‖) hmeas (hg.norm.const_mul
    C) hbound hlim
  exact ⟨hs.1, tendsto_nhds_unique hs.2 (ht.congr' (Eventually.of_forall heq))⟩

/-- Restricting a Stieltjes drift integral gives the corresponding restricted ordinary time
integral; [BI-4.5]. -/
theorem stieltjes_time_cumulative_on {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {T : ℝ≥0} (g : Iic T → E) (hg : Integrable g (occupationTimeMeasure T)) (hv :
      BoundedVariationOn (fun u => ∫ v in Iic u, g v
    ∂occupationTimeMeasure T) univ) (L : Iic T → E →L[ℝ] G) (hL : Continuous L) (A : Set (Iic T))
      (hA : MeasurableSet A) : (∫ᵛ v in A, L v
    ∂[(ContinuousLinearMap.apply ℝ G).flip; hv.vectorMeasure]) = ∫ v in A, L v (g v)
      ∂occupationTimeMeasure T := by
  let g' := A.indicator g
  have hg' : Integrable g' (occupationTimeMeasure T) := hg.indicator hA
  have hv' := boundedVariation_time_cumulative_of_integrable g' hg'
  have he : hv'.vectorMeasure = hv.vectorMeasure.restrict A := by
    rw [vectorMeasure_time_cumulative g' hg', vectorMeasure_time_cumulative g hg]
    ext S hS
    rw [withDensityᵥ_apply hg' hS, VectorMeasure.restrict_apply _ hA hS,
      withDensityᵥ_apply hg (hS.inter hA), integral_indicator (μ := (occupationTimeMeasure
        T).restrict S) hA,
      Measure.restrict_restrict hA, inter_comm A S]
  have hh := (stieltjes_time_cumulative g' hg' hv' L hL).2
  rw [he] at hh
  refine hh.trans ?_
  rw [← integral_indicator hA]
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    by_cases hvA : v ∈ A
    · simp only [g', indicator_of_mem hvA]
    · simp only [g', indicator_of_notMem hvA, map_zero])

/-- Continuous linear maps preserve true martingales, as used for the real and imaginary exponential
components in [BI-4.5]. -/
theorem martingale_map_clm {Ω E G τ : Type*} {mΩ : MeasurableSpace Ω} [Preorder τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {P : Measure Ω} {ℱ : Filtration τ mΩ}
      {Y : τ → Ω → E} (hY : Martingale Y ℱ P) (r : E
    →L[ℝ] G) : Martingale (fun u ω => r (Y u ω)) ℱ P := by
  refine ⟨fun u => r.continuous.comp_stronglyMeasurable (hY.stronglyMeasurable u), ?_⟩
  intro s t hst; exact (r.comp_condExp_comm (hY.integrable t)).symm.trans ((hY.condExp_ae_eq
    hst).fun_comp r)

/-- A continuous square-integrable martingale has square-integrable
finite-horizon time sections. Conditional Jensen gives the terminal
second-moment bound used to globalize the product in [BI-4.5]. -/
theorem martingale_integrable_sq_time {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {L : Iic T → Ω → ℝ} (hL : Martingale L (finiteHorizonFiltration ℱ T) P) (hc : ∀ᵐ ω ∂P,
      Continuous (fun u => L u ω)) (hLp : MemLp (L ⟨T, le_rfl⟩) 2
    P) : Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then L ⟨z.1, hz⟩ z.2 ^ 2 else 0)
      (timeProbabilityMeasure T P) := by
  let K := fun v ω => if hv : v ≤ T then L ⟨v, hv⟩ ω else 0
  have hKu (u : Iic T) : K u.val = L u := by
    funext ω
    dsimp only [K]
    split
    · rfl
    · rename_i hu
      exact (hu u.property).elim
  have hKa : IsContinuousAdaptedOn ℱ T P K :=
    ⟨fun u => by rw [hKu]; exact (hL.stronglyMeasurable u).measurable,
      by simpa only [hKu] using hc⟩
  have hm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω => K z.1 z.2 ^ 2) (timeProbabilityMeasure T P) :=
    ((aestronglyMeasurable_predictable_of_continuous_adapted hKa).mono (predictable_le_product
      ℱ)).pow 2
  let C := ∫ ω, L ⟨T, le_rfl⟩ ω ^ 2 ∂P
  have hb v : (∫ ω, ‖K v ω ^ 2‖ ∂P) ≤ C := by
    by_cases hv : v ≤ T
    · have he : P[L ⟨T, le_rfl⟩ | ℱ v] =ᵐ[P] L ⟨v, hv⟩ :=
        hL.condExp_ae_eq (i := ⟨v, hv⟩) (j := ⟨T, le_rfl⟩) hv
      have hr : Integrable (fun ω => ‖L ⟨T, le_rfl⟩ ω‖ ^ (2 : ℝ)) P := by
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hLp.integrable_sq
      have hj := integral_norm_condExp_rpow_le (m := ℱ v) (p := 2) (by norm_num) hr
      have hj' : (∫ ω, P[L ⟨T, le_rfl⟩ | ℱ v] ω ^ 2 ∂P) ≤ C := by
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hj
      refine le_trans (le_of_eq (integral_congr_ae ?_)) hj'
      filter_upwards [he] with ω hω
      simp only [K, dite_eq_left hv, Real.norm_eq_abs, hω]
      exact abs_of_nonneg (sq_nonneg (L ⟨v, hv⟩ ω))
    · simp only [K, dite_eq_right hv, zero_pow (by decide : 2 ≠ 0), norm_zero, integral_zero]
      exact integral_nonneg (fun _ => sq_nonneg _)
  have hi v : Integrable (fun ω => K v ω ^ 2) P := by
    by_cases hv : v ≤ T
    · have he := hL.condExp_ae_eq (i := (⟨v, hv⟩ : Iic T)) (j := ⟨T, le_rfl⟩) hv
      have hvp : MemLp (L ⟨v, hv⟩) 2 P := (hLp.condExp one_le_two).ae_eq he
      simpa only [K, dite_eq_left hv] using hvp.integrable_sq
    · have hz : (fun ω => K v ω ^ 2) = (fun _ : Ω => (0 : ℝ)) := by
        funext ω
        simp only [K, dite_eq_right hv, zero_pow (by decide : 2 ≠ 0)]
      rw [hz]
      exact integrable_const 0
  have hjoint : Integrable (fun z : ℝ≥0 × Ω => K z.1 z.2 ^ 2) (timeProbabilityMeasure T P) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall hi, ?_⟩
    apply (integrable_const C).mono' hm.norm.integral_prod_right'
    exact Eventually.of_forall (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hb v)
  apply hjoint.congr
  exact Eventually.of_forall (fun z => by
    dsimp only [K]
    split
    · rfl
    · simp only [zero_pow (by decide : 2 ≠ 0)])
/-- The exact product telescope separates the two left sums and cross term; [BI-3.4a]. -/
theorem TimePartition.product_telescope {T : ℝ≥0} (p : TimePartition T) (F G : Iic T → ℝ) : F ⟨T,
  le_rfl⟩ * G ⟨T, le_rfl⟩ - F ⟨0, T.val_nonneg⟩ * G ⟨0, T.val_nonneg⟩ =
    (∑ k : Fin p.count, F (p.point k.castSucc) * (G (p.point k.succ) - G (p.point k.castSucc))) + (∑
      k : Fin p.count, G (p.point k.castSucc) * (F
    (p.point k.succ) - F (p.point k.castSucc))) + ∑ k : Fin p.count, (F (p.point k.succ) - F
      (p.point k.castSucc)) * (G (p.point k.succ) - G (p.point
    k.castSucc)) := by
  have hf := Fin.sum_univ_succ (fun k => F (p.point k) * G (p.point k))
  have hl := Fin.sum_univ_castSucc (fun k => F (p.point k) * G (p.point k))
  rw [p.first] at hf
  rw [p.last] at hl
  have ht : F ⟨T, le_rfl⟩ * G ⟨T, le_rfl⟩ - F ⟨0, T.val_nonneg⟩ * G ⟨0, T.val_nonneg⟩ =
      ∑ k : Fin p.count, (F (p.point k.succ) * G (p.point k.succ) -
        F (p.point k.castSucc) * G (p.point k.castSucc)) := by
    rw [Finset.sum_sub_distrib]
    linarith only [hf, hl]
  rw [ht, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Continuous paths have zero cross variation with finite variation; [BI-3.4a]. -/
theorem TimePartition.tendsto_cross_finiteVariation {T : ℝ≥0} (p : ℕ → TimePartition T) (hp :
  Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) (F A : Iic T
    → ℝ) (hF : Continuous F) (hA : BoundedVariationOn A univ) : Tendsto (fun n => ∑ k : Fin (p
      n).count, (F ((p n).point k.succ) - F ((p n).point
    k.castSucc)) * (A ((p n).point k.succ) - A ((p n).point k.castSucc))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => (norm_mul _ _).le)))
  exact TimePartition.tendsto_sum_norm_mul_norm_of_boundedVariation_provider p hp F A hF hA

/-- The limits of the three telescope terms identify the product increment; [BI-3.4a]. -/
theorem TimePartition.product_identity_of_limits {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure
  Ω} [IsFiniteMeasure P] {T : ℝ≥0} (p : ℕ →
    TimePartition T) (M Y : Iic T → Ω → ℝ) (hMm : ∀ u, Measurable (M u)) (hYm : ∀ u, Measurable (Y
      u)) (U V W : Ω → ℝ) (hU : TendstoInMeasure P (fun n
    ω => ∑ k : Fin (p n).count, M ((p n).point k.castSucc) ω * (Y ((p n).point k.succ) ω - Y ((p
      n).point k.castSucc) ω)) atTop U) (hV :
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count, Y ((p n).point k.castSucc) ω * (M ((p
      n).point k.succ) ω - M ((p n).point k.castSucc) ω))
    atTop V) (hW : TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count, (M ((p n).point k.succ) ω -
      M ((p n).point k.castSucc) ω) * (Y ((p n).point
    k.succ) ω - Y ((p n).point k.castSucc) ω)) atTop W) : ∀ᵐ ω ∂P, M ⟨T, le_rfl⟩ ω * Y ⟨T,
      le_rfl⟩ ω - M ⟨0, T.val_nonneg⟩ ω * Y ⟨0, T.val_nonneg⟩ ω = (U ω + V ω) + W ω
    := by
  let A := fun n ω => ∑ k : Fin (p n).count,
    M ((p n).point k.castSucc) ω * (Y ((p n).point k.succ) ω - Y ((p n).point k.castSucc) ω)
  let B := fun n ω => ∑ k : Fin (p n).count,
    Y ((p n).point k.castSucc) ω * (M ((p n).point k.succ) ω - M ((p n).point k.castSucc) ω)
  let C := fun n ω => ∑ k : Fin (p n).count,
    (M ((p n).point k.succ) ω - M ((p n).point k.castSucc) ω) *
      (Y ((p n).point k.succ) ω - Y ((p n).point k.castSucc) ω)
  have hAm n : Measurable (A n) := Finset.measurable_sum _ (fun _ _ => (hMm _).mul ((hYm _).sub (hYm
    _)))
  have hBm n : Measurable (B n) := Finset.measurable_sum _ (fun _ _ => (hYm _).mul ((hMm _).sub (hMm
    _)))
  have hCm n : Measurable (C n) := Finset.measurable_sum _ (fun _ _ => ((hMm _).sub (hMm _)).mul
    ((hYm _).sub (hYm _)))
  have hab := tendstoInMeasure_real_binary A B U V hAm hBm hU hV (fun z => z.1 + z.2) (by fun_prop)
  have habc := tendstoInMeasure_real_binary (fun n ω => A n ω + B n ω) C (fun ω => U ω + V ω) W
    (fun n => (hAm n).add (hBm n)) hCm hab hW (fun z => z.1 + z.2) (by fun_prop)
  have hconstant : TendstoInMeasure P (fun _ ω => M ⟨T, le_rfl⟩ ω * Y ⟨T, le_rfl⟩ ω -
      M ⟨0, T.val_nonneg⟩ ω * Y ⟨0, T.val_nonneg⟩ ω) atTop
      (fun ω => M ⟨T, le_rfl⟩ ω * Y ⟨T, le_rfl⟩ ω - M ⟨0, T.val_nonneg⟩ ω * Y ⟨0,
          T.val_nonneg⟩ ω) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => (((hMm _).mul (hYm _)).sub ((hMm _).mul (hYm
      _))).aestronglyMeasurable)
      (Eventually.of_forall (fun _ => tendsto_const_nhds))
  exact tendstoInMeasure_ae_unique hconstant (habc.congr
    (fun n => Eventually.of_forall (fun ω => ((p n).product_telescope (fun u => M u ω) (fun u => Y u
      ω)).symm)) EventuallyEq.rfl)

/-- A continuous adapted coefficient dominated by an L² input has an
integrable squared time-probability section. This is the square-integrability
bound for the stochastic product coefficients in [BI-4.5]. -/
theorem integrable_sq_of_continuous_adapted_dominated
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (H : Iic T → Ω → ℝ)
    (ha : ∀ u, Measurable[ℱ u.val] (H u))
    (hc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (f : Lp ℝ 2 (timeProbabilityMeasure T P)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, |H ⟨z.1, hz⟩ z.2| ≤ C * |f z|) :
    Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then H ⟨z.1, hz⟩ z.2 ^ 2 else 0)
      (timeProbabilityMeasure T P) := by
  let K := fun v ω => if hv : v ≤ T then H ⟨v, hv⟩ ω else 0
  have hKu (u : Iic T) : K u.val = H u := by
    funext ω
    dsimp only [K]
    split
    · rfl
    · rename_i hu
      exact (hu u.property).elim
  have hKa : IsContinuousAdaptedOn ℱ T P K :=
    ⟨fun u => by rw [hKu]; exact ha u, by simpa only [hKu] using hc⟩
  have hm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω => K z.1 z.2 ^ 2) (timeProbabilityMeasure T P) :=
    ((aestronglyMeasurable_predictable_of_continuous_adapted hKa).mono (predictable_le_product
      ℱ)).pow 2
  have hi : Integrable (fun z : ℝ≥0 × Ω => K z.1 z.2 ^ 2) (timeProbabilityMeasure T P) := by
    apply ((Lp.memLp f).const_mul C).integrable_sq.mono' hm
    filter_upwards [hb, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hzt
    simp only [K, dite_eq_left hzt.2, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (H ⟨z.1,
      hzt.2⟩ z.2))]
    calc
      _ = |H ⟨z.1, hzt.2⟩ z.2| ^ 2 := (sq_abs _).symm
      _ ≤ (C * |f z|) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))).mpr (hz
        hzt.2)
      _ = (C * f z) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  apply hi.congr
  exact Eventually.of_forall (fun z => by
    dsimp only [K]
    split
    · rfl
    · simp only [zero_pow (by decide : 2 ≠ 0)])

/-- The guarded time section of a continuous adapted process is jointly
measurable for finite-horizon integration; [BI-3.4a], [BI-4.5]. -/
theorem aestronglyMeasurable_finiteHorizon_extension
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (H : Iic T → Ω → ℝ)
    (ha : ∀ u, Measurable[ℱ u.val] (H u))
    (hc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) :
    AEStronglyMeasurable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then H ⟨z.1, hz⟩ z.2 else 0)
      (timeProbabilityMeasure T P) := by
  let K := fun v ω => if hv : v ≤ T then H ⟨v, hv⟩ ω else 0
  have hKu (u : Iic T) : K u.val = H u := by
    funext ω
    dsimp only [K]
    split
    · rfl
    · rename_i hu
      exact (hu u.property).elim
  exact (aestronglyMeasurable_predictable_of_continuous_adapted
    (show IsContinuousAdaptedOn ℱ T P K from
      ⟨fun u => by rw [hKu]; exact ha u, by simpa only [hKu] using hc⟩)).mono
        (predictable_le_product ℱ)

/-- An adapted version of the conditional expectations of a positive, integrable, mean-one terminal
density is a true mean-one martingale; [BI-4.5]. -/
theorem density_martingale_of_condExp_provider {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) (ρ : Ω → ℝ) (hρint : Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) (hρone : (∫ ω, ρ ω ∂P)
      = 1) (L : Iic T → Ω → ℝ) (hLmeas : ∀ u,
    Measurable[ℱ u.val] (L u)) (hLcond : ∀ u : Iic T, P[ρ | ℱ u.val] =ᵐ[P] L u) : Martingale L
      (finiteHorizonFiltration ℱ T) P ∧ (∀ u : Iic T, Integrable
    (L u) P ∧ (∫ ω, L u ω ∂P) = 1 ∧ (∀ᵐ ω ∂P, 0 < L u ω)) ∧ IsProbabilityMeasure (P.withDensity (fun
      ω => ENNReal.ofReal (ρ ω))) ∧ P ≪ P.withDensity
    (fun ω => ENNReal.ofReal (ρ ω)) ∧ P.withDensity (fun ω => ENNReal.ofReal (ρ ω)) ≪ P := by
  -- Conditional expectations form a martingale in the restricted filtration.
  have hm : Martingale L (finiteHorizonFiltration ℱ T) P := (martingale_condExp ρ
    (finiteHorizonFiltration ℱ T) P).congr
      (fun u => (hLmeas u).stronglyMeasurable) hLcond
  refine ⟨hm, ?_, probability_and_equivalence_of_density hρint hρpos hρone⟩
  intro u
  refine ⟨integrable_condExp.congr (hLcond u), ?_, ?_⟩
  · calc (∫ ω, L u ω ∂P) = ∫ ω, P[ρ | ℱ u.val] ω ∂P := integral_congr_ae (hLcond u).symm
      _ = 1 := (integral_condExp (ℱ.le u.val)).trans hρone
  · filter_upwards [condExp_pos_of_ae_pos (ℱ.le u.val) hρint hρpos, hLcond u] with ω hp he
    rwa [← he]

/-- Bayes' conditional-expectation formula for an equivalent positive mean-one density, for real or
complex Banach-valued variables; [BI-4.5]. -/
theorem condExp_withDensity_bayes_provider {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P :
    Measure Ω} [IsProbabilityMeasure P] (ℳ : MeasurableSpace Ω) (hℳ : ℳ ≤ mΩ) (ρ : Ω → ℝ) (hρint :
      Integrable ρ P) (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) (hρone :
    (∫ ω, ρ ω ∂P) = 1) (X : Ω → E) (hX : Integrable X (P.withDensity (fun ω => ENNReal.ofReal (ρ
      ω)))) : Integrable (fun ω => ρ ω • X ω) P ∧
    (P.withDensity (fun ω => ENNReal.ofReal (ρ ω)))[X | ℳ] =ᵐ[P] fun ω => (P[ρ | ℳ] ω)⁻¹ • P[(fun ω
      => ρ ω • X ω) | ℳ] ω := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (ρ ω))
  have hQ : IsProbabilityMeasure Q := (probability_and_equivalence_of_density hρint hρpos hρone).1
  -- The weighted reference variable and the weighted Q-conditional expectation
  -- are integrable by the density integral identity.
  have hρX := (integrable_positive_density_iff hρint hρpos X).mp hX
  let Y := Q[X | ℳ]
  have hY : Integrable Y Q := integrable_condExp
  have hρY := (integrable_positive_density_iff hρint hρpos Y).mp hY
  -- Pull out the measurable Q-conditional expectation under the reference law.
  have hpull : P[(fun ω => ρ ω • Y ω) | ℳ] =ᵐ[P] fun ω => P[ρ | ℳ] ω • Y ω :=
    condExp_smul_of_aestronglyMeasurable_right hρint hρY
      stronglyMeasurable_condExp.aestronglyMeasurable
  -- Its set integrals agree with those of the weighted terminal variable.
  have hsame : P[(fun ω => ρ ω • Y ω) | ℳ] =ᵐ[P] P[(fun ω => ρ ω • X ω) | ℳ] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hℳ hρX (fun _ _ _
      => integrable_condExp.integrableOn) _
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rw [setIntegral_condExp hℳ hρY hs, ← (setIntegral_positive_density hρint hρpos Y hY (hℳ _
      hs)).2,
      ← (setIntegral_positive_density hρint hρpos X hX (hℳ _ hs)).2]
    exact setIntegral_condExp hℳ hX hs
  refine ⟨hρX, ?_⟩
  -- Strict positivity permits cancellation of the conditional density.
  filter_upwards [hpull, hsame, condExp_pos_of_ae_pos hℳ hρint hρpos] with ω hp hs hpos
  change Y ω = _
  rw [← hs, hp, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]

/-- A positive adapted density starting from one plus a finite sum of continuous L² Brownian
integrals is a true martingale; [BI-4.5]. -/
theorem explicitDensity_true_martingale_provider {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn
      ℱ a T B P) (L : Iic T → Ω → ℝ) (hLmeas : ∀ u,
    Measurable[ℱ u.val] (L u)) (hLpos : ∀ᵐ ω ∂P, ∀ u : Iic T, 0 < L u ω) (f : ι
      → elementaryIntegralDomain ℱ T P) (I : ι → Iic T → Ω → ℝ) (hI : ∀ i,
    IsContinuousBrownianIntegral hB i (f i) (I i)) (hLint : ∀ᵐ ω ∂P, ∀ u : Iic T, L u ω = 1 + ∑ i,
      I i u ω) : Martingale L (finiteHorizonFiltration ℱ
    T) P ∧ (∀ᵐ ω ∂P, Continuous (fun u : Iic T => L u ω)) ∧ (∀ u : Iic T, MemLp (L u) 2 P
      ∧ Integrable (L u) P ∧ (∫ ω, L u ω ∂P) = 1 ∧ P[L ⟨T, le_rfl⟩
    | ℱ u.val] =ᵐ[P] L u) ∧ IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (L ⟨T,
      le_rfl⟩ ω))) ∧ P ≪ P.withDensity (fun ω =>
    ENNReal.ofReal (L ⟨T, le_rfl⟩ ω)) ∧ P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω)) ≪
      P := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  have hIm i := (hI i).martingale_provider
  have heq (u : Iic T) : L u =ᵐ[P] fun ω => 1 + ∑ i, I i u ω := hLint.mono (fun _ h => h u)
  -- Each continuous L² integral is a true martingale; so is their finite sum.
  have hsum (S : Finset ι) : Martingale (fun u ω => ∑ i ∈ S, I i u ω) (finiteHorizonFiltration ℱ T)
    P := by
    induction S using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using martingale_const (finiteHorizonFiltration ℱ T) P (0 : ℝ)
    | @insert i S hi hS =>
        simpa only [Finset.sum_insert hi, Pi.add_def] using (hIm i).1.add hS
  have hm : Martingale L (finiteHorizonFiltration ℱ T) P := ((martingale_const
    (finiteHorizonFiltration ℱ T) P (1 : ℝ)).add
      (hsum Finset.univ)).congr (fun u => (hLmeas u).stronglyMeasurable)
      (fun u => (heq u).symm)
  -- The representation also transfers continuity and square integrability.
  have hc : ∀ᵐ ω ∂P, Continuous (fun u : Iic T => L u ω) := by
    filter_upwards [hLint, ae_all_iff.mpr (fun i => (hI i).2.1)] with ω hω hi
    have hp : (fun u : Iic T => L u ω) = fun u => 1 + ∑ i, I i u ω := funext hω
    rw [hp]; exact continuous_const.add (continuous_finsetSum _ (fun i _ => hi i))
  have hmem (u : Iic T) : MemLp (L u) 2 P := ((memLp_const (1 : ℝ)).add (memLp_finsetSum Finset.univ
    (fun i _ => (hIm i).2 u))).ae_eq (heq u).symm
  -- The integral terms have zero mean, leaving the constant one.
  have hmeanI (i : ι) (u : Iic T) : (∫ ω, I i u ω ∂P) = 0 := (integral_congr_ae ((hI i).2.2
    u)).trans
      (integral_brownianIntegralL2_provider hB i u (f i)).2
  have hmean (u : Iic T) : (∫ ω, L u ω ∂P) = 1 := by
    rw [integral_congr_ae (heq u), integral_add (integrable_const (1 : ℝ)) (integrable_finsetSum _
      (fun i _ => (hIm i).1.integrable u)),
      integral_const, integral_finsetSum _ (fun i _ => (hIm i).1.integrable u)]
    simp only [hmeanI, Finset.sum_const_zero, probReal_univ, smul_eq_mul, one_mul, add_zero]
  refine ⟨hm, hc, ?_, probability_and_equivalence_of_density (hm.integrable ⟨T, le_rfl⟩) (hLpos.mono
    (fun _ h => h ⟨T, le_rfl⟩)) (hmean ⟨T, le_rfl⟩)⟩
  intro u; exact ⟨hmem u, hm.integrable u, hmean u, hm.condExp_ae_eq u.property⟩

end PathLaws
end
