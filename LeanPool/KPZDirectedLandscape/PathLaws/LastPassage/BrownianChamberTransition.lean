/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.KarlinMcGregorTest
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.OrderedProductDeterminant
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.ContinuousPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltrationAux
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Brownian chamber transition

Gaussian predictions for the ordered transition test in `prop:KMG`.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction NNReal

private theorem integrable_bounded_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (φ : ℝ →ᵇ ℝ) (a b : ℝ) : Integrable (fun z => φ (a + b * z)) μ := by
  -- Bounded continuity gives integrability against a probability measure.
  apply (integrable_const ‖φ‖).mono'
    (φ.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm _

/-- The standard-Gaussian prediction for a bounded continuous terminal test
is jointly continuous, including at the terminal time. This is the continuity
step for the stopped test `karlin_mcgregor_test`. -/
theorem continuous_brownian_terminal_prediction (T : ℝ) (φ : ℝ →ᵇ ℝ) :
    (∀ p : ℝ × ℝ, Integrable (fun z => φ (p.2 + Real.sqrt (T - p.1) * z)) (gaussianReal 0 1)) ∧
    Continuous (fun p : ℝ × ℝ => ∫ z, φ (p.2 + Real.sqrt (T - p.1) * z)
      ∂gaussianReal 0 1) := by
  refine ⟨fun p => integrable_bounded_affine _ φ p.2 _, ?_⟩
  -- A fixed standard Gaussian gives a common bound, even at zero variance.
  apply continuous_of_dominated (bound := fun _ => ‖φ‖)
  · intro p
    exact (φ.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm _
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun z => φ.continuous.comp
      (continuous_snd.add (((continuous_const.sub continuous_fst).sqrt).mul continuous_const))

/-- The prediction is uniformly bounded by the terminal test, as required by
`karlin_mcgregor_test`. -/
theorem bound_brownian_terminal_prediction (T u x : ℝ) (φ : ℝ →ᵇ ℝ) :
    Integrable (fun z => φ (x + Real.sqrt (T - u) * z)) (gaussianReal 0 1) ∧
    |∫ z, φ (x + Real.sqrt (T - u) * z) ∂gaussianReal 0 1| ≤ ‖φ‖ := by
  refine ⟨integrable_bounded_affine _ φ x _, ?_⟩
  -- Integrate the uniform bound against the probability measure.
  simpa only [Real.norm_eq_abs, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm
        (x + Real.sqrt (T - u) * z)))

/-- At the terminal time the Gaussian prediction equals the test, as required
by `karlin_mcgregor_test`. -/
theorem brownian_terminal_prediction_at_end (T x : ℝ) (φ : ℝ →ᵇ ℝ) :
    Integrable (fun z => φ (x + Real.sqrt (T - T) * z)) (gaussianReal 0 1) ∧
    (∫ z, φ (x + Real.sqrt (T - T) * z) ∂gaussianReal 0 1) = φ x := by
  refine ⟨integrable_bounded_affine _ φ x _, ?_⟩
  -- Zero elapsed time makes the integrand constant.
  simp only [sub_self, Real.sqrt_zero, zero_mul, add_zero, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- A signed integrable test of a past variable and an independent future
variable may be conditioned by integrating the future variable. This extends
`FeynmanKacRegularityAux.condExp_freeze_independent_nonneg` to signed tests. -/
theorem condExp_freeze_independent {Ω A E : Type*}
    {m mΩ : MeasurableSpace Ω} [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {U : Ω → A} {Z : Ω → E} (hU : Measurable[m] U) (hZ : Measurable Z)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) m P)
    (f : A × E → ℝ) (hf : Measurable f)
    (hint : Integrable (fun ω => f (U ω, Z ω)) P)
    (hsections : ∀ a, Integrable (fun z => f (a, z)) (P.map Z)) :
    P[fun ω => f (U ω, Z ω) | m] =ᵐ[P]
      fun ω => ∫ z, f (U ω, z) ∂P.map Z := by
  -- Split the test into its nonnegative positive and negative parts.
  let fp : A × E → ℝ := fun p => max (f p) 0
  let fn : A × E → ℝ := fun p => max (-f p) 0
  have hp : Integrable (fun ω => fp (U ω, Z ω)) P := hint.pos_part
  have hn : Integrable (fun ω => fn (U ω, Z ω)) P := hint.neg_part
  have hfp := FeynmanKacRegularityAux.condExp_freeze_independent_nonneg hm hU hZ hi fp
    (hf.max measurable_const) (fun _ => le_max_right _ _) hp
    (fun a => (hsections a).pos_part)
  have hfn := FeynmanKacRegularityAux.condExp_freeze_independent_nonneg hm hU hZ hi fn
    (hf.neg.max measurable_const) (fun _ => le_max_right _ _) hn
    (fun a => (hsections a).neg_part)
  -- Subtract the two conditional expectations and their section integrals.
  have heq : (fun ω => f (U ω, Z ω)) =
      (fun ω => fp (U ω, Z ω)) - (fun ω => fn (U ω, Z ω)) := by
    funext ω
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [heq]
  filter_upwards [condExp_sub hp hn m, hfp, hfn] with ω hs hpos hneg
  rw [hs, Pi.sub_apply, hpos, hneg, ← integral_sub
    (hsections (U ω)).pos_part (hsections (U ω)).neg_part]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => max_zero_sub_max_neg_zero_eq_self _

/-- The fixed-standard-Gaussian prediction has the Gaussian transition law,
including zero elapsed time. This identifies the prediction used in
`karlin_mcgregor_test` with the scalar Brownian increment law. -/
theorem brownian_terminal_prediction_eq_gaussian (v : ℝ≥0) (x : ℝ)
    (φ : ℝ →ᵇ ℝ) :
    Integrable (fun z => φ (x + Real.sqrt (v : ℝ) * z)) (gaussianReal 0 1) ∧
    Integrable φ (gaussianReal x v) ∧
    (∫ z, φ (x + Real.sqrt (v : ℝ) * z) ∂gaussianReal 0 1) =
      ∫ y, φ y ∂gaussianReal x v := by
  refine ⟨integrable_bounded_affine _ φ x _, φ.integrable _, ?_⟩
  -- Scaling a standard Gaussian gives variance v, also when v is zero.
  have hv : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    apply NNReal.eq
    exact Real.sq_sqrt v.val_nonneg
  have hscale : (gaussianReal 0 1).map (fun z => Real.sqrt (v : ℝ) * z) =
      gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) hv
  -- Translate the scaled law and transfer the bounded continuous integral.
  have hlaw : (gaussianReal 0 1).map (fun z => x + Real.sqrt (v : ℝ) * z) =
      gaussianReal x v := by
    change (gaussianReal 0 1).map
      ((fun y : ℝ => x + y) ∘ (fun z : ℝ => Real.sqrt (v : ℝ) * z)) = _
    rw [← Measure.map_map (show Measurable (fun y : ℝ => x + y) by fun_prop)
      (show Measurable (fun z : ℝ => Real.sqrt (v : ℝ) * z) by fun_prop), hscale,
      gaussianReal_map_const_add, zero_add]
  rw [← hlaw, integral_map (by fun_prop) φ.continuous.aestronglyMeasurable]

/-- For positive elapsed time, the prediction in `karlin_mcgregor_test` is
the integral against the Gaussian transition density. Integrability of the
density-weighted terminal test is included explicitly. -/
theorem brownian_terminal_prediction_eq_density (v : ℝ≥0) (hv : v ≠ 0)
    (x : ℝ) (φ : ℝ →ᵇ ℝ) :
    Integrable (fun z => φ (x + Real.sqrt (v : ℝ) * z)) (gaussianReal 0 1) ∧
    Integrable (fun y => gaussianPDFReal x v y * φ y) volume ∧
      (∫ z, φ (x + Real.sqrt (v : ℝ) * z) ∂gaussianReal 0 1) =
        ∫ y, gaussianPDFReal x v y * φ y := by
  -- The density is integrable and the terminal test is uniformly bounded.
  refine ⟨integrable_bounded_affine _ φ x _, (integrable_gaussianPDFReal x v).mul_bdd
    φ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => φ.norm_coe_le_norm y), ?_⟩
  -- Identify the affine Gaussian law, then use its density formula.
  rw [(brownian_terminal_prediction_eq_gaussian v x φ).2.2,
    integral_gaussianReal_eq_integral_smul hv]
  rfl

/-- For the actual continuous Brownian path law, conditioning a shifted
terminal test on all past evaluations integrates only the future increment.
This specializes `VectorFiltrationAux.scalar_indep_past` and
`VectorFiltrationAux.scalar_hasLaw_sub`. -/
theorem brownian_condExp_terminal_increment
    (P : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t w => w t) P)
    (s t : ℝ≥0) (hst : s ≤ t) (x : ℝ) (φ : ℝ →ᵇ ℝ) :
    (∀ w : C(ℝ≥0, ℝ), Integrable (fun z => φ (x + w s + z))
      (gaussianReal 0 (t - s))) ∧
    P[fun w => φ (x + w t) |
      MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => fun u : Set.Iic s => w u)
        inferInstance] =ᵐ[P]
      fun w => ∫ z, φ (x + w s + z) ∂gaussianReal 0 (t - s) := by
  refine ⟨fun w => ?_, ?_⟩
  · simpa only [one_mul] using integrable_bounded_affine (gaussianReal 0 (t - s)) φ (x + w s) 1
  let past := fun w : C(ℝ≥0, ℝ) => fun u : Set.Iic s => w u
  let Z := fun w : C(ℝ≥0, ℝ) => w t - w s
  have hpast : Measurable past := measurable_pi_iff.mpr fun u =>
    (continuous_eval_const u.val).measurable
  have hm : MeasurableSpace.comap past inferInstance ≤
      (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) := hpast.comap_le
  have hU : Measurable[MeasurableSpace.comap past inferInstance]
      (fun w : C(ℝ≥0, ℝ) => w s) :=
    (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s)).comp (comap_measurable past)
  have hZ : Measurable Z :=
    (continuous_eval_const t).measurable.sub (continuous_eval_const s).measurable
  -- Brownian increments are independent of the complete evaluation past.
  have hi : Indep (MeasurableSpace.comap Z inferInstance) (MeasurableSpace.comap past inferInstance)
    P :=
    VectorFiltrationAux.scalar_indep_past hB hst
  have hlaw : P.map Z = gaussianReal 0 (t - s) :=
    (VectorFiltrationAux.scalar_hasLaw_sub hB hst).map_eq
  let f : ℝ × ℝ → ℝ := fun p => φ (x + p.1 + p.2)
  have hf : Continuous f := φ.continuous.comp
    ((continuous_const.add continuous_fst).add continuous_snd)
  have hsections (a : ℝ) : Integrable (fun z => f (a, z)) (P.map Z) := by
    apply (integrable_const ‖φ‖).mono' (hf.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm _
  have hint : Integrable (fun w => f (w s, Z w)) P := by
    apply (integrable_const ‖φ‖).mono'
      (hf.measurable.comp ((continuous_eval_const s).measurable.prodMk hZ)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun w => φ.norm_coe_le_norm _
  -- Freeze the past position in the signed bounded test, retaining the shift.
  have hc := condExp_freeze_independent hm hU hZ hi f hf.measurable hint hsections
  have heq : (fun w => f (w s, Z w)) = (fun w => φ (x + w t)) := by
    funext w
    dsimp only [f, Z]
    congr 1
    ring
  rw [heq, hlaw] at hc
  exact hc

/-- Shift and restrict a continuous Brownian path to the compact time interval
used by `karlin_mcgregor_test`. -/
noncomputable def brownianChamberPath (T : ℝ≥0) (x : ℝ)
    (w : C(ℝ≥0, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun u => x + w ⟨u.val, u.property.1⟩,
    continuous_const.add (w.continuous.comp (by fun_prop))⟩

private theorem measurable_brownianChamberPath (T : ℝ≥0) (x : ℝ) :
    Measurable (brownianChamberPath T x) := by
  -- The measurable structure on continuous paths is generated by evaluations.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact measurable_const.add (ContinuousMap.measurable_eval (⟨u.val, u.property.1⟩ : ℝ≥0))

private theorem condExp_map_of_setIntegral {Ω S : Type*}
    (mS : MeasurableSpace S) (mΩ : MeasurableSpace Ω)
    [mΩ₀ : MeasurableSpace Ω] [mS₀ : MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : Ω → S) (hr : Measurable r)
    (hmS : mS ≤ mS₀) (hmΩ : mΩ ≤ mΩ₀)
    (hpast : MeasurableSpace.comap r mS ≤ mΩ)
    (f g : S → ℝ) (hf : Integrable f (P.map r))
    (hg : Integrable g (P.map r)) (hgm : Measurable[mS] g)
    (hce : P[fun w => f (r w) | mΩ] =ᵐ[P] fun w => g (r w)) :
    (P.map r)[f | mS] =ᵐ[P.map r] g := by
  -- Characterize the compact prediction by its integrals on past events.
  apply (ae_eq_condExp_of_forall_setIntegral_eq hmS hf
    (fun _ _ _ => hg.integrableOn) _ hgm.aestronglyMeasurable).symm
  intro A hA _
  have hpre : MeasurableSet[mΩ] (r ⁻¹' A) :=
    hpast _ ((@comap_measurable Ω S mS r) hA)
  -- Both integrals transport to the full law, where conditional expectation applies.
  rw [setIntegral_map (hmS _ hA) hg.aestronglyMeasurable hr.aemeasurable,
    setIntegral_map (hmS _ hA) hf.aestronglyMeasurable hr.aemeasurable]
  calc
    _ = ∫ w in r ⁻¹' A, P[fun w => f (r w) | mΩ] w ∂P :=
      integral_congr_ae (ae_restrict_of_ae hce.symm)
    _ = _ := setIntegral_condExp hmΩ (hf.comp_measurable hr) hpre

private abbrev chamberFullPast (s : ℝ≥0) : MeasurableSpace C(ℝ≥0, ℝ) :=
  MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => fun v : Set.Iic s => w v) inferInstance

/-- The compact shifted Brownian law has the Gaussian backward prediction
required by `karlin_mcgregor_test`. The conditional identity is derived from
`brownian_condExp_terminal_increment`, rather than assumed. -/
theorem brownianChamberPath_condExp
    (P : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t w => w t) P)
    (T : ℝ≥0) (x : ℝ) (u : Set.Icc (0 : ℝ) T) (φ : ℝ →ᵇ ℝ) :
    let Q := P.map (brownianChamberPath T x)
    (∀ X : C(Set.Icc (0 : ℝ) T, ℝ),
      Integrable (fun z => φ (X u + Real.sqrt ((T : ℝ) - u.val) * z))
        (gaussianReal 0 1)) ∧
    Q[fun X => φ (X ⟨T, T.val_nonneg, le_rfl⟩) |
      ⨆ v : {v : Set.Icc (0 : ℝ) T // v ≤ u},
        (borel ℝ).comap (fun X : C(Set.Icc (0 : ℝ) T, ℝ) => X v.val)] =ᵐ[Q]
      fun X => ∫ z, φ (X u + Real.sqrt ((T : ℝ) - u.val) * z) ∂gaussianReal 0 1 := by
  constructor
  · -- The bounded scalar test is integrable under the fixed Gaussian law.
    intro X
    apply (integrable_const ‖φ‖).mono'
      (φ.continuous.comp (continuous_const.add
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm _
  let r := brownianChamberPath T x
  let s : ℝ≥0 := ⟨u.val, u.property.1⟩
  have hsT : s ≤ T := u.property.2
  have hmp : chamberFullPast s ≤ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
    (show Measurable (fun w : C(ℝ≥0, ℝ) => fun v : Set.Iic s => w v) from
      measurable_pi_iff.mpr fun v => ContinuousMap.measurable_eval v.val).comap_le
  have hm : (⨆ v : {v : Set.Icc (0 : ℝ) T // v ≤ u},
      (borel ℝ).comap (fun X : C(Set.Icc (0 : ℝ) T, ℝ) => X v.val)) ≤
      (inferInstance : MeasurableSpace C(Set.Icc (0 : ℝ) T, ℝ)) :=
    iSup_le fun v => (ContinuousMap.measurable_eval v.val).comap_le
  have hpast : MeasurableSpace.comap r
      (⨆ v : {v : Set.Icc (0 : ℝ) T // v ≤ u},
        (borel ℝ).comap (fun X : C(Set.Icc (0 : ℝ) T, ℝ) => X v.val)) ≤ chamberFullPast s := by
    -- Each compact past evaluation is a translated full past evaluation.
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun v => ?_
    rw [MeasurableSpace.comap_comp]
    apply Measurable.comap_le
    exact measurable_const.add
      ((measurable_pi_apply (⟨⟨v.val.val, v.val.property.1⟩, v.property⟩ : Set.Iic s)).comp
        (comap_measurable (fun w : C(ℝ≥0, ℝ) => fun v : Set.Iic s => w v)))
  let g := fun X : C(Set.Icc (0 : ℝ) T, ℝ) =>
    ∫ z, φ (X u + Real.sqrt ((T : ℝ) - u.val) * z) ∂gaussianReal 0 1
  have hgm : @Measurable _ _ (⨆ v : {v : Set.Icc (0 : ℝ) T // v ≤ u},
      (borel ℝ).comap (fun X : C(Set.Icc (0 : ℝ) T, ℝ) => X v.val)) _ g := by
    have hev : @Measurable _ _ (⨆ v : {v : Set.Icc (0 : ℝ) T // v ≤ u},
        (borel ℝ).comap (fun X : C(Set.Icc (0 : ℝ) T, ℝ) => X v.val)) _
        (fun X : C(Set.Icc (0 : ℝ) T, ℝ) => X u) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le ⟨u, le_rfl⟩ le_rfl)
    exact ((continuous_brownian_terminal_prediction T φ).2.measurable.comp
      (measurable_const.prodMk hev))
  have hr := measurable_brownianChamberPath T x
  have hf : Integrable (fun X : C(Set.Icc (0 : ℝ) T, ℝ) =>
      φ (X ⟨T, T.val_nonneg, le_rfl⟩)) (P.map r) :=
    (φ.integrable ((P.map r).map
      (fun X : C(Set.Icc (0 : ℝ) T, ℝ) => X ⟨T, T.val_nonneg, le_rfl⟩))).comp_measurable
      (ContinuousMap.measurable_eval _)
  have hg : Integrable g (P.map r) := by
    apply (integrable_const ‖φ‖).mono' (hgm.mono hm le_rfl).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun X => by
      simpa only [Real.norm_eq_abs] using (bound_brownian_terminal_prediction T u.val (X u) φ).2
  apply condExp_map_of_setIntegral _ (chamberFullPast s) P r hr hm hmp hpast _ g hf hg hgm
  -- Compare the full increment prediction with the fixed-standard-Gaussian formula.
  have hc := (brownian_condExp_terminal_increment P hB s T hsT x φ).2
  refine hc.trans (Filter.Eventually.of_forall fun w => ?_)
  change (∫ z, φ (x + w s + z) ∂gaussianReal 0 (T - s)) = _
  have hshift : (∫ z, φ (x + w s + z) ∂gaussianReal 0 (T - s)) =
      ∫ y, φ y ∂gaussianReal (x + w s) (T - s) := by
    have hl : (gaussianReal 0 (T - s)).map (fun z => x + w s + z) =
        gaussianReal (x + w s) (T - s) := by
      simpa only [zero_add] using
        gaussianReal_map_const_add (μ := 0) (v := T - s) (x + w s)
    rw [← hl, integral_map (by fun_prop) φ.continuous.aestronglyMeasurable]
  rw [hshift, ← (brownian_terminal_prediction_eq_gaussian (T - s) (x + w s) φ).2.2, NNReal.coe_sub
    hsT]
  rfl

private theorem integral_test_mul_det {n : ℕ} (k φ : Fin n → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun y => k i y * φ j y) volume) :
    Integrable (fun w : Fin n → ℝ =>
      (∏ i, φ i (w i)) * Matrix.det (fun i j => k i (w j))) volume ∧
    (∫ w : Fin n → ℝ, (∏ i, φ i (w i)) *
      Matrix.det (fun i j => k i (w j))) =
      Matrix.det (fun i j => ∫ y, k i y * φ j y) := by
  classical
  -- Expand the determinant so that each summand factors coordinate by coordinate.
  have hexpand (w : Fin n → ℝ) :
      (∏ i, φ i (w i)) * Matrix.det (fun i j => k i (w j)) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∏ i, k (σ i) (w i) * φ i (w i) := by
    change (∏ i, φ i (w i)) * (Matrix.of fun i j => k i (w j)).det = _
    rw [Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.of_apply]
    ring
  have hi (σ : Equiv.Perm (Fin n)) : Integrable
      (fun w : Fin n → ℝ => (Equiv.Perm.sign σ : ℝ) *
        ∏ i, k (σ i) (w i) * φ i (w i)) volume :=
    (Integrable.fintype_prod (fun i => h (σ i) i)).const_mul _
  constructor
  · simp_rw [hexpand]
    exact integrable_finsetSum _ fun σ _ => hi σ
  · -- Fubini identifies each product integral; recombine by the same expansion.
    simp_rw [hexpand]
    change _ = (Matrix.of fun i j => ∫ y, k i y * φ j y).det
    rw [integral_finsetSum _ (fun σ _ => hi σ), Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul]
    simp only [Matrix.of_apply]
    exact congrArg (fun a : ℝ => (Equiv.Perm.sign σ : ℝ) * a)
      (integral_fintype_prod_volume_eq_prod (fun i y => k (σ i) y * φ i y))

/-- The finite-dimensional killed Brownian transition formula obtained from
`karlin_mcgregor_test` and `measure_ordered_product_eq_integral_det`.
The product of shifted compact Brownian laws is restricted to strict order
through the terminal time before its terminal vector is pushed forward.
The formula uses the ascending chamber and also covers zero coordinates. -/
theorem brownian_chamber_killed_transition {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    let Q := fun i => (W i).toMeasure.map (brownianChamberPath T (x i))
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
      ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}
    let N := ((Measure.pi Q).restrict A).map
      (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)
    ∀ B : Fin n → Set ℝ, MeasurableSet (Set.univ.pi B) →
      (∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a < b) →
      IntegrableOn (fun y : Fin n → ℝ =>
        Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) (Set.univ.pi B) volume ∧
      (N (Set.univ.pi B)).toReal = ∫ y in Set.univ.pi B,
        Matrix.det (fun i j => gaussianPDFReal (x i) T (y j)) := by
  classical
  let Q := fun i => (W i).map (brownianChamberPath T (x i))
  let ν := Measure.pi (fun i => (Q i).toMeasure)
  let A := {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
    ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}
  let e := fun X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
    fun i => X i ⟨T, T.val_nonneg, le_rfl⟩
  let N := (ν.restrict A).map e
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hTreal : (0 : ℝ) < T := hT
  have hpin (i : Fin n) : ∀ᵐ X ∂(Q i).toMeasure,
      X (⟨0, le_rfl, hTreal.le⟩ : Set.Icc (0 : ℝ) T) = x i := by
    -- Shifting the Brownian zero pin gives the deterministic initial vector.
    apply (ae_map_iff (measurable_brownianChamberPath T (x i)).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).mpr
    filter_upwards [(hW i).eval_zero_ae_eq_zero] with w hw
    change x i + w 0 = x i
    rw [hw, add_zero]
  change ∀ B : Fin n → Set ℝ, _
  apply measure_ordered_product_eq_integral_det N
    (fun i => gaussianPDFReal (x i) T) (fun i => integrable_gaussianPDFReal (x i) T)
  intro φ hφ horder
  let ψ : Fin n → ℝ →ᵇ ℝ := fun i =>
    ofCompactSupport (φ i) (hφ i).1 (hφ i).2
  let g := fun j (u : Set.Icc (0 : ℝ) T) y =>
    ∫ z, ψ j (y + Real.sqrt ((T : ℝ) - u.val) * z) ∂gaussianReal 0 1
  have hψ (i : Fin n) (y : ℝ) : ψ i y = φ i y := rfl
  -- Apply the stopped ordered test with the proved compact Brownian predictions.
  have htest := karlin_mcgregor_test hTreal Q x hx hpin φ
    (fun i j hij a ha b hb => horder i j hij a
      (subset_closure ha) b (subset_closure hb)) g
    (fun j => (continuous_brownian_terminal_prediction T (ψ j)).2.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
    (fun j => ⟨‖ψ j‖, fun u y => (bound_brownian_terminal_prediction T u.val y (ψ j)).2⟩)
    (fun j y => (brownian_terminal_prediction_at_end T y (ψ j)).2)
    (fun i j u =>
      (brownianChamberPath_condExp (W i).toMeasure (hW i) T (x i) u (ψ j)).2)
  have hfcont : Continuous (fun y : Fin n → ℝ => ∏ i, φ i (y i)) := by
    exact continuous_finsetProd _ fun i _ => (hφ i).1.comp (continuous_apply i)
  have hfi : Integrable (fun y : Fin n → ℝ => ∏ i, φ i (y i)) N := by
    -- The compactly supported scalar tests give a bounded product on the finite killed law.
    let f : (Fin n → ℝ) →ᵇ ℝ := ∏ i, (ψ i).compContinuous
      ⟨fun y => y i, continuous_apply i⟩
    apply (f.integrable N).congr
    exact Filter.Eventually.of_forall fun y => by
      simp only [f, FunLike.coe_prod, Finset.prod_apply,
        BoundedContinuousFunction.compContinuous_apply, hψ]
      rfl
  have hdet := integral_test_mul_det (fun i => gaussianPDFReal (x i) T) φ
    (fun i j => by
      simpa only [hψ] using
        (brownian_terminal_prediction_eq_density T (ne_of_gt hT) (x i) (ψ j)).2.1)
  refine ⟨hfi, hdet.1, ?_⟩
  -- Transport the killed terminal test back to the ordered path event.
  calc
    (∫ y, ∏ i, φ i (y i) ∂N) =
        ∫ X, A.indicator (fun X => ∏ i, φ i (e X i)) X ∂ν := by
      rw [integral_map he.aemeasurable hfcont.aestronglyMeasurable,
        integral_indicator hA]
    _ = Matrix.det (fun i j => g j ⟨0, le_rfl, hTreal.le⟩ (x i)) := htest.2.2
    _ = Matrix.det (fun i j => ∫ y, gaussianPDFReal (x i) T y * φ j y) := by
      congr 1
      funext i j
      simpa only [g, sub_zero, hψ] using
        (brownian_terminal_prediction_eq_density T (ne_of_gt hT) (x i) (ψ j)).2.2
    _ = _ := hdet.2.symm

end PathLaws
