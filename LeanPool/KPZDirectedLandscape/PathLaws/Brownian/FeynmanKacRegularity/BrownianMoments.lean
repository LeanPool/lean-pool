/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.ContinuousPaths
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Probability.GaussianAbsoluteMoments

/-!
# Gaussian endpoint and Brownian prefix exponential moments

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Cache the nested derivative norm structure used in the Brownian moment bounds. -/
noncomputable local instance brownianMomentsSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A scalar Gaussian has every exponential absolute moment, the endpoint
domination used in [BI-4.5]. -/
theorem integrable_exp_mul_abs_gaussian (v : ℝ≥0) (b : ℝ) :
    Integrable (fun z : ℝ => Real.exp (b * |z|)) (gaussianReal 0 v) := by
  exact (GaussianAnalysis.integral_exp_mul_abs_gaussianReal_le v b).1

/-- Finitely many Gaussian coordinates have every exponential absolute-sum
moment, without an independence assumption; this is the finite-coordinate
domination argument in [BI-4.5]. -/
theorem integrable_exp_sum_abs {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (v : ι → ℝ≥0)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (v i)) P) (b : ℝ) :
    Integrable (fun ω => Real.exp (b * ∑ i, |Z i ω|)) P := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
      using integrable_const (1 : ℝ)
  -- The same finite Jensen bound used for Brownian maximum moments suffices.
  have hi (i : ι) : Integrable
      (fun ω => Real.exp (((Fintype.card ι : ℝ) * b) * |Z i ω|)) P :=
    (hZ i).integrable_comp (integrable_exp_mul_abs_gaussian (v i) _)
  have hm : AEStronglyMeasurable (fun ω => Real.exp (b * ∑ i, |Z i ω|)) P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ => (hZ i).aemeasurable.norm).const_mul b).exp
      |>.aestronglyMeasurable
  refine ((integrable_finsetSum Finset.univ fun i _ => hi i).const_mul
    (Fintype.card ι : ℝ)⁻¹).mono' hm (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Finset.mul_sum]
  simpa only [mul_assoc] using exp_sum_le_average (fun i => b * |Z i ω|)

/-- Pull back a specified filtration along a measurable map, for the finite-horizon law comparison
in [BI-4.5]. -/
def pullFiltration {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    (F : Filtration ℝ≥0 mΩ) (f : Ω' → Ω) (hf : Measurable f) : Filtration ℝ≥0 mΩ' :=
  ⟨fun t => (F t).comap f, fun _ _ h => MeasurableSpace.comap_mono (F.mono h),
    fun t => (MeasurableSpace.comap_mono (F.le t)).trans hf.comap_le⟩

/-- A measure-preserving pullback preserves Brownian motion and its specified past independence;
[BI-4.5]. -/
theorem brownian_comp {Ω Ω' ι : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    [Fintype ι] [DecidableEq ι] {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn F a T B P) {Q : Measure Ω'} {f : Ω' → Ω}
    (hf : MeasurePreserving f Q P) :
    IsBrownianVectorOn (pullFiltration F f hf.measurable) a T (fun u ω => B u (f ω)) Q := by
  let := hB.probability
  refine ⟨hf.hasLaw.isProbabilityMeasure, hB.posSemidef,
    hf.quasiMeasurePreserving.ae hB.zero, ?_, hf.quasiMeasurePreserving.ae hB.continuous, ?_, ?_⟩
  · intro u
    exact (hB.adapted u).comp (comap_measurable f)
  · intro s t hst
    exact (hB.hasLaw_sub s t hst).comp hf.hasLaw
  · intro s t hst
    have hm : Measurable (fun ω => B t ω - B s ω) :=
      ((hB.adapted t).mono (F.le t.val) le_rfl).sub ((hB.adapted s).mono (F.le s.val) le_rfl)
    have hi := OccupationExponential.indep_comap_measurePreserving hm.comap_le (F.le s.val) hf
      (hB.indep_past s t hst)
    rw [MeasurableSpace.comap_comp] at hi
    exact hi

/-- Standard Brownian vectors on a finite horizon have the same continuous-prefix law, as used in
[BI-4.5]. -/
theorem prefix_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Measure (ι → C(ℝ≥0, ℝ))}
    {F G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hX : IsBrownianVectorOn F 1 T (fun u w => brownianVectorEval u.val w) P)
    (hY : IsBrownianVectorOn G 1 T (fun u w => brownianVectorEval u.val w) Q) :
    IdentDistrib (FeynmanKacRegularityAux.vectorPathOn (ι := ι) T)
      (FeynmanKacRegularityAux.vectorPathOn T) P Q := by
  let := hX.probability
  let := hY.probability
  -- Compare the two Brownian processes on their product probability space.
  let R := P.prod Q
  have hx := brownian_comp hX (measurePreserving_fst (μ := P) (ν := Q))
  have hy := brownian_comp hY (measurePreserving_snd (μ := P) (ν := Q))
  let FX : Filtration (Iic T) (inferInstance : MeasurableSpace ((ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ))))
    :=
    ⟨fun u => pullFiltration F Prod.fst measurable_fst u.val,
      fun _ _ h => (pullFiltration F Prod.fst measurable_fst).mono h,
      fun u => (pullFiltration F Prod.fst measurable_fst).le u.val⟩
  let GY : Filtration (Iic T) (inferInstance : MeasurableSpace ((ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ))))
    :=
    ⟨fun u => pullFiltration G Prod.snd measurable_snd u.val,
      fun _ _ h => (pullFiltration G Prod.snd measurable_snd).mono h,
      fun u => (pullFiltration G Prod.snd measurable_snd).le u.val⟩
  have hraw : IdentDistrib (fun ω (u : Iic T) => brownianVectorEval u.val ω.1)
      (fun ω (u : Iic T) => brownianVectorEval u.val ω.2) R R := by
    apply (identDistrib_iff_forall_finset_identDistrib
      (Measurable.of_eval fun u => (hx.adapted u).mono ((pullFiltration F Prod.fst
        measurable_fst).le _) le_rfl).aemeasurable
      (Measurable.of_eval fun u => (hy.adapted u).mono ((pullFiltration G Prod.snd
        measurable_snd).le _) le_rfl).aemeasurable).mpr
    intro I
    exact ProductStrongMarkovAux.identDistrib_finite R FX GY _ _ hx.adapted hy.adapted hx.zero
      hy.zero
      hx.indep_past hy.indep_past
      (fun s t hst => (hx.hasLaw_sub s t hst).identDistrib (hy.hasLaw_sub s t hst)) I
  -- Lift the finite-dimensional law equality to continuous-path law equality.
  have hm := FeynmanKacRegularityAux.measurable_vectorPathOn (ι := ι) T
  have hid := FeynmanKacRegularityAux.identDistrib_continuous_path
    (fun ω : (ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ)) => FeynmanKacRegularityAux.vectorPathOn T ω.1)
    (fun ω : (ι → C(ℝ≥0, ℝ)) × (ι → C(ℝ≥0, ℝ)) => FeynmanKacRegularityAux.vectorPathOn T ω.2)
    (hm.comp measurable_fst) (hm.comp measurable_snd) hraw
  refine ⟨hm.aemeasurable, hm.aemeasurable, ?_⟩
  have hfst := (show HasLaw (FeynmanKacRegularityAux.vectorPathOn (ι := ι) T)
    (P.map (FeynmanKacRegularityAux.vectorPathOn T)) P from ⟨hm.aemeasurable, rfl⟩).comp
      (measurePreserving_fst (μ := P) (ν := Q)).hasLaw
  have hsnd := (show HasLaw (FeynmanKacRegularityAux.vectorPathOn (ι := ι) T)
    (Q.map (FeynmanKacRegularityAux.vectorPathOn T)) Q from ⟨hm.aemeasurable, rfl⟩).comp
      (measurePreserving_snd (μ := P) (ν := Q)).hasLaw
  exact hfst.map_eq.symm.trans (hid.map_eq.trans hsnd.map_eq)

/-- The finite Brownian continuous-prefix norm has every nonnegative linear exponential moment, by
the accepted maximum estimate; [BI-4.5]. -/
theorem exp_prefix_norm_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (hB : IsBrownianVectorOn F 1 T (fun u w => brownianVectorEval u.val w) P)
    (b : ℝ) (hb : 0 ≤ b) :
    Integrable (fun w : ι → C(ℝ≥0, ℝ) => Real.exp (b * ‖FeynmanKacRegularityAux.vectorPathOn (ι
      := ι) T w‖)) P := by
  classical
  -- Transfer the finite-prefix law from a canonical Brownian vector.
  obtain ⟨W, hW, _⟩ := existsUnique_isBrownianReal_eval
  let Q := Measure.pi (fun _ : ι => W.toMeasure)
  have hpi := isBrownianVectorOn_pi_provider (fun _ : ι => W) (fun _ => hW) T
  have hl := prefix_law hB hpi
  have hscalar (i : ι) : IsBrownianReal (fun u w => w i u) Q := by
    refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall fun w => (w i).continuous⟩
    exact (hW.hasLaw I).comp (measurePreserving_eval (fun _ : ι => W.toMeasure) i).hasLaw
  have hn (w : ι → C(ℝ≥0, ℝ)) : ‖FeynmanKacRegularityAux.vectorPathOn T w‖ ≤
      pathL1Max T (fun _ => 0) w := by
    have h0 : 0 ≤ pathL1Max T (fun _ => 0) w :=
      (Finset.sum_nonneg (fun i _ => abs_nonneg (w i 0))).trans (by
        simpa only [zero_add] using
          (pathL1Max_le_iff_provider T (fun _ => 0) w _).1 le_rfl 0 T.val_nonneg)
    apply (ContinuousMap.norm_le _ h0).mpr
    intro u
    have he : brownianVectorEval u.val w = ∑ i, EuclideanSpace.single i (w i u.val) := by
      ext i
      simp [brownianVectorEval, EuclideanSpace.single]
    calc
      _ = ‖brownianVectorEval u.val w‖ := rfl
      _ ≤ ∑ i, |w i u.val| := by
        rw [he]
        exact (norm_sum_le _ _).trans_eq (by simp only [PiLp.norm_single, Real.norm_eq_abs])
      _ ≤ _ := by
        simpa only [zero_add] using
          (pathL1Max_le_iff_provider T (fun _ => 0) w _).1 le_rfl u.val u.property
  -- The accepted maximum estimate dominates the continuous-prefix norm.
  have hm : Measurable (fun w : ι → C(ℝ≥0, ℝ) =>
      Real.exp (b * ‖FeynmanKacRegularityAux.vectorPathOn T w‖)) :=
    ((FeynmanKacRegularityAux.measurable_vectorPathOn (ι := ι) T).norm.const_mul b).exp
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hi := (brownian_exp_l1_max_moment_provider Q (fun i w => w i) hscalar T b (fun _ => 0)).1
  have hi' : Integrable (fun w : ι → C(ℝ≥0, ℝ) => Real.exp (b *
    ‖FeynmanKacRegularityAux.vectorPathOn (ι := ι) T w‖)) Q :=
    hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hn w) hb))
  exact (hl.comp (show Measurable (fun z : C(Iic T, EuclideanSpace ℝ ι) => Real.exp (b * ‖z‖))
    from (measurable_norm.const_mul b).exp)).symm.integrable_snd hi'

end PathLaws.FeynmanKacRegularityAux
