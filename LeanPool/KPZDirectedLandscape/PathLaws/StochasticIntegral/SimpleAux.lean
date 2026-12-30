/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.ElementaryIntegralDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementaryBrownianSum
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementaryProcess
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementary
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.TimeProbabilityMeasure

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.PredictableApproximation
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltration

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Sequences

/-!
# Elementary Brownian integrals

General constructions used in [BI-3.4a] and [BI-4.5]. Elementary integrands
are finite sums of left-measurable square-integrable coefficients on
deterministic intervals `(s,t]`. Intervals may overlap: refinement to a
common partition gives the usual step representation. Integrands are zero
at time zero and beyond their horizon; those values do not affect `L²`.

The closed elementary domain uses ordinary time-probability `L²`, rather
than a covariance seminorm, so it also applies to singular Brownian
covariance matrices. The integral extension belongs to group P12.
This module supplies elementary-process providers.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-! ### Elementary integrands and literal sums -/

variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}

/-! ### The closed elementary domain -/

/-- Elementary processes are predictable in Mathlib's predictable
sigma-algebra for the specified filtration; see [BI-3.4a] and [BI-4.5]. -/
theorem PredictableElementary.isStronglyPredictable_provider
    (H : PredictableElementary ℱ T P) :
    IsStronglyPredictable ℱ H.process := by
  classical
  -- Each left-measurable cell is predictable, and finite sums preserve measurability.
  apply Measurable.stronglyMeasurable
  change Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω =>
    ∑ k, if (H.left k).val < z.1 ∧ z.1 ≤ (H.right k).val then H.coeff k z.2 else 0)
  exact Finset.measurable_sum _ fun k _ =>
    predictable_cell_measurable _ _ _ (H.measurable_coeff k)

/-- Elementary processes are in ordinary time-probability `L²`.
This provides the input classes used in [BI-3.4a] and [BI-4.5]. -/
theorem PredictableElementary.memLp_process_provider
    [IsProbabilityMeasure P] (H : PredictableElementary ℱ T P) :
    MemLp (fun z => H.process z.1 z.2) 2 (timeProbabilityMeasure T P) := by
  classical
  -- The time measure is finite; each coefficient lifts to the product L² space.
  let μ := Measure.map Real.toNNReal
    (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))
  change MemLp (fun z : ℝ≥0 × Ω => ∑ k,
    if (H.left k).val < z.1 ∧ z.1 ≤ (H.right k).val then H.coeff k z.2 else 0)
    2 (μ.prod P)
  apply memLp_finsetSum
  intro k _
  have hc := (H.memLp_coeff k).comp_snd μ
  -- Restricting to a deterministic interval preserves L².
  have hioc : MeasurableSet (Prod.fst ⁻¹' Ioc (H.left k).val (H.right k).val : Set (ℝ≥0 × Ω)) :=
    measurableSet_Ioc.preimage measurable_fst
  convert hc.indicator hioc.nullMeasurableSet using 1
  ext z
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Ioc]

variable {a : Matrix ι ι ℝ}
variable {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}

/-- Each elementary Brownian sum is measurable at its endpoint in the
specified filtration, as required in [BI-3.4a] and [BI-4.5]. -/
theorem PredictableElementary.measurable_brownianSum_provider
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) (u : Set.Iic T) :
    Measurable[ℱ u.val] (H.brownianSum B i u) := by
  classical
  -- Intervals starting after the endpoint have identically zero increments.
  apply Finset.measurable_sum
  intro k _
  by_cases hku : H.left k ≤ u
  · -- All remaining coefficients and clipped endpoints are observed by time u.
    have hc := (H.measurable_coeff k).mono (ℱ.mono hku) le_rfl
    have hr := (hB.adapted (min (H.right k) u)).mono
      (ℱ.mono (min_le_right _ _)) le_rfl
    have hl := (hB.adapted (min (H.left k) u)).mono
      (ℱ.mono (min_le_right _ _)) le_rfl
    exact hc.mul ((EuclideanSpace.proj i).measurable.comp hr |>.sub
      ((EuclideanSpace.proj i).measurable.comp hl))
  · have hul : u ≤ H.left k := le_of_not_ge hku
    have hur : u ≤ H.right k := hul.trans (H.left_le_right k)
    simpa only [min_eq_right hul, min_eq_right hur, sub_self, mul_zero] using
      (measurable_const : Measurable[ℱ u.val] (fun _ : Ω => (0 : ℝ)))

private theorem memLp_mul_of_indep {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : IndepFun X Y P) :
    MemLp (fun ω => X ω * Y ω) 2 P := by
  have hs := (hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    hX.integrable_sq hY.integrable_sq
  apply (memLp_two_iff_integrable_sq
    (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)).mpr
  simpa only [mul_pow, Pi.mul_def, Function.comp_def, id_eq] using hs

/-- A left-measurable L² coefficient times a future Brownian increment is in L²; [BI-3.4a]. -/
theorem memLp_weighted_increment
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s t : Set.Iic T) (hst : s ≤ t) (i : ι)
    (ξ : Ω → ℝ) (hm : Measurable[ℱ s.val] ξ) (hξ : MemLp ξ 2 P) :
    MemLp (fun ω => ξ ω * (B t ω i - B s ω i)) 2 P := by
  -- Gaussian increments have second moments, independently of the left coefficient.
  have hi : IndepFun ξ (fun ω => B t ω - B s ω) P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (hB.indep_past s t hst).symm hm.comap_le)
  have hi' := hi.comp measurable_id (EuclideanSpace.proj i).measurable
  have hv := (hB.hasLaw_sub s t hst).memLp
    (IsGaussian.memLp_two_id (μ := multivariateGaussian 0
      (((t.val : ℝ) - (s.val : ℝ)) • a)))
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hv
  exact memLp_mul_of_indep hξ hc hi'

/-- Elementary Brownian sums are square integrable, even for unbounded
`L²` coefficients; see [BI-3.4a] and [BI-4.5]. -/
theorem PredictableElementary.memLp_brownianSum_provider
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) (u : Set.Iic T) :
    MemLp (H.brownianSum B i u) 2 P := by
  have : IsProbabilityMeasure P := hB.probability
  classical
  apply memLp_finsetSum
  intro k _
  by_cases hku : H.left k ≤ u
  · have hkr : H.left k ≤ min (H.right k) u :=
      le_min (H.left_le_right k) hku
    simpa only [min_eq_left hku] using
      memLp_weighted_increment hB (H.left k) (min (H.right k) u)
        hkr i (H.coeff k) (H.measurable_coeff k) (H.memLp_coeff k)
  · have hul : u ≤ H.left k := le_of_not_ge hku
    have hur : u ≤ H.right k := hul.trans (H.left_le_right k)
    simpa only [min_eq_right hul, min_eq_right hur, sub_self, mul_zero, Pi.zero_apply] using
      (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)

/-- A left-measurable L² coefficient centers a future Brownian increment; [BI-3.4a]. -/
theorem integral_weighted_increment
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s t : Set.Iic T) (hst : s ≤ t) (i : ι)
    (ξ : Ω → ℝ) (hm : Measurable[ℱ s.val] ξ) (hξ : MemLp ξ 2 P) :
    (∫ ω, ξ ω * (B t ω i - B s ω i) ∂P) = 0 := by
  have hi : IndepFun ξ (fun ω => B t ω - B s ω) P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (hB.indep_past s t hst).symm hm.comap_le)
  have hi' := hi.comp measurable_id (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hv := (hB.hasLaw_sub s t hst).memLp
    (IsGaussian.memLp_two_id (μ := multivariateGaussian 0
      (((t.val : ℝ) - (s.val : ℝ)) • a)))
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hv
  -- Centering of the Gaussian increment survives every coordinate projection.
  have hz : (∫ ω, B t ω i - B s ω i ∂P) = 0 := by
    have : IsProbabilityMeasure P := hB.probability
    calc
      _ = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, B t ω - B s ω ∂P) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          (hv.integrable one_le_two)
      _ = 0 := by rw [(hB.hasLaw_sub s t hst).integral_eq,
                     integral_id_multivariateGaussian]; rfl
  have hf := hi'.integral_mul_eq_mul_integral
    hξ.aestronglyMeasurable hc.aestronglyMeasurable
  change (∫ ω, ξ ω * (B t ω i - B s ω i) ∂P) =
    (∫ ω, ξ ω ∂P) * (∫ ω, B t ω i - B s ω i ∂P) at hf
  rw [hf, hz, mul_zero]

/-- Every elementary Brownian sum has mean zero; see [BI-3.4a] and
[BI-4.5]. Integrability is part of the assertion. -/
theorem PredictableElementary.integral_brownianSum_provider
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) (u : Set.Iic T) :
    Integrable (H.brownianSum B i u) P ∧
      (∫ ω, H.brownianSum B i u ω ∂P) = 0 := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  refine ⟨(H.memLp_brownianSum_provider hB i u).integrable one_le_two, ?_⟩
  have hcell (k : Fin H.count) : Integrable (fun ω =>
      H.coeff k ω * (B (min (H.right k) u) ω i - B (min (H.left k) u) ω i)) P := by
    by_cases hku : H.left k ≤ u
    · simpa only [min_eq_left hku] using
        (memLp_weighted_increment hB (H.left k) (min (H.right k) u)
          (le_min (H.left_le_right k) hku) i (H.coeff k)
          (H.measurable_coeff k) (H.memLp_coeff k)).integrable one_le_two
    · have hul : u ≤ H.left k := le_of_not_ge hku
      have hur : u ≤ H.right k := hul.trans (H.left_le_right k)
      simpa only [min_eq_right hul, min_eq_right hur, sub_self, mul_zero] using
        (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) P)
  -- Independence centers every summand; finite summation preserves the mean.
  change (∫ ω, ∑ k, H.coeff k ω *
    (B (min (H.right k) u) ω i - B (min (H.left k) u) ω i) ∂P) = 0
  rw [integral_finsetSum _ (fun k _ => hcell k)]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hku : H.left k ≤ u
  · simpa only [min_eq_left hku] using
      integral_weighted_increment hB (H.left k) (min (H.right k) u)
        (le_min (H.left_le_right k) hku) i (H.coeff k)
        (H.measurable_coeff k) (H.memLp_coeff k)
  · have hul : u ≤ H.left k := le_of_not_ge hku
    have hur : u ≤ H.right k := hul.trans (H.left_le_right k)
    simp only [min_eq_right hul, min_eq_right hur, sub_self, mul_zero, integral_zero]

/-- Weighted future increments have conditional mean zero in every earlier past; [BI-3.4a]. -/
theorem condExp_weighted_increment_zero
    (hB : IsBrownianVectorOn ℱ a T B P)
    (q s t : Set.Iic T) (hqs : q ≤ s) (hst : s ≤ t) (i : ι)
    (ξ : Ω → ℝ) (hm : Measurable[ℱ s.val] ξ) (hξ : MemLp ξ 2 P) :
    P[(fun ω => ξ ω * (B t ω i - B s ω i)) | ℱ q.val] =ᵐ[P] 0 := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  -- Test against past events and absorb their indicators into the coefficient.
  apply (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le q.val)
    ((memLp_weighted_increment hB s t hst i ξ hm hξ).integrable one_le_two)
    (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  intro A hA _
  have hAs := ℱ.mono hqs A hA
  have hz := integral_weighted_increment hB s t hst i (A.indicator ξ)
    (hm.indicator hAs) (hξ.indicator (ℱ.le s.val A hAs).nullMeasurableSet)
  simp only [Pi.zero_apply, integral_zero]
  symm
  rw [← integral_indicator (ℱ.le q.val A hA)]
  convert hz using 1
  congr 1
  ext ω
  by_cases hω : ω ∈ A <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem,
    hω, not_false_eq_true, zero_mul]

private theorem condExp_clipped_cell
    (hB : IsBrownianVectorOn ℱ a T B P)
    (l r s t : Set.Iic T) (hlr : l ≤ r) (hst : s ≤ t) (i : ι)
    (ξ : Ω → ℝ) (hm : Measurable[ℱ l.val] ξ) (hξ : MemLp ξ 2 P) :
    P[(fun ω => ξ ω * (B (min r t) ω i - B (min l t) ω i)) | ℱ s.val] =ᵐ[P]
      fun ω => ξ ω * (B (min r s) ω i - B (min l s) ω i) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  by_cases hrs : r ≤ s
  · -- A cell already completed by s is measurable in the past.
    have hls := hlr.trans hrs
    simp only [min_eq_left hrs, min_eq_left hls,
      min_eq_left (hrs.trans hst), min_eq_left (hls.trans hst)]
    apply Filter.EventuallyEq.of_eq
    apply condExp_of_stronglyMeasurable (ℱ.le s.val)
    · exact ((hm.mono (ℱ.mono hls) le_rfl).mul
        (((EuclideanSpace.proj i).measurable.comp
          ((hB.adapted r).mono (ℱ.mono hrs) le_rfl)).sub
          ((EuclideanSpace.proj i).measurable.comp
            ((hB.adapted l).mono (ℱ.mono hls) le_rfl)))).stronglyMeasurable
    · exact (memLp_weighted_increment hB l r hlr i ξ hm hξ).integrable one_le_two
  · have hsr : s ≤ r := le_of_not_ge hrs
    by_cases hls : l ≤ s
    · -- Split an active cell into its past portion and a centered future increment.
      have hlt := hls.trans hst
      have hsm : s ≤ min r t := le_min hsr hst
      have hms := hm.mono (ℱ.mono hls) le_rfl
      have hp := memLp_weighted_increment hB l s hls i ξ hm hξ
      have hf := memLp_weighted_increment hB s (min r t) hsm i ξ hms hξ
      have heq : (fun ω => ξ ω * (B (min r t) ω i - B (min l t) ω i)) =
          (fun ω => ξ ω * (B s ω i - B l ω i)) +
          (fun ω => ξ ω * (B (min r t) ω i - B s ω i)) := by
        ext ω
        simp only [min_eq_left hlt, Pi.add_apply]
        ring
      rw [heq]
      have hzero := condExp_weighted_increment_zero hB s s (min r t)
        le_rfl hsm i ξ hms hξ
      have hpast : P[(fun ω => ξ ω * (B s ω i - B l ω i)) | ℱ s.val] =
          (fun ω => ξ ω * (B s ω i - B l ω i)) := by
        apply condExp_of_stronglyMeasurable (ℱ.le s.val)
        · exact (hms.mul (((EuclideanSpace.proj i).measurable.comp (hB.adapted s)).sub
            ((EuclideanSpace.proj i).measurable.comp
              ((hB.adapted l).mono (ℱ.mono hls) le_rfl)))).stronglyMeasurable
        · exact hp.integrable one_le_two
      have hh := condExp_add (hp.integrable one_le_two) (hf.integrable one_le_two) (ℱ s.val)
      rw [hpast] at hh
      filter_upwards [hh, hzero] with ω hω hz
      simpa only [Pi.add_apply, Pi.zero_apply, hz, add_zero,
        min_eq_right hsr, min_eq_left hls] using hω
    · -- A cell starting after s has conditional mean zero by independence.
      have hsl : s ≤ l := le_of_not_ge hls
      by_cases hlt : l ≤ t
      · have hz := condExp_weighted_increment_zero hB s l (min r t)
          hsl (le_min hlr hlt) i ξ hm hξ
        simpa only [min_eq_left hlt, min_eq_right hsr,
          min_eq_right hsl, sub_self, mul_zero, Pi.zero_def] using hz
      · have htl : t ≤ l := le_of_not_ge hlt
        have htr := htl.trans hlr
        simp only [min_eq_right htl, min_eq_right htr, min_eq_right hsr,
          min_eq_right hsl, sub_self, mul_zero]
        simpa only [Pi.zero_def] using
          (Filter.EventuallyEq.of_eq (condExp_zero (μ := P) (m := ℱ s.val)))

/-- Conditioning an elementary Brownian sum on an earlier past gives
the earlier sum. This is the elementary martingale identity used in
[BI-3.4a] and [BI-4.5]. -/
theorem PredictableElementary.condExp_brownianSum_provider
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) (s t : Set.Iic T) (hst : s ≤ t) :
    Integrable (H.brownianSum B i t) P ∧
      P[H.brownianSum B i t | ℱ s.val] =ᵐ[P] H.brownianSum B i s := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  refine ⟨(H.memLp_brownianSum_provider hB i t).integrable one_le_two, ?_⟩
  -- Apply the cell identity and sum the finitely many conditional expectations.
  have hc (k : Fin H.count) := condExp_clipped_cell hB (H.left k) (H.right k)
    s t (H.left_le_right k) hst i (H.coeff k) (H.measurable_coeff k) (H.memLp_coeff k)
  have hi (k : Fin H.count) : Integrable (fun ω => H.coeff k ω *
      (B (min (H.right k) t) ω i - B (min (H.left k) t) ω i)) P := by
    by_cases hkt : H.left k ≤ t
    · simpa only [min_eq_left hkt] using
        (memLp_weighted_increment hB (H.left k) (min (H.right k) t)
          (le_min (H.left_le_right k) hkt) i (H.coeff k)
          (H.measurable_coeff k) (H.memLp_coeff k)).integrable one_le_two
    · have htl := le_of_not_ge hkt
      simp only [min_eq_right htl, min_eq_right (htl.trans (H.left_le_right k)),
        sub_self, mul_zero]
      exact integrable_const 0
  have hrepr : H.brownianSum B i t = ∑ k, fun ω => H.coeff k ω *
      (B (min (H.right k) t) ω i - B (min (H.left k) t) ω i) := by
    ext ω
    simp only [PredictableElementary.brownianSum, Finset.sum_apply]
  rw [hrepr]
  have hsum := condExp_finsetSum (s := Finset.univ) (fun k _ => hi k) (ℱ s.val)
  refine hsum.trans ?_
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => hω k)

/-- Concatenate the interval representations of two elementary processes; [BI-3.4a]. -/
noncomputable def elementaryAdd (H K : PredictableElementary ℱ T P) :
    PredictableElementary ℱ T P where
  count := H.count + K.count
  left := Fin.addCases H.left K.left
  right := Fin.addCases H.right K.right
  left_le_right := by
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro j; simpa only [Fin.addCases_left] using H.left_le_right j
    · intro j; simpa only [Fin.addCases_right] using K.left_le_right j
  coeff := Fin.addCases H.coeff K.coeff
  measurable_coeff := by
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro j
      convert H.measurable_coeff j using 1 <;> simp only [Fin.addCases_left]
    · intro j
      convert K.measurable_coeff j using 1 <;> simp only [Fin.addCases_right]
  memLp_coeff := by
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro j; simpa only [Fin.addCases_left] using H.memLp_coeff j
    · intro j; simpa only [Fin.addCases_right] using K.memLp_coeff j

/-- Scale all coefficients of an elementary process; [BI-3.4a]. -/
noncomputable def elementarySmul (c : ℝ) (H : PredictableElementary ℱ T P) :
    PredictableElementary ℱ T P where
  count := H.count
  left := H.left
  right := H.right
  left_le_right := H.left_le_right
  coeff := fun k ω => c * H.coeff k ω
  measurable_coeff := fun k => (H.measurable_coeff k).const_mul c
  memLp_coeff := fun k => (H.memLp_coeff k).const_mul c

/-- Concatenation adds the literal elementary processes; [BI-3.4a]. -/
theorem process_add (H K : PredictableElementary ℱ T P) (u : ℝ≥0) (ω : Ω) :
    (elementaryAdd H K).process u ω = H.process u ω + K.process u ω := by
  classical
  change (∑ k : Fin (H.count + K.count),
    if (Fin.addCases H.left K.left k : Set.Iic T).val < u ∧ u ≤ (Fin.addCases H.right K.right k :
      Set.Iic T).val
      then Fin.addCases H.coeff K.coeff k ω else (0 : ℝ)) = H.process u ω + K.process u ω
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, PredictableElementary.process]

/-- Coefficient scaling scales the literal elementary process; [BI-3.4a]. -/
theorem process_smul (c : ℝ) (H : PredictableElementary ℱ T P) (u : ℝ≥0) (ω : Ω) :
    (elementarySmul c H).process u ω = c * H.process u ω := by
  classical
  change (∑ k, if (H.left k).val < u ∧ u ≤ (H.right k).val then c * H.coeff k ω else 0) =
    c * ∑ k, if (H.left k).val < u ∧ u ≤ (H.right k).val then H.coeff k ω else 0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (H.left k).val < u ∧ u ≤ (H.right k).val <;> simp only [hk, and_self, ite_true,
    ite_false, mul_zero]

/-- The closed linear span is exactly the sequential `L²` closure of
elementary processes themselves. This supplies the approximation domain
for [BI-3.4a] and [BI-4.5], without any chosen representatives. -/
theorem mem_elementaryIntegralDomain_iff_provider
 (f : Lp ℝ 2 (timeProbabilityMeasure T P)) :
    f ∈ elementaryIntegralDomain ℱ T P ↔
      ∃ (H : ℕ → PredictableElementary ℱ T P)
        (g : ℕ → Lp ℝ 2 (timeProbabilityMeasure T P)),
        (∀ n, ∀ᵐ z ∂timeProbabilityMeasure T P,
          g n z = (H n).process z.1 z.2) ∧
        Tendsto g atTop (𝓝 f) := by
  classical
  let S : Set (Lp ℝ 2 (timeProbabilityMeasure T P)) :=
    {g | ∃ H : PredictableElementary ℱ T P,
      ∀ᵐ z ∂timeProbabilityMeasure T P, g z = H.process z.1 z.2}
  -- Zero, concatenation and coefficient scaling make the generating set linear.
  have hspan : (Submodule.span ℝ S : Set (Lp ℝ 2 (timeProbabilityMeasure T P))) = S := by
    apply Set.Subset.antisymm
    · intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg => exact hg
      | zero =>
        refine ⟨elementaryZero, ?_⟩
        filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeProbabilityMeasure T P)] with z hz
        simpa only [Pi.zero_apply, process_zero] using hz
      | add g h _ _ hg hh =>
        obtain ⟨H, hH⟩ := hg
        obtain ⟨K, hK⟩ := hh
        refine ⟨elementaryAdd H K, ?_⟩
        filter_upwards [hH, hK, Lp.coeFn_add g h] with z hz h'z hsum
        simpa only [Pi.add_apply, process_add, hz, h'z] using hsum
      | smul c g _ hg =>
        obtain ⟨H, hH⟩ := hg
        refine ⟨elementarySmul c H, ?_⟩
        filter_upwards [hH, Lp.coeFn_smul c g] with z hz hsmul
        simpa only [Pi.smul_apply, smul_eq_mul, process_smul, hz] using hsmul
    · exact Submodule.subset_span
  -- In the metric L² space, closure is characterized by convergent sequences.
  change f ∈ closure (Submodule.span ℝ S : Set (Lp ℝ 2 (timeProbabilityMeasure T P))) ↔ _
  rw [hspan, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨g, hg, hlim⟩
    choose H hH using hg
    exact ⟨H, g, hH, hlim⟩
  · rintro ⟨H, g, hH, hlim⟩
    exact ⟨g, fun n => ⟨H n, hH n⟩, hlim⟩

/-- The elementary integral domain is closed in ordinary `L²`,
as used for completion in [BI-3.4a] and [BI-4.5]. -/
theorem isClosed_elementaryIntegralDomain_provider :
    IsClosed (elementaryIntegralDomain ℱ T P :
      Set (Lp ℝ 2 (timeProbabilityMeasure T P))) := by
  -- The domain is defined as a submodule's topological closure.
  exact Submodule.isClosed_topologicalClosure _

end PathLaws

end
