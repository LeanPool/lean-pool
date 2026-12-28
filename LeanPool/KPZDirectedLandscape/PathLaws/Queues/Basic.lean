/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.Increment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IncrementLe
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IncrementLt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.HasLeftSlope
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueIntegrals
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueInput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueIntegral
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueWeightIntegral
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.Q
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.D
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.R
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IsQ
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IsD
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IsR
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IsDIterate
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.DIterateDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PathPrefix
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.OrderedSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexIntegrals
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexInput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexIntegral
public import LeanPool.KPZDirectedLandscape.PathLaws.Queues.BasicAux
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Basic -/

@[expose] public section

/-!
# Continuous-path exponential queues

The guarded queue objects are imported from their frozen definition modules.
Source: H, arXiv:2309.17276v3, `sec:queue`, `Q400`, `QPDpRp`,
`hat D iterated`, `lem:pQalt` (`Did`, `Rid`), `lem:OCYlim`, `lem:OCYmont`.
Errata: KH-E15 (minimal positive-liminf domain), KH-E16 (Borel maps),
KH-E17 and KH-E18 (proof details only; the lemma statements are unchanged).

`QueueInput` records the integral guards implied by the minimal domain;
`queue_integrals_of_domain_provider` proves that these impose no further restriction.
The scalar maps are literal guarded formulas. Their continuous-path realizations
and right-nested iterates are relations, with existence and uniqueness stated
separately. No definition chooses from an unproved theorem.
The ordered-simplex identity is proved in SimplexFormula.
-/

open MeasureTheory Filter Topology

namespace PathLaws.Queues

/-- H, `sec:queue`: pinned paths inherit second countability from continuous maps. -/
instance pinnedPathSecondCountableTopology : SecondCountableTopology PinnedPath :=
  TopologicalSpace.Subtype.secondCountableTopology {f : C(ℝ, ℝ) | f 0 = 0}

-- ERRATUM KH-E15: replace positive limsup by positive liminf, with no finite-slope restriction.
/-! ## Right-nested iteration (`hat D iterated`) -/


/-- H, `QPDpRp`: the continuous unnormalized exponential weight. -/
theorem continuous_queueWeight (β : PositiveTemperature) (B Y : PinnedPath) :
    Continuous (queueWeight β B Y) :=
  Real.continuous_exp.comp (continuous_const.mul (Y.val.continuous.sub B.val.continuous))

/-- H, `Did2`: separate the endpoint from the integration variable. -/
theorem queueKernel_eq_weight (β : PositiveTemperature) (B Y : PinnedPath) (y x : ℝ) :
    queueKernel β B Y y x =
      Real.exp (β.val * (B y - Y y)) * queueWeight β B Y x := by
  unfold queueKernel queueWeight increment
  rw [← Real.exp_add]
  congr 1
  ring

/-- H, `Q400`: the minimal corrected slope condition gives all integral guards. -/
-- ERRATUM KH-E15: well-definedness on the positive-liminf domain, not a finite-integral extension.
theorem queue_integrals_of_domain_provider (β : PositiveTemperature) (B Y : PinnedPath)
    (h : queueDomain B Y) : queueIntegrals β B Y := by
  -- A positive liminf supplies one positive lower bound for the slope ratio.
  obtain ⟨c, hc, hclim⟩ := EReal.exists_between_coe_real h
  have hcpos : 0 < c := EReal.coe_lt_coe_iff.mp hc
  have htail : ∀ᶠ x in atBot, ‖queueWeight β B Y x‖ ≤ Real.exp ((β.val * c) * x) := by
    filter_upwards [eventually_lt_of_lt_liminf hclim, eventually_lt_atBot (0 : ℝ)] with x hx hx0
    have hxratio : c < (Y x - B x) / x := EReal.coe_lt_coe_iff.mp hx
    have hbound : Y x - B x ≤ c * x := ((lt_div_iff_of_neg hx0).mp hxratio).le
    rw [queueWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      β.val * (Y x - B x) ≤ β.val * (c * x) := mul_le_mul_of_nonneg_left hbound β.property.le
      _ = (β.val * c) * x := (mul_assoc _ _ _).symm
  -- Integrate the exponential bound and then the compact remainder.
  have hweight (y : ℝ) : IntegrableOn (queueWeight β B Y) (Set.Iic y) :=
    integrableOn_Iic_of_exponential_tail (continuous_queueWeight β B Y)
      (mul_pos β.property hcpos) htail y
  intro y
  have hkernel : IntegrableOn (queueKernel β B Y y) (Set.Iic y) := by
    change IntegrableOn (fun x => queueKernel β B Y y x) _
    simp_rw [queueKernel_eq_weight]
    exact (hweight y).const_mul _
  -- The integrands are strictly positive on a half-line of positive measure.
  have hmeasure : NeZero (volume (Set.Iic y)) := ⟨by simp⟩
  exact ⟨⟨hkernel, integral_exp_pos hkernel⟩,
    ⟨hweight y, integral_exp_pos (hweight y)⟩⟩

/-- H, `QPDpRp`: the queue kernels and unnormalized weights are Borel. -/
-- ERRATUM KH-E16: record measurability of each integrand before truncation.
theorem queue_integrands_measurable_provider (β : PositiveTemperature) (B Y : PinnedPath) :
    (∀ y : ℝ, Measurable (queueKernel β B Y y)) ∧ Measurable (queueWeight β B Y) := by
  have hw := continuous_queueWeight β B Y
  refine ⟨fun y => ?_, hw.measurable⟩
  change Measurable (fun x => queueKernel β B Y y x)
  simp_rw [queueKernel_eq_weight]
  exact (continuous_const.mul hw).measurable

/-- H, `Did2`: pull the endpoint factor outside the integral. -/
theorem queueIntegral_eq_weightIntegral (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) :
    queueIntegral β p y = Real.exp (β.val * (p.val.1 y - p.val.2 y)) *
      queueWeightIntegral β p y := by
  unfold queueIntegral queueWeightIntegral
  simp_rw [queueKernel_eq_weight]
  exact integral_const_mul _ _

/-- H, `Did2`: rewrite the workload as an endpoint difference plus a log integral. -/
theorem q_eq_log_weightIntegral (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) :
    q β p y = p.val.1 y - p.val.2 y + β.val⁻¹ * Real.log (queueWeightIntegral β p y) := by
  have hwpos : 0 < queueWeightIntegral β p y := (p.property.2 y).2.2
  unfold q
  rw [queueIntegral_eq_weightIntegral, Real.log_mul (Real.exp_ne_zero _) hwpos.ne', Real.log_exp]
  have hb : β.val ≠ 0 := β.property.ne'
  field_simp [hb]

/-- H, `QPDpRp`: all three guarded output functions are continuous, and `D,R` are pinned. -/
-- ERRATUM KH-E16: state continuity of the queue outputs explicitly.
theorem queue_outputs_continuous_provider (β : PositiveTemperature) (p : QueueInput β) :
    Continuous (q β p) ∧ Continuous (d β p) ∧ Continuous (r β p) ∧
      d β p 0 = 0 ∧ r β p 0 = 0 := by
  -- The half-line primitive is continuous and positive, so its logarithm is continuous.
  have hI : Continuous (queueWeightIntegral β p) :=
    continuous_integral_Iic (continuous_queueWeight β p.val.1 p.val.2)
      (fun y => (p.property.2 y).2.1)
  have hlog : Continuous (fun y => Real.log (queueWeightIntegral β p y)) :=
    hI.log (fun y => (p.property.2 y).2.2.ne')
  have hq : Continuous (q β p) := by
    change Continuous (fun y => q β p y)
    simp_rw [q_eq_log_weightIntegral]
    exact (p.val.1.val.continuous.sub p.val.2.val.continuous).add (continuous_const.mul hlog)
  -- Add the original paths and subtract the fixed normalization at zero.
  refine ⟨hq, (p.val.2.val.continuous.add hq).sub continuous_const,
    (p.val.1.val.continuous.add continuous_const).sub hq, ?_, ?_⟩
  · simp only [d, p.val.2.property, zero_add, sub_self]
  · simp only [r, p.val.1.property, zero_add, sub_self]

/-- H, `lem:pQalt`, `Rid`: the residual's complementary integral ratio. -/
theorem r_exponential_formula_provider (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) :
    Real.exp (β.val * r β p y) = Real.exp (β.val * p.val.2 y) *
      queueWeightIntegral β p 0 / queueWeightIntegral β p y := by
  have hb : β.val ≠ 0 := β.property.ne'
  have h0 : 0 < queueWeightIntegral β p 0 := (p.property.2 0).2.2
  have hy : 0 < queueWeightIntegral β p y := (p.property.2 y).2.2
  -- Substitute the separated workload formula and cancel the pinned endpoints.
  have hr : β.val * r β p y = β.val * p.val.2 y +
      Real.log (queueWeightIntegral β p 0) - Real.log (queueWeightIntegral β p y) := by
    rw [r, q_eq_log_weightIntegral, q_eq_log_weightIntegral, p.val.1.property, p.val.2.property]
    field_simp [hb]
    ring
  rw [hr, Real.exp_sub, Real.exp_add, Real.exp_log h0, Real.exp_log hy]

/-- H, `sec:queue`: weak increment order is a Borel relation on pinned paths. -/
-- ERRATUM KH-E16: weak increment order can be tested on rational endpoints.
theorem measurableSet_increment_le_provider :
    MeasurableSet {p : PinnedPath × PinnedPath | incrementLe p.1 p.2} := by
  have heq (B Y : PinnedPath) : incrementLe B Y ↔
      ∀ u v : ℚ, u < v → increment B u v ≤ increment Y u v :=
    continuous_increment_le_iff_rational B.val.continuous Y.val.continuous
  simp only [heq, Set.ofPred_forall]
  refine .iInter (fun u => .iInter (fun v => .iInter (fun _ => ?_)))
  exact (isClosed_le
    (((continuous_eval_const (v : ℝ)).comp (continuous_subtypeVal.comp continuous_fst)).sub
      ((continuous_eval_const (u : ℝ)).comp (continuous_subtypeVal.comp continuous_fst)))
    (((continuous_eval_const (v : ℝ)).comp (continuous_subtypeVal.comp continuous_snd)).sub
      ((continuous_eval_const (u : ℝ)).comp (continuous_subtypeVal.comp
        continuous_snd)))).measurableSet

/-- H, `Xndef`: strict order is weak order plus strict tests on rational interior intervals. -/
theorem increment_lt_iff_rational (B Y : PinnedPath) :
    incrementLt B Y ↔ incrementLe B Y ∧
      ∀ u v : ℚ, u < v → increment B u v < increment Y u v := by
  have hstrict := continuous_increment_lt_iff_rational B.val.continuous Y.val.continuous
  constructor
  · intro h
    exact ⟨fun x y hxy => (h x y hxy).le, hstrict.mp h⟩
  · rintro ⟨_, hrat⟩
    exact hstrict.mpr hrat

/-- H, `Xndef`: strict increment order is a Borel relation on pinned paths. -/
-- ERRATUM KH-E16: insert rational interior intervals and use weak order on the margins.
theorem measurableSet_increment_lt_provider :
    MeasurableSet {p : PinnedPath × PinnedPath | incrementLt p.1 p.2} := by
  simp only [increment_lt_iff_rational, Set.ofPred_and, Set.ofPred_forall]
  refine measurableSet_increment_le_provider.inter
    (.iInter (fun u => .iInter (fun v => .iInter (fun _ => ?_))))
  exact (isOpen_lt
    (((continuous_eval_const (v : ℝ)).comp (continuous_subtypeVal.comp continuous_fst)).sub
      ((continuous_eval_const (u : ℝ)).comp (continuous_subtypeVal.comp continuous_fst)))
    (((continuous_eval_const (v : ℝ)).comp (continuous_subtypeVal.comp continuous_snd)).sub
      ((continuous_eval_const (u : ℝ)).comp (continuous_subtypeVal.comp
        continuous_snd)))).measurableSet

/-- H, `QPDpRp`: existence and uniqueness of the continuous-path queue outputs. -/
theorem queue_outputs_exists_unique_provider (β : PositiveTemperature) (B Y : PinnedPath)
    (h : queueDomain B Y) :
    (∃! Q : C(ℝ, ℝ), isQ β B Y Q) ∧
      (∃! D : PinnedPath, isD β B Y D) ∧ (∃! R : PinnedPath, isR β B Y R) := by
  -- The domain provides all guards, and continuity supplies the path realizations.
  let p : QueueInput β := ⟨(B, Y), h, queue_integrals_of_domain_provider β B Y h⟩
  obtain ⟨hq, hd, hr, hd0, hr0⟩ := queue_outputs_continuous_provider β p
  refine ⟨⟨⟨q β p, hq⟩, ⟨p, rfl, fun _ => rfl⟩, ?_⟩,
    ⟨⟨⟨d β p, hd⟩, hd0⟩, ⟨p, rfl, fun _ => rfl⟩, ?_⟩,
    ⟨⟨⟨r β p, hr⟩, hr0⟩, ⟨p, rfl, fun _ => rfl⟩, ?_⟩⟩
  · rintro Q ⟨p', hp', heq⟩
    have hp : p' = p := Subtype.ext hp'
    subst p'
    exact ContinuousMap.ext heq
  · rintro D ⟨p', hp', heq⟩
    have hp : p' = p := Subtype.ext hp'
    subst p'
    exact Subtype.ext (ContinuousMap.ext heq)
  · rintro R ⟨p', hp', heq⟩
    have hp : p' = p := Subtype.ext hp'
    subst p'
    exact Subtype.ext (ContinuousMap.ext heq)

/-- H, `Andef`: the finite-left-slope relation is Borel in path and slope. -/
-- ERRATUM KH-E16: finite left-slope limits have countable Borel tests.
theorem measurableSet_has_left_slope_provider :
    MeasurableSet {p : PinnedPath × ℝ | hasLeftSlope p.1 p.2} := by
  have heq : {p : PinnedPath × ℝ | hasLeftSlope p.1 p.2} =
      {p : PinnedPath × ℝ | Tendsto (fun x : ℝ => p.1 x / x - p.2) atBot (𝓝 0)} := by
    ext p
    simp only [Set.mem_ofPred_eq, hasLeftSlope]
    constructor
    · intro hp
      simpa only [sub_self] using hp.sub_const p.2
    · intro hp
      simpa only [sub_add_cancel, zero_add] using hp.add_const p.2
  rw [heq]
  exact measurableSet_tendsto_zero_atBot _ (fun x =>
    (((continuous_eval_const x).comp (continuous_subtypeVal.comp continuous_fst)).div_const x).sub
      continuous_snd)

/-- H, `Q400`: the minimal corrected queue domain is Borel. -/
-- ERRATUM KH-E16: make the Borel domain used by the queue maps explicit.
theorem measurableSet_queue_domain_provider :
    MeasurableSet {p : PinnedPath × PinnedPath | queueDomain p.1 p.2} := by
  exact measurableSet_positive_liminf _ (fun x =>
    ((continuous_eval_const x).comp (continuous_subtypeVal.comp continuous_snd)).sub
      ((continuous_eval_const x).comp (continuous_subtypeVal.comp continuous_fst)))

/-- H, `QPDpRp`: Borel continuous-path realizations on the entire minimal domain. -/
-- ERRATUM KH-E16: truncated integrals yield Borel maps on the corrected domain.
theorem queue_maps_measurable_provider (β : PositiveTemperature) :
    ∃ (Q : QueueDomain → C(ℝ, ℝ)) (D R : QueueDomain → PinnedPath),
      (∀ p : QueueDomain, isQ β p.val.1 p.val.2 (Q p) ∧
        isD β p.val.1 p.val.2 (D p) ∧ isR β p.val.1 p.val.2 (R p)) ∧
      Measurable Q ∧ Measurable D ∧ Measurable R := by
  let input : QueueDomain → QueueInput β := fun p =>
    ⟨p.val, p.property, queue_integrals_of_domain_provider β p.val.1 p.val.2 p.property⟩
  -- The jointly continuous weight has measurable half-line integrals.
  have hw : Continuous (fun z : QueueDomain × ℝ => queueWeight β z.1.val.1 z.1.val.2 z.2) := by
    unfold queueWeight
    fun_prop
  have hI (y : ℝ) : Measurable (fun p : QueueDomain => queueWeightIntegral β (input p) y) :=
    (hw.measurable.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Iic y))).measurable
  have hB (y : ℝ) : Measurable (fun p : QueueDomain => p.val.1 y) :=
    (ContinuousMap.measurable_eval y).comp
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_subtypeVal))
  have hY (y : ℝ) : Measurable (fun p : QueueDomain => p.val.2 y) :=
    (ContinuousMap.measurable_eval y).comp
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_subtypeVal))
  have hq (y : ℝ) : Measurable (fun p : QueueDomain => q β (input p) y) := by
    simp_rw [q_eq_log_weightIntegral]
    exact ((hB y).sub (hY y)).add (measurable_const.mul (hI y).log)
  -- Bundle the continuous scalar outputs, with their already proved pinning.
  let Q : QueueDomain → C(ℝ, ℝ) := fun p =>
    ⟨q β (input p), (queue_outputs_continuous_provider β (input p)).1⟩
  let D : QueueDomain → PinnedPath := fun p =>
    ⟨⟨d β (input p), (queue_outputs_continuous_provider β (input p)).2.1⟩,
      (queue_outputs_continuous_provider β (input p)).2.2.2.1⟩
  let R : QueueDomain → PinnedPath := fun p =>
    ⟨⟨r β (input p), (queue_outputs_continuous_provider β (input p)).2.2.1⟩,
      (queue_outputs_continuous_provider β (input p)).2.2.2.2⟩
  refine ⟨Q, D, R, fun p => ⟨⟨input p, rfl, fun _ => rfl⟩,
    ⟨input p, rfl, fun _ => rfl⟩, ⟨input p, rfl, fun _ => rfl⟩⟩, ?_, ?_, ?_⟩
  · exact ContinuousMap.measurable_iff_eval.mpr hq
  · apply Measurable.subtype_mk
    exact ContinuousMap.measurable_iff_eval.mpr (fun y => ((hY y).add (hq y)).sub (hq 0))
  · apply Measurable.subtype_mk
    exact ContinuousMap.measurable_iff_eval.mpr (fun y => ((hB y).add (hq 0)).sub (hq y))

/-- H `QPDpRp` and Appendix A: the queue maps have measurable extensions for use as
random elements. The graph is asserted on the queue domain only. -/
theorem queue_output_extensions (β : PositiveTemperature) :
    ∃ D R : (PinnedPath × PinnedPath) → PinnedPath,
      Measurable D ∧ Measurable R ∧
      ∀ p, queueDomain p.1 p.2 →
        isD β p.1 p.2 (D p) ∧ isR β p.1 p.2 (R p) := by
  classical
  obtain ⟨_, D, R, hg, _, hD, hR⟩ := queue_maps_measurable_provider β
  let z : PinnedPath := ⟨0, by simp⟩
  let D' : (PinnedPath × PinnedPath) → PinnedPath :=
    fun p => if h : queueDomain p.1 p.2 then D ⟨p, h⟩ else z
  let R' : (PinnedPath × PinnedPath) → PinnedPath :=
    fun p => if h : queueDomain p.1 p.2 then R ⟨p, h⟩ else z
  refine ⟨D', R', hD.dite measurable_const measurableSet_queue_domain_provider,
    hR.dite measurable_const measurableSet_queue_domain_provider, ?_⟩
  intro p hp
  simpa only [D', R', dite_eq_left hp] using And.intro (hg ⟨p, hp⟩).2.1 (hg ⟨p, hp⟩).2.2

/-- H, `lem:OCYlim`: ordered finite left slopes make the queue admissible and
are preserved by its residual and departure, respectively. -/
-- ERRATUM KH-E18: the eventual exponential squeeze chooses 0 < 2ε < b-a.
theorem queue_preserves_left_slopes_provider (β : PositiveTemperature) (B Y : PinnedPath)
    (a b : ℝ) (hB : hasLeftSlope B a) (hY : hasLeftSlope Y b) (hab : a < b) :
    queueDomain B Y ∧ ∃ p : QueueInput β, p.val = (B, Y) ∧
      hasLeftSlope (r β p) a ∧ hasLeftSlope (d β p) b := by
  have hgap : Tendsto (fun x : ℝ => (Y x - B x) / x) atBot (𝓝 (b - a)) := by
    simpa only [sub_div] using hY.sub hB
  have hdom : queueDomain B Y := by
    change (0 : EReal) < _
    rw [(EReal.tendsto_coe.mpr hgap).liminf_eq]
    exact EReal.coe_lt_coe_iff.mpr (sub_pos.mpr hab)
  let p : QueueInput β := ⟨(B, Y), hdom, queue_integrals_of_domain_provider β B Y hdom⟩
  -- The source's exponential squeeze identifies the logarithmic integral's slope.
  have hexp : Tendsto (fun x : ℝ => β.val * (Y x - B x) / x) atBot (𝓝 (β.val * (b - a))) := by
    simpa only [mul_div_assoc] using hgap.const_mul β.val
  have hlog := tendsto_log_integral_Iic_div (mul_pos β.property (sub_pos.mpr hab)) hexp
    (fun y => (p.property.2 y).2.1)
  have hq : hasLeftSlope (q β p) 0 := by
    change Tendsto (fun x : ℝ => q β p x / x) atBot (𝓝 0)
    have hsum := (hB.sub hY).add (hlog.const_mul β.val⁻¹)
    have hc : a - b + β.val⁻¹ * (β.val * (b - a)) = 0 := by
      rw [← mul_assoc, inv_mul_cancel₀ β.property.ne', one_mul]
      ring
    rw [hc] at hsum
    convert hsum using 1
    ext x
    rw [q_eq_log_weightIntegral]
    dsimp [p, queueWeightIntegral, queueWeight]
    ring
  -- The fixed normalization at zero vanishes after division by the spatial variable.
  have hconst := tendsto_id.const_div_atBot (q β p 0)
  refine ⟨hdom, p, rfl, ?_, ?_⟩
  · simpa only [hasLeftSlope, r, add_div, sub_div, id_eq, add_zero, sub_zero]
      using (hB.add hconst).sub hq
  · simpa only [hasLeftSlope, d, add_div, sub_div, id_eq, add_zero, sub_zero]
      using (hY.add hq).sub hconst

/-- H, `QPDpRp`: the departure graph has at most one output. -/
theorem is_d_unique (β : PositiveTemperature) (B Y D D' : PinnedPath)
    (hD : isD β B Y D) (hD' : isD β B Y D') : D = D' := by
  obtain ⟨p, hp, hd⟩ := hD
  obtain ⟨p', hp', hd'⟩ := hD'
  have heq : p = p' := Subtype.ext (hp.trans hp'.symm)
  subst p'
  exact Subtype.ext (ContinuousMap.ext (fun y => (hd y).trans (hd' y).symm))

/-- H, `hat D iterated` and `lem:OCYlim`: strictly ordered slopes give the full
recursive domain, uniqueness, and the final input's slope for the output. -/
theorem d_iterate_exists_unique_of_left_slopes_provider (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (a : Fin (n + 1) → ℝ)
    (hY : ∀ i, hasLeftSlope (Y i) (a i)) (ha : StrictMono a) :
    (∃! η : PinnedPath, isDIterate β n Y η) ∧
      ∀ η : PinnedPath, isDIterate β n Y η → hasLeftSlope η (a (Fin.last n)) := by
  induction n with
  | zero =>
      refine ⟨⟨Y 0, rfl, fun _ h => h⟩, ?_⟩
      intro η hη
      change η = Y 0 at hη
      subst η
      exact hY 0
  | succ n ih =>
      -- First construct the right-nested inner departure and retain its final slope.
      obtain ⟨⟨Z, hZ, hZunique⟩, hZslope⟩ :=
        ih (fun i => Y i.succ) (fun i => a i.succ) (fun i => hY i.succ)
          (ha.comp Fin.strictMono_succ)
      have hZlast : hasLeftSlope Z (a (Fin.last (n + 1))) := by
        simpa only [Fin.succ_last] using hZslope Z hZ
      have hgap : a 0 < a (Fin.last (n + 1)) := ha (by
        change (0 : ℕ) < n + 1
        exact Nat.succ_pos n)
      obtain ⟨_, p, hp, _, hdslope⟩ := queue_preserves_left_slopes_provider β (Y 0) Z
        (a 0) (a (Fin.last (n + 1))) (hY 0) hZlast hgap
      let D : PinnedPath := ⟨⟨d β p, (queue_outputs_continuous_provider β p).2.1⟩,
        (queue_outputs_continuous_provider β p).2.2.2.1⟩
      have hD : isD β (Y 0) Z D := ⟨p, hp, fun _ => rfl⟩
      -- Uniqueness propagates through the inner and outer queue graphs.
      have hunique (η : PinnedPath) (hη : isDIterate β (n + 1) Y η) : η = D := by
        obtain ⟨Z', hZ', hout⟩ := hη
        have heq : Z' = Z := hZunique Z' hZ'
        subst Z'
        exact is_d_unique β (Y 0) Z η D hout hD
      refine ⟨⟨D, ⟨Z, hZ, hD⟩, hunique⟩, ?_⟩
      intro η hη
      rw [hunique η hη]
      exact hdslope

/-- H, `Did` on the ordered-slope state space: simplex integrability and positivity
at every endpoint follow from the input slopes. -/
theorem simplex_integrals_of_left_slopes_provider (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (a : Fin (n + 1) → ℝ)
    (hY : ∀ i, hasLeftSlope (Y i) (a i)) (ha : StrictMono a) :
    simplexIntegrals β Y := by
  let f : Fin n → ℝ → ℝ := fun i => queueWeight β (Y i.castSucc) (Y i.succ)
  have hc (i : Fin n) : Continuous (f i) := continuous_queueWeight β _ _
  have hp (i : Fin n) (x : ℝ) : 0 < f i x := Real.exp_pos _
  have hi (i : Fin n) (y : ℝ) : IntegrableOn (f i) (Set.Iic y) := by
    have hdom := (queue_preserves_left_slopes_provider β (Y i.castSucc) (Y i.succ)
      (a i.castSucc) (a i.succ) (hY _) (hY _) (ha (Fin.castSucc_lt_succ (i := i)))).1
    exact (queue_integrals_of_domain_provider β _ _ hdom y).2.1
  refine ⟨(continuous_finsetProd _ (fun i _ => (hc i).comp (continuous_apply i))).measurable,
    fun y => ⟨(ordered_simplex_open_nonempty n y).1.measurableSet, ?_⟩⟩
  exact integrable_pos_ordered_simplex n f hp hi y

/-- H, `Did2`: departure increments are driver increments plus a log integral ratio. -/
theorem d_increment_eq_log_ratio (β : PositiveTemperature) (p : QueueInput β) (x y : ℝ) :
    increment (d β p) x y = increment p.val.1 x y +
      β.val⁻¹ * Real.log (queueWeightIntegral β p y / queueWeightIntegral β p x) := by
  have hy : queueWeightIntegral β p y ≠ 0 := (p.property.2 y).2.2.ne'
  have hx : queueWeightIntegral β p x ≠ 0 := (p.property.2 x).2.2.ne'
  rw [Real.log_div hy hx]
  unfold increment d
  simp_rw [q_eq_log_weightIntegral]
  ring

/-- H, `lem:OCYmont`: the departure is strictly above the driver in increment order,
and weak or strict increment order of arrivals is preserved. -/
theorem d_preserves_increment_order_provider (β : PositiveTemperature) (B Y Y' : PinnedPath)
    (a b b' : ℝ) (hB : hasLeftSlope B a) (hY : hasLeftSlope Y b)
    (hY' : hasLeftSlope Y' b') (hab : a < b) (hab' : a < b')
    (hYY' : incrementLe Y Y') :
    ∃ p p' : QueueInput β, p.val = (B, Y) ∧ p'.val = (B, Y') ∧
      incrementLt B (d β p) ∧ incrementLe (d β p) (d β p') ∧
      (incrementLt Y Y' → incrementLt (d β p) (d β p')) := by
  have hdom := (queue_preserves_left_slopes_provider β B Y a b hB hY hab).1
  have hdom' := (queue_preserves_left_slopes_provider β B Y' a b' hB hY' hab').1
  let p : QueueInput β := ⟨(B, Y), hdom, queue_integrals_of_domain_provider β B Y hdom⟩
  let p' : QueueInput β := ⟨(B, Y'), hdom', queue_integrals_of_domain_provider β B Y' hdom'⟩
  -- Arrival increment order compares normalized weights in opposite directions on the two pieces.
  have hratio (u v : ℝ) (huv : u < v) : queueWeight β B Y v / queueWeight β B Y u ≤
      queueWeight β B Y' v / queueWeight β B Y' u := by
    unfold queueWeight
    rw [← Real.exp_sub, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hYY' u v huv) β.property.le
    unfold increment at h
    nlinarith only [h]
  have hcompare (x y : ℝ) (hxy : x < y) := cumulative_ratio_order
    (continuous_queueWeight β B Y) (continuous_queueWeight β B Y')
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun z => (p.property.2 z).2.1) (fun z => (p'.property.2 z).2.1)
    (fun z => (p.property.2 z).2.2) (fun z => (p'.property.2 z).2.2) hratio hxy
  refine ⟨p, p', rfl, rfl, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [d_increment_eq_log_ratio]
    exact lt_add_of_pos_right _
      (mul_pos (inv_pos.mpr β.property) (Real.log_pos (hcompare x y hxy).1))
  · intro x y hxy
    rw [d_increment_eq_log_ratio, d_increment_eq_log_ratio]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (p.property.2 y).2.2 (p.property.2 x).2.2) (hcompare x y hxy).2.1)
      (inv_pos.mpr β.property).le) _
  · intro hstrict x y hxy
    have hrstrict (u v : ℝ) (huv : u < v) : queueWeight β B Y v / queueWeight β B Y u <
        queueWeight β B Y' v / queueWeight β B Y' u := by
      unfold queueWeight
      rw [← Real.exp_sub, ← Real.exp_sub]
      apply Real.exp_lt_exp.mpr
      have h := mul_lt_mul_of_pos_left (hstrict u v huv) β.property
      unfold increment at h
      nlinarith only [h]
    rw [d_increment_eq_log_ratio, d_increment_eq_log_ratio]
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos (p.property.2 y).2.2 (p.property.2 x).2.2)
        ((hcompare x y hxy).2.2 hrstrict))
      (inv_pos.mpr β.property)) _

end PathLaws.Queues
