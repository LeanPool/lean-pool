/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P4ProductStrongMarkov.BrownianVectorPathOn
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P4ProductStrongMarkov.BrownianVectorIncrementPathOn
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P4ProductStrongMarkov.CappedDyadicCeil

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.ProductStrongMarkovAux
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Process.Stopping

/-! # Bounded vector strong Markov property
Grid rounding and continuous future paths for [BI-4.1] and [BI-4.7]. -/

@[expose] public section
namespace PathLaws
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-! ### Fixed-length continuous paths and upper grid rounding -/



example (L : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) (i : ι) (u : Set.Iic L) :
    brownianVectorPathOn L w i u = w i u.val := rfl



example (L r : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) (i : ι) (u : Set.Iic L) :
    brownianVectorIncrementPathOn L r w i u = w i (r + u.val) - w i r := rfl



example (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) :
    cappedDyadicCeil T n r =
      min T ((⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n) := rfl


private theorem mesh_pos (n : ℕ) : 0 < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n

private theorem ceil_grid_le_iff (x t d : ℝ≥0) (hd : 0 < d) :
    (⌈x * d⌉₊ : ℝ≥0) / d ≤ t ↔ x ≤ (⌊t * d⌋₊ : ℝ≥0) / d := by
  rw [div_le_iff₀ hd, ← Nat.le_floor_iff (show 0 ≤ t * d from zero_le), Nat.ceil_le,
    le_div_iff₀ hd]

/-- Upper dyadic approximations have finite range, bounds, monotonicity and
convergence, as used in [BI-4.1] and [BI-4.7]. -/
theorem cappedDyadicCeil_properties_provider (T : ℝ≥0) :
    (∀ n : ℕ, (cappedDyadicCeil T n '' Set.Iic T).Finite) ∧
    (∀ (n : ℕ) (r : ℝ≥0), r ≤ T →
      r ≤ cappedDyadicCeil T n r ∧ cappedDyadicCeil T n r ≤ T) ∧
    (∀ r : ℝ≥0, r ≤ T → Antitone (fun n => cappedDyadicCeil T n r)) ∧
    (∀ r : ℝ≥0, r ≤ T →
      Tendsto (fun n => cappedDyadicCeil T n r) atTop (𝓝 r)) := by
  -- The range sits in the finite set of ceiling indices up to the cap.
  have hfinite (n : ℕ) : (cappedDyadicCeil T n '' Set.Iic T).Finite := by
    apply ((Set.finite_Iic ⌈T * (2 : ℝ≥0) ^ n⌉₊).image
      (fun k : ℕ => min T ((k : ℝ≥0) / (2 : ℝ≥0) ^ n))).subset
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨⌈r * (2 : ℝ≥0) ^ n⌉₊, Nat.ceil_mono (mul_le_mul_of_nonneg_right hr zero_le), rfl⟩
  have hbounds (n : ℕ) (r : ℝ≥0) (hr : r ≤ T) :
      r ≤ cappedDyadicCeil T n r ∧ cappedDyadicCeil T n r ≤ T := by
    exact ⟨le_min hr ((le_div_iff₀ (mesh_pos n)).mpr (Nat.le_ceil _)), min_le_left _ _⟩
  -- Refinement by a factor of two cannot increase the rounded time.
  have hanti (r : ℝ≥0) : Antitone (fun n => cappedDyadicCeil T n r) := by
    apply antitone_nat_of_succ_le
    intro n
    apply min_le_min_left
    have hc : ⌈r * (2 : ℝ≥0) ^ (n + 1)⌉₊ ≤ 2 * ⌈r * (2 : ℝ≥0) ^ n⌉₊ := by
      rw [Nat.ceil_le]
      push_cast
      rw [pow_succ]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right (Nat.le_ceil (r * (2 : ℝ≥0) ^ n)) (show (0 : ℝ≥0) ≤ 2 from
          zero_le)
    apply (div_le_iff₀ (mesh_pos (n + 1))).mpr
    calc
      (⌈r * (2 : ℝ≥0) ^ (n + 1)⌉₊ : ℝ≥0) ≤ 2 * (⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) := by exact_mod_cast hc
      _ = (⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ (n + 1) := by
        rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ (mesh_pos n).ne', mul_comm]
  -- The error is bounded by the dyadic mesh, which tends to zero.
  refine ⟨hfinite, hbounds, fun r _ => hanti r, fun r hr => ?_⟩
  have hu (n : ℕ) : cappedDyadicCeil T n r ≤ r + ((2 : ℝ≥0)⁻¹) ^ n := by
    calc
      cappedDyadicCeil T n r ≤ (⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n := min_le_right _ _
      _ ≤ (r * (2 : ℝ≥0) ^ n + 1) / (2 : ℝ≥0) ^ n :=
        (div_le_div_iff_of_pos_right (mesh_pos n)).mpr (Nat.ceil_lt_add_one zero_le).le
      _ = r + ((2 : ℝ≥0)⁻¹) ^ n := by
        rw [add_div, mul_div_cancel_right₀ _ (mesh_pos n).ne', one_div, inv_pow]
  have hm : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hm)
    (fun n => (hbounds n r hr).1) hu

/-- Upper rounding and deterministic capping preserve stops in the raw
filtration, as required by [BI-4.1] and [BI-4.7]. -/
theorem isStoppingTime_cappedDyadicCeil_provider
    (ℱ : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime ℱ
      (fun ω => (cappedDyadicCeil T n (τ ω) : WithTop ℝ≥0)) := by
  intro t
  -- Below the cap the event is a sublevel event at a lower grid point.
  by_cases hT : T ≤ t
  · have heq : {ω | (cappedDyadicCeil T n (τ ω) : WithTop ℝ≥0) ≤ t} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_univ, iff_true]
      exact (min_le_left _ _).trans hT
    rw [heq]
    exact MeasurableSet.univ
  · let r : ℝ≥0 := (⌊t * (2 : ℝ≥0) ^ n⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hr : r ≤ t := (div_le_iff₀ (mesh_pos n)).mpr (Nat.floor_le zero_le)
    have heq : {ω | (cappedDyadicCeil T n (τ ω) : WithTop ℝ≥0) ≤ t} =
        {ω | (τ ω : WithTop ℝ≥0) ≤ r} := by
      ext ω
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, cappedDyadicCeil, min_le_iff, hT, false_or]
      exact ceil_grid_le_iff (τ ω) t _ (mesh_pos n)
    rw [heq]
    exact ℱ.mono hr _ (hτ r)

/-- Shifting a fixed continuous path gives a continuous family of future paths,
as used in the limit in [BI-4.1] and [BI-4.7]. -/
theorem continuous_brownianVectorIncrementPathOn_provider
    {ι : Type*}
    (L : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) :
    Continuous (fun r => brownianVectorIncrementPathOn L r w) := by
  -- Continuity of evaluation gives continuity of both shifted endpoint values.
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((w i).continuous.comp (continuous_fst.add continuous_snd.subtypeVal)).sub
    ((w i).continuous.comp continuous_fst)

/-- The stopped future path is measurable, the random variable used in
[BI-4.1] and [BI-4.7]. -/
theorem measurable_brownianVectorIncrementPathOn_stopping_provider
    {ι : Type*} [Fintype ι]
    (L : ℝ≥0) (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0))) :
    Measurable (fun w => brownianVectorIncrementPathOn L (τ w) w) := by
  -- A measurable stop and jointly measurable evaluation give every future coordinate.
  let : LocallyCompactSpace (Set.Iic L) := isClosed_Iic.locallyCompactSpace
  have htime : Measurable τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
  have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2) :=
    continuous_eval.measurable
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (heval.comp ((measurable_pi_apply i).prodMk (htime.add_const u.val))).sub
    (heval.comp ((measurable_pi_apply i).prodMk htime))

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_fixed_future (L r : ℝ≥0) :
    Measurable (brownianVectorIncrementPathOn (ι := ι) L r) := by
  let : LocallyCompactSpace (Set.Iic L) := isClosed_Iic.locallyCompactSpace
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((ContinuousMap.measurable_eval (r + u.val)).comp (measurable_pi_apply i)).sub
      ((ContinuousMap.measurable_eval r).comp (measurable_pi_apply i))

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_fixed_path (L : ℝ≥0) :
    Measurable (brownianVectorPathOn (ι := ι) L) := by
  let : LocallyCompactSpace (Set.Iic L) := isClosed_Iic.locallyCompactSpace
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval u.val).comp (measurable_pi_apply i)

omit [Fintype ι] [DecidableEq ι] in
private theorem vector_path_comap (L : ℝ≥0) :
    MeasurableSpace.comap
      (fun z : ι → C(Set.Iic L, ℝ) => fun u : Set.Iic L => WithLp.toLp 2 (fun i => z i u))
      inferInstance = (inferInstance : MeasurableSpace (ι → C(Set.Iic L, ℝ))) := by
  let : LocallyCompactSpace (Set.Iic L) := isClosed_Iic.locallyCompactSpace
  let e : (ι → C(Set.Iic L, ℝ)) → Set.Iic L → EuclideanSpace ℝ ι :=
    fun z u => WithLp.toLp 2 (fun i => z i u)
  have he : Measurable e := Measurable.of_eval fun u =>
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i))
  apply le_antisymm he.comap_le
  have hid : @Measurable (ι → C(Set.Iic L, ℝ)) (ι → C(Set.Iic L, ℝ))
      (.comap e inferInstance) inferInstance id := by
    let : MeasurableSpace (ι → C(Set.Iic L, ℝ)) := .comap e inferInstance
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp _ _)).comp
      ((measurable_pi_apply u).comp (comap_measurable e))
  simpa only [MeasurableSpace.comap_id] using hid.comap_le

/-- At a deterministic time the future path law restricted to a past event is
its original law scaled by the event mass, the first step of [BI-4.1]. -/
theorem map_brownianVectorIncrementPathOn_restrict_provider
    (P : Measure (ι → C(ℝ≥0, ℝ))) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := ι))
      a (T + L) (fun u w => brownianVectorEval u.val w) P)
    (r : ℝ≥0) (hr : r ≤ T) (E : Set (ι → C(ℝ≥0, ℝ)))
    (hE : MeasurableSet[brownianVectorNaturalFiltration (ι := ι) r] E) :
    (P.restrict E).map (brownianVectorIncrementPathOn L r) =
      (P E) • P.map (brownianVectorPathOn L) := by
  let : IsProbabilityMeasure P := hB.probability
  let : LocallyCompactSpace (Set.Iic L) := isClosed_Iic.locallyCompactSpace
  let e : (ι → C(Set.Iic L, ℝ)) → Set.Iic L → EuclideanSpace ℝ ι :=
    fun z u => WithLp.toLp 2 (fun i => z i u)
  have he : Measurable e := Measurable.of_eval fun u =>
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i))
  have hc : MeasurableSpace.comap e inferInstance =
      (inferInstance : MeasurableSpace (ι → C(Set.Iic L, ℝ))) := vector_path_comap L
  -- Equal ordered finite-dimensional laws determine the full future family.
  have hshift := ProductStrongMarkovAux.identDistrib_shift _ a T L _ P hB r hr
  have hlaw : P.map (brownianVectorIncrementPathOn L r) = P.map (brownianVectorPathOn L) := by
    apply Measure.ext
    intro A hA
    have hAc : MeasurableSet[MeasurableSpace.comap e inferInstance] A := by
      rw [hc]
      exact hA
    obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
    rw [Measure.map_apply (measurable_fixed_future L r) (he hS),
      Measure.map_apply (measurable_fixed_path L) (he hS)]
    exact (Measure.map_apply_of_aemeasurable hshift.aemeasurable_fst hS).symm.trans
      ((congrArg (fun μ => μ S) hshift.map_eq).trans
        (Measure.map_apply_of_aemeasurable hshift.aemeasurable_snd hS))
  -- Future independence is transported from the full vector observations.
  have hi := hB.indep_future_provider ⟨r, hr.trans le_self_add⟩
  have hfuture : Measurable[MeasurableSpace.comap
      (brownianVectorFutureIncrements (T := T + L)
        (fun u (w : ι → C(ℝ≥0, ℝ)) => brownianVectorEval u.val w) ⟨r, hr.trans le_self_add⟩)
      inferInstance] (brownianVectorIncrementPathOn (ι := ι) L r) := by
    let : LocallyCompactSpace (Set.Iic L) := isClosed_Iic.locallyCompactSpace
    let : MeasurableSpace (ι → C(ℝ≥0, ℝ)) := MeasurableSpace.comap
      (brownianVectorFutureIncrements (T := T + L)
        (fun u (w : ι → C(ℝ≥0, ℝ)) => brownianVectorEval u.val w) ⟨r, hr.trans le_self_add⟩)
          inferInstance
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (ι → ℝ))).comp
      ((measurable_pi_apply (⟨r + u.val, le_self_add,
          add_le_add hr u.property⟩ : Set.Icc r (T + L))).comp
        (comap_measurable (brownianVectorFutureIncrements (T := T + L)
          (fun u (w : ι → C(ℝ≥0, ℝ)) => brownianVectorEval u.val w) ⟨r, hr.trans le_self_add⟩)))
  have hind := indep_of_indep_of_le_left hi hfuture.comap_le
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_fixed_future L r) hA,
    Measure.restrict_apply ((measurable_fixed_future L r) hA), smul_apply, smul_eq_mul]
  rw [((Indep_iff _ _ _).mp hind) _ _ (comap_measurable _ hA) hE, mul_comm]
  congr 1
  exact (Measure.map_apply (measurable_fixed_future L r) hA).symm.trans
    (congrArg (fun μ => μ A) hlaw)

/-- Sum the deterministic identity over the stopping atoms, as in [BI-4.1]. -/
theorem map_brownianVectorIncrementPathOn_restrict_of_finite_range_provider
    (P : Measure (ι → C(ℝ≥0, ℝ))) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := ι))
      a (T + L) (fun u w => brownianVectorEval u.val w) P)
    (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0)))
    (hcap : ∀ w, τ w ≤ T) (hfinite : (Set.range τ).Finite)
    (E : Set (ι → C(ℝ≥0, ℝ))) (hE : MeasurableSet[hτ.measurableSpace] E) :
    (P.restrict E).map (fun w => brownianVectorIncrementPathOn L (τ w) w) =
      (P E) • P.map (brownianVectorPathOn L) := by
  classical
  let : IsProbabilityMeasure P := hB.probability
  let : Countable (range τ) := hfinite.countable.to_subtype
  let S : range τ → Set (ι → C(ℝ≥0, ℝ)) := fun r => E ∩ {w | τ w = r.val}
  -- Each stopping atom intersected with the stopped event belongs to its past.
  have hcount : (range (fun w => (τ w : WithTop ℝ≥0))).Countable := by
    change (range ((fun r : ℝ≥0 => (r : WithTop ℝ≥0)) ∘ τ)).Countable
    rw [range_comp]
    exact hfinite.countable.image _
  have hS_past (r : range τ) : MeasurableSet[brownianVectorNaturalFiltration (ι := ι) r.val] (S r)
    := by
    have ha := hτ.measurableSet_eq_of_countable_range' hcount r.val
    have hi := (hτ.measurableSet_inter_eq_iff E r.val).mp (hE.inter ha)
    simpa only [WithTop.coe_inj] using hi
  have hS (r : range τ) : MeasurableSet (S r) :=
    brownianVectorNaturalFiltration.le r.val _ (hS_past r)
  have hdis : Pairwise (fun r s => Disjoint (S r) (S s)) := by
    intro r s hrs
    exact (pairwiseDisjoint_fiber τ (range τ) r.property s.property
      (Subtype.coe_ne_coe.mpr hrs)).mono inter_subset_right inter_subset_right
  have hcover : (⋃ r, S r) = E := by
    change (⋃ r : range τ, E ∩ τ ⁻¹' {r.val}) = E
    rw [← inter_iUnion, ← biUnion_eq_iUnion (range τ) (fun r _ => τ ⁻¹' {r}),
      biUnion_range_preimage_singleton, inter_univ]
  have hsplit : P.restrict E = Measure.sum (fun r : range τ => P.restrict (S r)) := by
    rw [← hcover]
    exact Measure.restrict_iUnion hdis hS
  have heq (r : range τ) :
      (fun w => brownianVectorIncrementPathOn L (τ w) w) =ᵐ[P.restrict (S r)]
        brownianVectorIncrementPathOn L r.val := by
    apply ae_restrict_of_forall_mem (hS r)
    intro w hw
    exact congrArg (fun t => brownianVectorIncrementPathOn L t w) hw.2
  have hm : AEMeasurable (fun w => brownianVectorIncrementPathOn L (τ w) w)
      (Measure.sum (fun r : range τ => P.restrict (S r))) :=
    AEMeasurable.sum_measure fun r => (measurable_fixed_future L r.val).aemeasurable.congr (heq
      r).symm
  have hatom (r : range τ) :
      (P.restrict (S r)).map (fun w => brownianVectorIncrementPathOn L (τ w) w) =
        (P (S r)) • P.map (brownianVectorPathOn L) := by
    rw [Measure.map_congr (heq r)]
    obtain ⟨w, hw⟩ := r.property
    exact map_brownianVectorIncrementPathOn_restrict_provider P a T L hB r.val
      (hw ▸ hcap w) (S r) (hS_past r)
  -- Add the atom masses to recover the mass of the original event.
  have hmass : (∑' r : range τ, P (S r)) = P E := by
    have h := congrArg (fun μ : Measure (ι → C(ℝ≥0, ℝ)) => μ univ) hsplit
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.sum_apply _ MeasurableSet.univ] using h.symm
  rw [hsplit, Measure.map_sum hm]
  simp_rw [hatom]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA, smul_apply]
  change (∑' r : range τ, P (S r) * (P.map (brownianVectorPathOn L)) A) =
    P E * (P.map (brownianVectorPathOn L)) A
  rw [ENNReal.tsum_mul_right, hmass]

/-- Upper grid stops converge to the original stop and preserve its past;
bounded continuous tests pass the restricted identity to the limit [BI-4.1]. -/
theorem map_brownianVectorIncrementPathOn_restrict_stopping_provider
    (P : Measure (ι → C(ℝ≥0, ℝ))) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := ι))
      a (T + L) (fun u w => brownianVectorEval u.val w) P)
    (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0)))
    (hcap : ∀ w, τ w ≤ T)
    (E : Set (ι → C(ℝ≥0, ℝ))) (hE : MeasurableSet[hτ.measurableSpace] E) :
    (P.restrict E).map (fun w => brownianVectorIncrementPathOn L (τ w) w) =
      (P E) • P.map (brownianVectorPathOn L) := by
  let : IsProbabilityMeasure P := hB.probability
  let : LocallyCompactSpace (Set.Iic L) := isClosed_Iic.locallyCompactSpace
  let σ : ℕ → (ι → C(ℝ≥0, ℝ)) → ℝ≥0 := fun n w => cappedDyadicCeil T n (τ w)
  have hσ (n : ℕ) : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (σ n w : WithTop ℝ≥0)) :=
    isStoppingTime_cappedDyadicCeil_provider _ τ hτ T n
  have hb := cappedDyadicCeil_properties_provider T
  have hfinite (n : ℕ) : (range (σ n)).Finite := by
    apply (hb.1 n).subset
    rintro _ ⟨w, rfl⟩
    exact ⟨τ w, hcap w, rfl⟩
  have hm (n : ℕ) := measurable_brownianVectorIncrementPathOn_stopping_provider L (σ n) (hσ n)
  have hD := measurable_brownianVectorIncrementPathOn_stopping_provider L τ hτ
  -- The stopped-past event is measurable at every upper approximation.
  have happ (n : ℕ) :
      (P.restrict E).map (fun w => brownianVectorIncrementPathOn L (σ n w) w) =
        (P E) • P.map (brownianVectorPathOn L) := by
    apply map_brownianVectorIncrementPathOn_restrict_of_finite_range_provider P a T L hB
      (σ n) (hσ n) (fun w => (hb.2.1 n (τ w) (hcap w)).2) (hfinite n) E
    exact (hτ.measurableSpace_mono (hσ n) fun w =>
      WithTop.coe_le_coe.mpr (hb.2.1 n (τ w) (hcap w)).1) E hE
  have hlim (w : ι → C(ℝ≥0, ℝ)) :
      Tendsto (fun n => brownianVectorIncrementPathOn L (σ n w) w) atTop
        (𝓝 (brownianVectorIncrementPathOn L (τ w) w)) :=
    (continuous_brownianVectorIncrementPathOn_provider L w).continuousAt.tendsto.comp
      (hb.2.2.2 (τ w) (hcap w))
  let : IsFiniteMeasure ((P E) • P.map (brownianVectorPathOn L)) :=
    (P.map (brownianVectorPathOn L)).smul_finite (measure_ne_top _ _)
  -- Bounded continuous tests identify the finite measures, the usual uniqueness
  -- step after the source’s finite-evaluation/monotone-class argument [BI-4.1].
  -- Their uniform bound supplies the dominating integrable constant.
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have htest : Tendsto
      (fun n => ∫ w, f (brownianVectorIncrementPathOn L (σ n w) w) ∂P.restrict E)
      atTop (𝓝 (∫ w, f (brownianVectorIncrementPathOn L (τ w) w) ∂P.restrict E)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro n
      exact (f.continuous.measurable.comp (hm n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun w => f.norm_coe_le_norm _
    · exact ae_of_all _ fun w => f.continuous.continuousAt.tendsto.comp (hlim w)
  have heq (n : ℕ) :
      (∫ w, f (brownianVectorIncrementPathOn L (σ n w) w) ∂P.restrict E) =
        ∫ z, f z ∂(P E) • P.map (brownianVectorPathOn L) := by
    rw [← happ n]
    exact (integral_map_of_stronglyMeasurable (hm n) f.continuous.stronglyMeasurable).symm
  rw [integral_map_of_stronglyMeasurable hD f.continuous.stronglyMeasurable]
  exact tendsto_nhds_unique htest (tendsto_const_nhds.congr fun n => (heq n).symm)

/-- The bounded stopped future has its original law and is independent of the
whole stopped past, the conclusion of [BI-4.1]. -/
theorem brownianVector_strongMarkov_provider
    (P : Measure (ι → C(ℝ≥0, ℝ))) (a : Matrix ι ι ℝ) (T L : ℝ≥0)
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := ι))
      a (T + L) (fun u w => brownianVectorEval u.val w) P)
    (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0)))
    (hcap : ∀ w, τ w ≤ T) :
    HasLaw (fun w => brownianVectorIncrementPathOn L (τ w) w)
      (P.map (brownianVectorPathOn L)) P ∧
    Indep hτ.measurableSpace
      (MeasurableSpace.comap
        (fun w => brownianVectorIncrementPathOn L (τ w) w)
        (inferInstance : MeasurableSpace (ι → C(Set.Iic L, ℝ)))) P := by
  let : IsProbabilityMeasure P := hB.probability
  have hm := measurable_brownianVectorIncrementPathOn_stopping_provider L τ hτ
  have hrestrict := map_brownianVectorIncrementPathOn_restrict_stopping_provider P a T L hB τ hτ
    hcap
  have hlaw : P.map (fun w => brownianVectorIncrementPathOn L (τ w) w) =
      P.map (brownianVectorPathOn L) := by
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using hrestrict univ
      MeasurableSet.univ
  refine ⟨⟨hm.aemeasurable, hlaw⟩, ?_⟩
  apply (Indep_iff _ _ _).mpr
  intro E A hE hA
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hs := congrArg (fun μ : Measure (ι → C(Set.Iic L, ℝ)) => μ S) (hrestrict E hE)
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS),
    smul_apply, smul_eq_mul, inter_comm] at hs
  rw [hs]
  congr 1
  exact ((Measure.map_apply hm hS).symm.trans
    (congrArg (fun μ => μ S) hlaw)).symm

omit [DecidableEq ι] in
/-- Independent Brownian coordinates satisfy the joint stopping-time identity
used for suffix exchange in [BI-4.1] and reflection in [BI-4.7]. -/
theorem brownianProduct_strongMarkov_provider
    (W : ι → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun u w => w u) (W i).toMeasure)
    (T L : ℝ≥0) (τ : (ι → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := ι))
      (fun w => (τ w : WithTop ℝ≥0)))
    (hcap : ∀ w, τ w ≤ T) :
    HasLaw (fun w => brownianVectorIncrementPathOn L (τ w) w)
      ((Measure.pi (fun i => (W i).toMeasure)).map (brownianVectorPathOn L))
      (Measure.pi (fun i => (W i).toMeasure)) ∧
    Indep hτ.measurableSpace
      (MeasurableSpace.comap
        (fun w => brownianVectorIncrementPathOn L (τ w) w)
        (inferInstance : MeasurableSpace (ι → C(Set.Iic L, ℝ))))
      (Measure.pi (fun i => (W i).toMeasure)) := by
  classical
  exact brownianVector_strongMarkov_provider _ (1 : Matrix ι ι ℝ) T L
    (isBrownianVectorOn_pi_provider W hW (T + L)) τ hτ hcap

end PathLaws
end
