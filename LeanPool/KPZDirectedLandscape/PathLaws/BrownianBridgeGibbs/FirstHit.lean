/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.ClosedSetHit
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.ProductStrongMarkov

/-! Censored first hits of continuous moving barriers and upper dyadic rounding. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace PathLaws.BrownianBridgeGibbs

/-- The first time a continuous path meets a continuous barrier plus a
level, censored at a fixed time. A hit at the censoring time is allowed.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def firstBarrierHit (T : ℝ≥0) (g : C(ℝ≥0, ℝ)) (r : ℝ)
    (p : C(ℝ≥0, ℝ)) : ℝ≥0 :=
  Function.hittingBtwn (fun t => p t - g t) {r} 0 T

/-- The moving-barrier hit never exceeds its censoring time, by the
closed-target hitting-time construction.
Source: KM-OUTLINE-INT, §2. -/
theorem firstBarrierHit_le (T : ℝ≥0) (g : C(ℝ≥0, ℝ)) (r : ℝ)
    (p : C(ℝ≥0, ℝ)) : firstBarrierHit T g r p ≤ T :=
  Function.hittingBtwn_le _ _ _ _

/-- The first moving-barrier hit is a stopping time in the natural path
filtration. Subtracting a deterministic continuous barrier reduces this
to the closed-target hitting-time theorem.
Source: KM-OUTLINE-INT, §2. -/
theorem isStoppingTime_firstBarrierHit (T : ℝ≥0) (g : C(ℝ≥0, ℝ)) (r : ℝ) :
    IsStoppingTime brownianNaturalFiltration
      (fun p => (firstBarrierHit T g r p : WithTop ℝ≥0)) := by
  have hcoord : Adapted brownianNaturalFiltration (fun t (p : C(ℝ≥0, ℝ)) => p t) :=
    (Filtration.stronglyAdapted_natural
      (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)).adapted
  exact isStoppingTime_hittingBtwn_of_continuous_provider brownianNaturalFiltration
    (fun t (p : C(ℝ≥0, ℝ)) => p t - g t) {r} T isClosed_singleton
    (fun p => p.continuous.sub g.continuous)
    (fun t => (hcoord t).sub measurable_const)

/-- Censored first hitting is jointly measurable in the path and the
continuous moving barrier, by the closed-target hitting-time theorem.
Source: KM-OUTLINE-INT, §2. -/
theorem measurable_firstBarrierHit (T : ℝ≥0) (r : ℝ) :
    Measurable (fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => firstBarrierHit T q.2 r q.1) := by
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) := Filtration.const ℝ≥0 _ le_rfl
  have hs := isStoppingTime_hittingBtwn_of_continuous_provider ℱ
    (fun t (q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => q.1 t - q.2 t) {r} T
    isClosed_singleton (fun q => q.1.continuous.sub q.2.continuous)
    (fun t => ((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd))
  have hm := hs.measurable'.untopD 0
  have hk : Measurable (fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
      Function.hittingBtwn (fun t => q.1 t - q.2 t) {r} 0 T) := by
    simpa only [WithTop.untopD_coe] using hm
  convert hk using 1
  ext q
  rfl

/-- If the moving barrier is hit through the censoring time, the path
attains the barrier at its censored first hit, by closed-target attainment.
Source: KM-OUTLINE-INT, §2. -/
theorem firstBarrierHit_eq_barrier (T : ℝ≥0) (g : C(ℝ≥0, ℝ)) (r : ℝ)
    (p : C(ℝ≥0, ℝ)) (hhit : ∃ t ≤ T, p t = g t + r) :
    p (firstBarrierHit T g r p) = g (firstBarrierHit T g r p) + r := by
  have hh : p ∈ hitBy (fun t (w : C(ℝ≥0, ℝ)) => w t - g t) {r} T := by
    obtain ⟨t, ht, he⟩ := hhit
    exact ⟨t, ht, by simp only [Set.mem_singleton_iff, he, add_sub_cancel_left]⟩
  have he := hittingBtwn_mem_of_isClosed_provider
    (fun t (w : C(ℝ≥0, ℝ)) => w t - g t) {r} T p isClosed_singleton
    (p.continuous.sub g.continuous) hh
  change p (firstBarrierHit T g r p) - g (firstBarrierHit T g r p) = r at he
  linarith only [he]

/-- Below the censoring time, the first-hit sublevel is precisely the
event that the moving barrier was already hit, by closed-target attainment.
Source: KM-OUTLINE-INT, §2. -/
theorem firstBarrierHit_le_iff (T v : ℝ≥0) (g : C(ℝ≥0, ℝ)) (r : ℝ)
    (p : C(ℝ≥0, ℝ)) (hv : v < T) :
    firstBarrierHit T g r p ≤ v ↔ ∃ t ≤ v, p t = g t + r := by
  rw [firstBarrierHit, hittingBtwn_le_iff_of_isClosed_provider
    (fun t (w : C(ℝ≥0, ℝ)) => w t - g t) {r} T v p isClosed_singleton
    (p.continuous.sub g.continuous) hv]
  constructor
  · rintro ⟨t, ht, he⟩
    change p t - g t = r at he
    exact ⟨t, ht, by linarith only [he]⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, by simp only [Set.mem_singleton_iff, he, add_sub_cancel_left]⟩

/-- Retain the event that the moving barrier was actually hit, including
a hit exactly at the cap. This event is measurable at the censored first
hit, by the closed-target hitting-time theorem.
Source: KM-OUTLINE-INT, §2. -/
theorem measurableSet_barrier_hit_at_firstBarrierHit (T : ℝ≥0)
    (g : C(ℝ≥0, ℝ)) (r : ℝ) :
    MeasurableSet[(isStoppingTime_firstBarrierHit T g r).measurableSpace]
      {p | ∃ t ≤ T, p t = g t + r} := by
  have hcoord : Adapted brownianNaturalFiltration (fun t (p : C(ℝ≥0, ℝ)) => p t) :=
    (Filtration.stronglyAdapted_natural
      (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)).adapted
  have hm := measurableSet_hit_hittingBtwn_of_continuous_provider brownianNaturalFiltration
    (fun t (p : C(ℝ≥0, ℝ)) => p t - g t) {r} T isClosed_singleton
    (fun p => p.continuous.sub g.continuous) (fun t => (hcoord t).sub measurable_const)
  have heq : hitBy (fun t (p : C(ℝ≥0, ℝ)) => p t - g t) {r} T =
      {p | ∃ t ≤ T, p t = g t + r} := by
    ext p
    constructor
    · rintro ⟨t, ht, he⟩
      change p t - g t = r at he
      exact ⟨t, ht, by linarith only [he]⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ht, by simp only [Set.mem_singleton_iff, he, add_sub_cancel_left]⟩
  rw [heq] at hm
  exact hm

/-- Upper dyadic rounding of the bounded moving-barrier hit gives
finite-valued stopping times that decrease to the hit from above.
This is the grid approximation in the one-sided stopping-domain argument.
Source: KM-OUTLINE-INT, §2. -/
theorem firstBarrierHit_dyadic (T : ℝ≥0) (g : C(ℝ≥0, ℝ)) (r : ℝ) :
    (∀ n, IsStoppingTime brownianNaturalFiltration (fun p =>
      (cappedDyadicCeil T n (firstBarrierHit T g r p) : WithTop ℝ≥0))) ∧
    (∀ n, (Set.range (fun p => cappedDyadicCeil T n (firstBarrierHit T g r p))).Finite) ∧
    (∀ n p, firstBarrierHit T g r p ≤ cappedDyadicCeil T n (firstBarrierHit T g r p) ∧
      cappedDyadicCeil T n (firstBarrierHit T g r p) ≤ T) ∧
    (∀ p, Antitone (fun n => cappedDyadicCeil T n (firstBarrierHit T g r p))) ∧
    ∀ p, Tendsto (fun n => cappedDyadicCeil T n (firstBarrierHit T g r p)) atTop
      (𝓝 (firstBarrierHit T g r p)) := by
  have hp := cappedDyadicCeil_properties_provider T
  refine ⟨fun n => isStoppingTime_cappedDyadicCeil_provider brownianNaturalFiltration _
    (isStoppingTime_firstBarrierHit T g r) T n, fun n => ?_,
    fun n p => hp.2.1 n _ (firstBarrierHit_le T g r p),
    fun p => hp.2.2.1 _ (firstBarrierHit_le T g r p),
    fun p => hp.2.2.2 _ (firstBarrierHit_le T g r p)⟩
  apply (hp.1 n).subset
  rintro _ ⟨p, rfl⟩
  exact ⟨firstBarrierHit T g r p, firstBarrierHit_le T g r p, rfl⟩

/-- Every event measurable at the hit is measurable at its upper dyadic
roundings. This preserves the observed side of the one-sided stopping
domain during the finite-grid approximation.
Source: KM-OUTLINE-INT, §2. -/
theorem firstBarrierHit_measurableSpace_le_dyadic (T : ℝ≥0)
    (g : C(ℝ≥0, ℝ)) (r : ℝ) (n : ℕ) :
    (isStoppingTime_firstBarrierHit T g r).measurableSpace ≤
      ((firstBarrierHit_dyadic T g r).1 n).measurableSpace := by
  apply IsStoppingTime.measurableSpace_mono
  intro p
  exact WithTop.coe_le_coe.mpr ((firstBarrierHit_dyadic T g r).2.2.1 n p).1

end PathLaws.BrownianBridgeGibbs
