/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P3ClosedSetHit.HitBy
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P3ClosedSetHit.HitBefore
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P3ClosedSetHit.HasContinuousPaths

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Compact

/-!
# Providers for capped closed-set hitting times

These general statements supply the exact stopping times used in [BI-4.1]
and [BI-4.7]. The existing `Function.hittingBtwn` is the capped first
hit, and `Function.hittingAfter` is the uncapped first hit.

Bounds, minimality, avoidance before the first hit, and ordering under target
inclusion are already supplied by `Function.hittingBtwn_le`,
`Function.hittingBtwn_le_of_mem'`,
`Function.notMem_of_lt_hittingBtwn`, and
`Function.hittingBtwn_set_antitone`.

The results below establish first-hit characterizations, closed-target
attainment, measurability, and stopping-time properties.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal

variable {Ω E : Type*}







open Classical in
example (X : ℝ≥0 → Ω → E) (S : Set E) (v : ℝ≥0) :
    hitBy X S v = {ω | ∃ u ≤ v, X u ω ∈ S} := by
  rfl

open Classical in
example (X : ℝ≥0 → Ω → E) (S : Set E) (v : ℝ≥0) :
    hitBefore X S v = {ω | ∃ u < v, X u ω ∈ S} := by
  rfl

open Classical in
example [TopologicalSpace E] (X : ℝ≥0 → Ω → E) :
    HasContinuousPaths X ↔ ∀ ω, Continuous (fun v => X v ω) := by
  rfl

-- Existing definitions, expanded for inspection.

open Classical in
example (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) :
    (fun ω ↦ Function.hittingBtwn (X · ω) S 0 T) =
      fun ω =>
        if ∃ v ∈ Icc 0 T, X v ω ∈ S then
          sInf (Icc 0 T ∩ {v | X v ω ∈ S})
        else T := by
  rfl

open Classical in
example (X : ℝ≥0 → Ω → E) (S : Set E) :
    (fun ω ↦ Function.hittingAfter (X · ω) S 0) =
      fun ω =>
        if ∃ v, 0 ≤ v ∧ X v ω ∈ S then
          ((sInf {v : ℝ≥0 | 0 ≤ v ∧ X v ω ∈ S} : ℝ≥0) :
            WithTop ℝ≥0)
        else ⊤ := by
  rfl

open Classical in
/-- No hit through the cap gives the cap, as used in
[BI-4.1] and [BI-4.7]. -/
theorem hittingBtwn_eq_end_of_not_hit_provider
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hno : ω ∉ hitBy X S T) :
    Function.hittingBtwn (X · ω) S 0 T = T := by
  -- The empty-hit branch is exactly the cap convention.
  have hnone : ¬ ∃ v ∈ Icc 0 T, X v ω ∈ S :=
    fun ⟨v, hv, hmem⟩ => hno ⟨v, hv.2, hmem⟩
  rw [Function.hittingBtwn_def, ite_eq_right hnone]

open Classical in
/-- Starting in the target gives first-hit time zero, including
identical starts in [BI-4.1] and zero starts in [BI-4.7]. -/
theorem hittingBtwn_eq_zero_of_mem_provider
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hzero : X 0 ω ∈ S) :
    Function.hittingBtwn (X · ω) S 0 T = 0 := by
  -- Minimality at the initial time and nonnegativity give zero.
  exact le_antisymm
    (Function.hittingBtwn_le_of_mem' (f := (X · ω)) (A := S) (by rfl) zero_le hzero) zero_le

open Classical in
/-- The capped hit is the minimum of the cap and the uncapped hit,
with the latter infinite when there is no hit; used in [BI-4.7]. -/
theorem hittingBtwn_coe_eq_min_hittingAfter_provider
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω) :
    ((Function.hittingBtwn (X · ω) S 0 T : ℝ≥0) : WithTop ℝ≥0) =
      min (T : WithTop ℝ≥0) (Function.hittingAfter (X · ω) S 0) := by
  -- Compare strict sublevels, separating thresholds above the cap.
  apply eq_of_forall_gt_iff
  intro r
  by_cases hr : r = ⊤
  · subst r
    simp only [WithTop.coe_lt_top, min_lt_iff, true_or]
  · lift r to ℝ≥0 using hr with v
    by_cases hv : v ≤ T
    · simp only [WithTop.coe_lt_coe, min_lt_iff,
        show ¬ (T : WithTop ℝ≥0) < v from not_lt.mpr (WithTop.coe_le_coe.mpr hv),
        false_or, Function.hittingBtwn_lt_iff (f := (X · ω)) (A := S) hv,
        Function.hittingAfter_lt_iff]
    · have hTv : T < v := lt_of_not_ge hv
      have hcap : Function.hittingBtwn (X · ω) S 0 T < v :=
        (Function.hittingBtwn_le (X · ω) S 0 T).trans_lt hTv
      simp only [WithTop.coe_lt_coe, hcap, min_lt_iff, hTv, true_or]

section Continuous

variable [MetricSpace E]

open Classical in
/-- A continuous path attains its first closed-target hit whenever
there is a hit through the cap; used in [BI-4.1] and [BI-4.7]. -/
theorem hittingBtwn_mem_of_isClosed_provider
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hS : IsClosed S)
    (hX : Continuous (fun v => X v ω))
    (hhit : ω ∈ hitBy X S T) :
    X (Function.hittingBtwn (X · ω) S 0 T) ω ∈ S := by
  -- The nonempty closed set of hitting times on the compact interval attains its infimum.
  have hex : ∃ v ∈ Icc 0 T, X v ω ∈ S := by
    obtain ⟨v, hv, hmem⟩ := hhit
    exact ⟨v, ⟨zero_le, hv⟩, hmem⟩
  have hc : IsCompact (Icc 0 T ∩ {v | X v ω ∈ S}) :=
    isCompact_Icc.inter_right (hS.preimage hX)
  have hmem := hc.sInf_mem (by
    obtain ⟨v, hv, hm⟩ := hex
    exact ⟨v, hv, hm⟩)
  rw [Function.hittingBtwn_def, ite_eq_left hex]
  exact hmem.2

open Classical in
/-- A capped closed-target hit strictly before the cap is attained;
this supplies collision at the swap time in [BI-4.1]. -/
theorem hittingBtwn_mem_of_lt_of_isClosed_provider
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hS : IsClosed S)
    (hX : Continuous (fun v => X v ω))
    (hlt : Function.hittingBtwn (X · ω) S 0 T < T) :
    X (Function.hittingBtwn (X · ω) S 0 T) ω ∈ S := by
  -- A stop strictly below the cap cannot be the empty-hit branch.
  have hhit : ω ∈ hitBy X S T := by
    by_contra hno
    rw [hittingBtwn_eq_end_of_not_hit_provider X S T ω hno] at hlt
    exact lt_irrefl T hlt
  exact hittingBtwn_mem_of_isClosed_provider X S T ω hS hX hhit

open Classical in
/-- Below the cap, the first-hit sublevel is exactly the event of a hit
by the observed time; used in [BI-4.1] and [BI-4.7]. -/
theorem hittingBtwn_le_iff_of_isClosed_provider
    (X : ℝ≥0 → Ω → E) (S : Set E) (T v : ℝ≥0) (ω : Ω)
    (hS : IsClosed S)
    (hX : Continuous (fun u => X u ω))
    (hv : v < T) :
    Function.hittingBtwn (X · ω) S 0 T ≤ v ↔
      ω ∈ hitBy X S v := by
  constructor
  · intro hle
    -- Attainment turns the sublevel bound into a witnessed hit.
    exact ⟨_, hle, hittingBtwn_mem_of_lt_of_isClosed_provider X S T ω hS hX
      (hle.trans_lt hv)⟩
  · rintro ⟨u, hu, hm⟩
    -- Any observed hit bounds the first-hit infimum.
    exact (Function.hittingBtwn_le_of_mem' (f := (X · ω)) (A := S)
      zero_le (hu.trans hv.le) hm).trans hu

open Classical in
/-- The capped first hit equals the cap exactly when there is no
strictly earlier hit. A hit at the cap is allowed, as required in
[BI-4.1] and [BI-4.7]. -/
theorem hittingBtwn_eq_end_iff_of_isClosed_provider
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0) (ω : Ω)
    (hS : IsClosed S)
    (hX : Continuous (fun v => X v ω)) :
    Function.hittingBtwn (X · ω) S 0 T = T ↔
      ω ∈ (hitBefore X S T)ᶜ := by
  constructor
  · intro heq ⟨u, hu, hm⟩
    -- An earlier hit would force the stop strictly below the cap.
    have hle := Function.hittingBtwn_le_of_mem' (f := (X · ω)) (A := S) (t₀ := 0)
      zero_le hu.le hm
    rw [heq] at hle
    exact hu.not_ge hle
  · intro hno
    -- If the stop were earlier, closedness would supply an earlier hit.
    apply le_antisymm (Function.hittingBtwn_le (X · ω) S 0 T)
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    exact hno ⟨_, hlt,
      hittingBtwn_mem_of_lt_of_isClosed_provider X S T ω hS hX hlt⟩

end Continuous

section Measurable

variable [MetricSpace E]
variable [MeasurableSpace E] [BorelSpace E]
variable [MeasurableSpace Ω]

open Classical in
/-- For an adapted process with continuous paths, hitting a closed set
by an observed time is measurable in the observed filtration;
used in [BI-4.1] and [BI-4.7]. -/
theorem measurableSet_hit_of_continuous_provider
    {Ω E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → E) (S : Set E) (v : ℝ≥0)
    (hS : IsClosed S)
    (hX : HasContinuousPaths X)
    (hAdapted : Adapted ℱ X) :
    MeasurableSet[ℱ v] (hitBy X S v) := by
  let : MeasurableSpace Ω := ℱ v
  -- The empty target has no hits; at zero horizon only the initial observation matters.
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have he : hitBy X ∅ v = ∅ := by
      ext ω
      simp only [hitBy, mem_ofPred_eq, mem_empty_iff_false, and_false, exists_false]
    rw [he]
    exact MeasurableSet.empty
  by_cases hv : v = 0
  · subst v
    have he : hitBy X S 0 = X 0 ⁻¹' S := by
      ext ω
      simp only [hitBy, mem_ofPred_eq, nonpos_iff_eq_zero, exists_eq_left, mem_preimage]
    rw [he]
    exact hS.measurableSet.preimage (hAdapted 0)
  let : Nonempty (Icc (0 : ℝ≥0) v) := ⟨⟨0, zero_le, zero_le⟩⟩
  let q := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) v)
  let d (u : Icc (0 : ℝ≥0) v) (ω : Ω) := Metric.infDist (X u.val ω) S
  let m (ω : Ω) := ⨅ n : ℕ, d (q n) ω
  -- The distance minimum is computed using countably many observed times.
  have hm : Measurable[ℱ v] m := by
    apply Measurable.iInf
    intro n
    exact (Metric.continuous_infDist_pt S).measurable.comp
      ((hAdapted (q n).val).mono (ℱ.mono (q n).property.2) le_rfl)
  have hmin (ω : Ω) : ∃ u : Icc (0 : ℝ≥0) v,
      d u ω = m ω ∧ ∀ r, m ω ≤ d r ω := by
    have hc : Continuous (fun u => d u ω) :=
      (Metric.continuous_infDist_pt S).comp ((hX ω).comp continuous_subtypeVal)
    obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (univ : Set (Icc (0 : ℝ≥0) v)).Nonempty) hc.continuousOn
    have hb : BddBelow (range (fun n => d (q n) ω)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact Metric.infDist_nonneg⟩
    -- A lower bound on the dense observations remains a lower bound everywhere.
    have hclosed : IsClosed {r | m ω ≤ d r ω} := isClosed_le continuous_const hc
    have hbound (r : Icc (0 : ℝ≥0) v) : m ω ≤ d r ω := by
      apply (closure_minimal (s := range q) (t := {r | m ω ≤ d r ω}) ?_ hclosed)
        (TopologicalSpace.denseRange_denseSeq _ r)
      rintro _ ⟨n, rfl⟩
      exact ciInf_le hb n
    exact ⟨u, le_antisymm (le_ciInf fun n => hu (mem_univ (q n))) (hbound u), hbound⟩
  -- Compactness attains the minimum, and closedness identifies its zero set with hitting.
  have he : hitBy X S v = m ⁻¹' {0} := by
    ext ω
    obtain ⟨u, hu, hbound⟩ := hmin ω
    change (∃ r ≤ v, X r ω ∈ S) ↔ m ω = 0
    constructor
    · rintro ⟨r, hr, hmem⟩
      exact le_antisymm ((hbound ⟨r, zero_le, hr⟩).trans_eq
        (Metric.infDist_zero_of_mem hmem))
        (hu ▸ Metric.infDist_nonneg)
    · intro hzero
      exact ⟨u.val, u.property.2, (hS.mem_iff_infDist_zero hSne).mpr (hu.trans hzero)⟩
  rw [he]
  exact (measurableSet_singleton (0 : ℝ)).preimage hm

open Classical in
/-- The exact capped first hit of a closed set by a continuous adapted
process is a stopping time, as required in [BI-4.1] and [BI-4.7]. -/
theorem isStoppingTime_hittingBtwn_of_continuous_provider
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0)
    (hS : IsClosed S)
    (hX : HasContinuousPaths X)
    (hAdapted : Adapted ℱ X) :
    IsStoppingTime ℱ
      (fun ω => ((Function.hittingBtwn (X · ω) S 0 T : ℝ≥0) : WithTop ℝ≥0)) := by
  intro v
  by_cases hv : T ≤ v
  · -- At and beyond the cap the stopping sublevel is the whole space.
    have hall : {ω | ((Function.hittingBtwn (X · ω) S 0 T : ℝ≥0) : WithTop ℝ≥0) ≤ v} = univ := by
      ext ω
      exact iff_true_intro
        (WithTop.coe_le_coe.mpr ((Function.hittingBtwn_le (X · ω) S 0 T).trans hv))
    rw [hall]
    exact MeasurableSet.univ
  · -- Below the cap the stopping sublevel is precisely the observed hit event.
    have hsub :
        {ω | ((Function.hittingBtwn (X · ω) S 0 T : ℝ≥0) : WithTop ℝ≥0) ≤ v} = hitBy X S v := by
      ext ω
      exact WithTop.coe_le_coe.trans
        (hittingBtwn_le_iff_of_isClosed_provider X S T v ω hS (hX ω) (lt_of_not_ge hv))
    rw [hsub]
    exact measurableSet_hit_of_continuous_provider ℱ X S v hS hX hAdapted

open Classical in
/-- The event of a hit through the cap belongs to the sigma-algebra
at the capped first hit, including a hit exactly at the cap.
This supports the stopped reflection argument in [BI-4.7]. -/
theorem measurableSet_hit_hittingBtwn_of_continuous_provider
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → E) (S : Set E) (T : ℝ≥0)
    (hS : IsClosed S)
    (hX : HasContinuousPaths X)
    (hAdapted : Adapted ℱ X) :
    MeasurableSet[
      (isStoppingTime_hittingBtwn_of_continuous_provider
        ℱ X S T hS hX hAdapted).measurableSpace]
      (hitBy X S T) := by
  let hτ := isStoppingTime_hittingBtwn_of_continuous_provider ℱ X S T hS hX hAdapted
  refine (hτ.measurableSet _).mpr ⟨?_, ?_⟩
  · -- The terminal hit is measurable by the terminal observation.
    exact le_iSup (fun v => ℱ v) T _
      (measurableSet_hit_of_continuous_provider ℱ X S T hS hX hAdapted)
  · intro v
    by_cases hv : T ≤ v
    · -- Beyond the cap intersection with the sublevel changes nothing.
      have hinter : hitBy X S T ∩
          {ω | ((Function.hittingBtwn (X · ω) S 0 T : ℝ≥0) : WithTop ℝ≥0) ≤ v} = hitBy X S T := by
        ext ω
        exact and_iff_left
          (WithTop.coe_le_coe.mpr ((Function.hittingBtwn_le (X · ω) S 0 T).trans hv))
      rw [hinter]
      exact ℱ.mono hv _ (measurableSet_hit_of_continuous_provider ℱ X S T hS hX hAdapted)
    · -- Below the cap the intersection is the hit event observed by v.
      have hsub :
          {ω | ((Function.hittingBtwn (X · ω) S 0 T : ℝ≥0) : WithTop ℝ≥0) ≤ v} = hitBy X S v := by
        ext ω
        exact WithTop.coe_le_coe.trans
          (hittingBtwn_le_iff_of_isClosed_provider X S T v ω hS (hX ω) (lt_of_not_ge hv))
      rw [hsub, inter_eq_right.mpr (show hitBy X S v ⊆ hitBy X S T from by
        rintro ω ⟨u, hu, hm⟩
        exact ⟨u, hu.trans (lt_of_not_ge hv).le, hm⟩)]
      exact measurableSet_hit_of_continuous_provider ℱ X S v hS hX hAdapted

end Measurable

end PathLaws

end
