/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.StoppingDomain

/-! Conditioning a free bridge after its censored first moving-barrier hit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓟[" T "]" => C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)
local notation "𝓤" => C(Set.Icc (0 : ℝ) 1, ℝ)
local notation "𝓦" => C(ℝ≥0, ℝ)

/-- The event that a moving barrier is actually hit through the censoring
time, retaining a hit at the cap. Source: KM-OUTLINE-INT, §2, Rise. -/
def bridgeHitEvent {T : ℝ≥0} (A : ℝ≥0) (g : 𝓦) (r : ℝ) : Set 𝓟[T] :=
  {p | ∃ t ≤ A, bridgePathExtension p t = g t + r}

/-- The hit event belongs to the sigma-field at the censored first hit.
Source: KM-OUTLINE-INT, §2, exterior-measurable hit event in Rise. -/
theorem measurableSet_bridgeHitEvent {T : ℝ≥0} (A : ℝ≥0) (g : 𝓦) (r : ℝ) :
    MeasurableSet[(isStoppingTime_bridgeFirstHit (T := T) A g r).measurableSpace]
      (bridgeHitEvent A g r) := by
  have hcoord : Adapted (bridgePathFiltration T) (fun t (p : 𝓟[T]) => bridgePathExtension p t) :=
    (Filtration.stronglyAdapted_natural
      (fun t => ((ContinuousMap.measurable_eval t).comp
        continuous_bridgePathExtension.measurable).stronglyMeasurable)).adapted
  have hm := measurableSet_hit_hittingBtwn_of_continuous_provider (bridgePathFiltration T)
    (fun t (p : 𝓟[T]) => bridgePathExtension p t - g t) {r} A isClosed_singleton
    (fun p => (bridgePathExtension p).continuous.sub g.continuous)
    (fun t => (hcoord t).sub measurable_const)
  have heq : hitBy (fun t (p : 𝓟[T]) => bridgePathExtension p t - g t) {r} A =
      bridgeHitEvent A g r := by
    ext p
    constructor
    · rintro ⟨t, ht, he⟩
      change bridgePathExtension p t - g t = r at he
      exact ⟨t, ht, by linarith only [he]⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ht, by simp only [Set.mem_singleton_iff, he, add_sub_cancel_left]⟩
  rw [heq] at hm
  exact hm

/-- On an actual hit before the bridge endpoint, the observed first-hit
value is the moving barrier plus the level. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem bridgeFirstHit_eq_barrier {T A : ℝ≥0} (hA : A < T) (g : 𝓦) (r : ℝ)
    (p : 𝓟[T]) (hhit : p ∈ bridgeHitEvent A g r) :
    p ⟨bridgeFirstHit A g r p, (bridgeFirstHit A g r p).coe_nonneg,
        (bridgeFirstHit_le A g r p).trans hA.le⟩ = g (bridgeFirstHit A g r p) + r := by
  have he := firstBarrierHit_eq_barrier A g r (bridgePathExtension p) hhit
  have hmin : min (bridgeFirstHit A g r p) T = bridgeFirstHit A g r p :=
    min_eq_left ((bridgeFirstHit_le A g r p).trans hA.le)
  change bridgePathExtension p (bridgeFirstHit A g r p) = g (bridgeFirstHit A g r p) + r at he
  simpa only [bridgePathExtension, ContinuousMap.coe_mk, hmin] using he

/-- A stopped prefix represented on the original compact path interval,
constant after the stopping time. Source: KM-OUTLINE-INT, §2, Rise. -/
noncomputable def stoppedBridgePrefix {T : ℝ≥0} (τ : 𝓟[T] → ℝ≥0) (p : 𝓟[T]) : 𝓟[T] :=
  ⟨fun u => p ⟨min u.val (τ p : ℝ), le_min u.property.1 (τ p).coe_nonneg,
      (min_le_left _ _).trans u.property.2⟩, by fun_prop⟩

/-- The entire stopped prefix is measurable at the stopping time.
Source: KM-OUTLINE-INT, §2, stopped exterior in Rise. -/
theorem measurable_stoppedBridgePrefix {T : ℝ≥0} (τ : 𝓟[T] → ℝ≥0)
    (hτ : IsStoppingTime (bridgePathFiltration T) (fun p => (τ p : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (stoppedBridgePrefix τ) := by
  have hcoord : StronglyAdapted (bridgePathFiltration T)
      (fun t (p : 𝓟[T]) => bridgePathExtension p t) :=
    Filtration.stronglyAdapted_natural
      (fun t => ((ContinuousMap.measurable_eval t).comp
        continuous_bridgePathExtension.measurable).stronglyMeasurable)
  have hprog := hcoord.isStronglyProgressive_of_continuous
    (fun p => (bridgePathExtension p).continuous)
  have hev (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      Measurable[hτ.measurableSpace] (fun p => stoppedBridgePrefix τ p u) := by
    let v : ℝ≥0 := NNReal.mk u.val u.property.1
    have hm := measurable_stoppedValue hprog (hτ.min_const v)
    have hle : (hτ.min_const v).measurableSpace ≤ hτ.measurableSpace :=
      (hτ.min_const v).measurableSpace_mono hτ (fun _ => min_le_left _ _)
    have hm' := hm.mono hle le_rfl
    have heq : (fun p => stoppedBridgePrefix τ p u) =
        stoppedValue (fun t (p : 𝓟[T]) => bridgePathExtension p t)
          (fun p => min (τ p : WithTop ℝ≥0) v) := by
      funext p
      have hv : v ≤ T := u.property.2
      have hb : min (τ p) v ≤ T := (min_le_right _ _).trans hv
      simp only [stoppedValue, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe,
        bridgePathExtension, ContinuousMap.coe_mk, min_eq_left hb]
      apply congrArg p
      apply Subtype.ext
      change min u.val (τ p : ℝ) = ((min (τ p) v : ℝ≥0) : ℝ)
      rw [NNReal.coe_min]
      exact min_comm _ _
    rw [heq]
    exact hm'
  let _ : MeasurableSpace 𝓟[T] := hτ.measurableSpace
  exact ContinuousMap.measurable_iff_eval.mpr hev

/-- On the retained hit event, the free suffix conditional on all data
known at the first hit starts at the attained barrier value and ends at
the fixed terminal endpoint. Tests may be any nonnegative jointly
measurable functions of stopped-prefix data and the unit-parametrized
suffix. Source: KM-OUTLINE-INT, §2, corrected Rise conditioning. -/
theorem lintegral_firstBarrierHit_suffix {S : Type*} [MeasurableSpace S]
    (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T A : ℝ≥0} (hT : (0 : ℝ) < T) (hA : A < T) (x y : ℝ) (g : 𝓦) (r : ℝ)
    (X : 𝓟[T] → S)
    (hX : Measurable[(isStoppingTime_bridgeFirstHit (T := T) A g r).measurableSpace] X)
    (F : S × 𝓤 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in bridgeHitEvent A g r,
      F (X p, movingSuffix hA
        (boundedStopTime (bridgeFirstHit A g r) (bridgeFirstHit_le A g r) p) p)
      ∂(brownianBridgeLaw hT x y W : Measure 𝓟[T])) =
    ∫⁻ p in bridgeHitEvent A g r, ∫⁻ q, F (X p, q)
      ∂unitBridgeKernel W
        (⟨(T : ℝ) - bridgeFirstHit A g r p,
          sub_pos.mpr (show (bridgeFirstHit A g r p : ℝ) < T from
            (bridgeFirstHit_le A g r p).trans_lt hA)⟩,
          (g (bridgeFirstHit A g r p) + r, y))
      ∂(brownianBridgeLaw hT x y W : Measure 𝓟[T]) := by
  let τ : 𝓟[T] → ℝ≥0 := bridgeFirstHit A g r
  let hτ := isStoppingTime_bridgeFirstHit (T := T) A g r
  let hcap := bridgeFirstHit_le (T := T) A g r
  let μ : Measure 𝓟[T] := brownianBridgeLaw hT x y W
  let E : Set 𝓟[T] := bridgeHitEvent A g r
  have hE : MeasurableSet[hτ.measurableSpace] E := measurableSet_bridgeHitEvent A g r
  let κ := stoppingSuffixKernel W hA y τ hτ hcap
  have hcond (D : Set 𝓟[T]) (hD : MeasurableSet[hτ.measurableSpace] D) :
      ((μ.restrict E).restrict D).map
          (fun p => movingSuffix hA (boundedStopTime τ hcap p) p) =
        κ ∘ₘ (μ.restrict E).restrict D := by
    rw [Measure.restrict_restrict (hτ.measurableSpace_le _ hD)]
    exact map_stoppingSuffix_restrict W hW hT hA x y τ hτ hcap (D ∩ E) (hD.inter hE)
  have hi := lintegral_joint_of_restrict_map_eq hτ.measurableSpace (μ.restrict E)
    hτ.measurableSpace_le _ (measurable_stoppingSuffix hA τ hτ hcap) κ hcond X hX F hF
  apply hi.trans
  apply lintegral_congr_ae
  apply ae_restrict_of_forall_mem (hτ.measurableSpace_le _ hE)
  intro p hp
  change (∫⁻ q, F (X p, q) ∂movingSuffixKernel W hA y (boundedStopTime τ hcap p, p)) = _
  have hk := bridgeFirstHit_eq_barrier hA g r p hp
  change (∫⁻ q, F (X p, q) ∂unitBridgeKernel W
    (⟨(T : ℝ) - τ p, _⟩, (p ⟨τ p, (τ p).coe_nonneg, (hcap p).trans hA.le⟩, y))) = _
  rw [hk]

/-- The first-hit conditioning identity for literal stopped-prefix tests,
with the stopping time retained as part of the conditioning data.
Source: KM-OUTLINE-INT, §2, corrected Rise conditioning. -/
theorem lintegral_firstBarrierHit_stoppedPrefix (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T A : ℝ≥0} (hT : (0 : ℝ) < T) (hA : A < T) (x y : ℝ) (g : 𝓦) (r : ℝ)
    (F : (ℝ≥0 × 𝓟[T]) × 𝓤 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in bridgeHitEvent A g r,
      F ((bridgeFirstHit A g r p, stoppedBridgePrefix (bridgeFirstHit A g r) p),
        movingSuffix hA (boundedStopTime (bridgeFirstHit A g r) (bridgeFirstHit_le A g r) p) p)
      ∂(brownianBridgeLaw hT x y W : Measure 𝓟[T])) =
    ∫⁻ p in bridgeHitEvent A g r, ∫⁻ q,
      F ((bridgeFirstHit A g r p, stoppedBridgePrefix (bridgeFirstHit A g r) p), q)
      ∂unitBridgeKernel W
        (⟨(T : ℝ) - bridgeFirstHit A g r p,
          sub_pos.mpr (show (bridgeFirstHit A g r p : ℝ) < T from
            (bridgeFirstHit_le A g r p).trans_lt hA)⟩,
          (g (bridgeFirstHit A g r p) + r, y))
      ∂(brownianBridgeLaw hT x y W : Measure 𝓟[T]) := by
  have ht : Measurable[(isStoppingTime_bridgeFirstHit (T := T) A g r).measurableSpace]
      (bridgeFirstHit (T := T) A g r) := by
    simpa only [WithTop.untopD_coe] using
      (isStoppingTime_bridgeFirstHit (T := T) A g r).measurable.untopD 0
  exact lintegral_firstBarrierHit_suffix W hW hT hA x y g r _
    (ht.prodMk (measurable_stoppedBridgePrefix _ (isStoppingTime_bridgeFirstHit A g r))) F hF

end PathLaws.BrownianBridgeGibbs
