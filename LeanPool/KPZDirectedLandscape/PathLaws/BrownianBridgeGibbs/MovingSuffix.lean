/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.NormalizedSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.FirstHit

/-! Continuity of observed suffixes and free suffix laws as the split time moves. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓤" => C(Set.Icc (0 : ℝ) 1, ℝ)

private theorem tendsto_continuous_pair_const {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X × Y → Z) (hf : Continuous f) (s : ℕ → X) (c : X) (p : Y)
    (hs : Tendsto s atTop (𝓝 c)) :
    Tendsto (fun n => f (s n, p)) atTop (𝓝 (f (c, p))) :=
  (hf.tendsto (c, p)).comp (hs.prodMk_nhds tendsto_const_nhds)

/-- Parametrize a suffix whose start lies below a fixed cap strictly before
the terminal time. Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
def movingSuffixTime {T A : ℝ≥0} (hA : A < T) (c : Set.Iic A) :
    C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) (T : ℝ)) :=
  ⟨fun u => ⟨(c.val : ℝ) + ((T : ℝ) - c.val) * u.val,
      add_nonneg c.val.coe_nonneg (mul_nonneg (sub_nonneg.mpr (c.property.trans hA.le))
          u.property.1), by
        have hu := mul_le_mul_of_nonneg_left u.property.2
          (show 0 ≤ (T : ℝ) - c.val from sub_nonneg.mpr (c.property.trans hA.le))
        linarith only [hu]⟩, by fun_prop⟩

/-- Observe a suffix on the fixed unit-interval path carrier.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
def movingSuffix {T A : ℝ≥0} (hA : A < T) (c : Set.Iic A)
    (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : 𝓤 :=
  p.comp (movingSuffixTime hA c)

/-- The observed suffix is jointly continuous in the starting time and
the full continuous path. Source: KM-OUTLINE-INT, §2, dyadic limit in Rise. -/
theorem continuous_movingSuffix {T A : ℝ≥0} (hA : A < T) :
    Continuous (fun q : Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      movingSuffix hA q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) × Set.Icc (0 : ℝ) 1 =>
    q.1.2 (movingSuffixTime hA q.1.1 q.2))
  have ht : Continuous (fun q :
      (Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) × Set.Icc (0 : ℝ) 1 =>
        movingSuffixTime hA q.1.1 q.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun q :
      (Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) × Set.Icc (0 : ℝ) 1 =>
        (q.1.1.val : ℝ) + ((T : ℝ) - q.1.1.val) * q.2.val)
    fun_prop
  exact Continuous.eval continuous_fst.snd ht

/-- The physical free suffix law on a fixed unit-interval carrier.
Source: KM-OUTLINE-INT, §2, dyadic limit in Rise. -/
noncomputable def movingSuffixLaw (W : ProbabilityMeasure 𝓦) {T A : ℝ≥0}
    (hA : A < T) (y : ℝ) (c : Set.Iic A)
    (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : ProbabilityMeasure 𝓤 :=
  W.map (unitBridgeSample
    ⟨(T : ℝ) - c.val, sub_pos.mpr (show (c.val : ℝ) < T from c.property.trans_lt hA)⟩
    (p ⟨c.val, c.val.coe_nonneg, c.property.trans hA.le⟩) y)

/-- The free suffix law is weakly continuous in the split time and
the exterior path. Source: KM-OUTLINE-INT, §2, dyadic limit in Rise. -/
theorem continuous_movingSuffixLaw (W : ProbabilityMeasure 𝓦) {T A : ℝ≥0}
    (hA : A < T) (y : ℝ) :
    Continuous (fun q : Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      movingSuffixLaw W hA y q.1 q.2) := by
  let D : (Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) →
      {l : ℝ // 0 < l} × (ℝ × ℝ) := fun q =>
    (⟨(T : ℝ) - q.1.val, sub_pos.mpr (show (q.1.val : ℝ) < T from q.1.property.trans_lt hA)⟩,
      (q.2 ⟨q.1.val, q.1.val.coe_nonneg, q.1.property.trans hA.le⟩, y))
  have hD : Continuous D := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun q : Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
        (T : ℝ) - q.1.val)
      fun_prop
    · apply Continuous.prodMk _ continuous_const
      have ht : Continuous (fun q : Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
          (⟨(q.1.val : ℝ), q.1.val.coe_nonneg,
              q.1.property.trans hA.le⟩ : Set.Icc (0 : ℝ) (T : ℝ))) := by
        apply Continuous.subtype_mk
        fun_prop
      exact Continuous.eval continuous_snd ht
  exact (continuous_unitBridgeLaw W).comp hD

/-- A capped upper dyadic start remains in the allowed interval.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
noncomputable def dyadicSuffixStart (A : ℝ≥0) (n : ℕ) (c : Set.Iic A) : Set.Iic A :=
  ⟨cappedDyadicCeil A n c.val, ((cappedDyadicCeil_properties_provider A).2.1 n c.val c.property).2⟩

/-- The dyadic suffix starts converge to the bounded start from above.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem tendsto_dyadicSuffixStart (A : ℝ≥0) (c : Set.Iic A) :
    Tendsto (fun n => dyadicSuffixStart A n c) atTop (𝓝 c) :=
  tendsto_subtype_rng.mpr ((cappedDyadicCeil_properties_provider A).2.2.2 c.val c.property)

/-- Observed suffixes at the rounded times converge uniformly to the
suffix at the original bounded time.
Source: KM-OUTLINE-INT, §2, dyadic limit in Rise. -/
theorem tendsto_movingSuffix_dyadic {T A : ℝ≥0} (hA : A < T) (c : Set.Iic A)
    (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Tendsto (fun n => movingSuffix hA (dyadicSuffixStart A n c) p) atTop
      (𝓝 (movingSuffix hA c p)) := by
  have hp : Tendsto (fun n => (dyadicSuffixStart A n c, p)) atTop (𝓝 (c, p)) :=
    (tendsto_dyadicSuffixStart A c).prodMk_nhds tendsto_const_nhds
  exact (continuous_movingSuffix hA).continuousAt.tendsto.comp hp

/-- Free suffix laws at the rounded times converge weakly to the law at
the original bounded time, with the exterior endpoint value tracked.
Source: KM-OUTLINE-INT, §2, dyadic limit in Rise. -/
theorem tendsto_movingSuffixLaw_dyadic (W : ProbabilityMeasure 𝓦) {T A : ℝ≥0}
    (hA : A < T) (y : ℝ) (c : Set.Iic A) (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Tendsto (fun n => movingSuffixLaw W hA y (dyadicSuffixStart A n c) p) atTop
      (𝓝 (movingSuffixLaw W hA y c p)) := by
  exact tendsto_continuous_pair_const
    (fun q : Set.Iic A × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => movingSuffixLaw W hA y q.1 q.2)
    (continuous_movingSuffixLaw W hA y) (fun n => dyadicSuffixStart A n c) c p
    (tendsto_dyadicSuffixStart A c)

end PathLaws.BrownianBridgeGibbs
