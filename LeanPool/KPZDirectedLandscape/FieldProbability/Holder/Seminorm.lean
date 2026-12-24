/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Hölder seminorms on continuous fields

The extended seminorm power is lower semicontinuous in the field and can be
computed on any dense subset of the index space.
-/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The extended p-th power of the Hölder seminorm. Distinct pairs avoid division
by zero. On an empty or singleton domain the supremum is zero. -/
@[expose] noncomputable def holderSeminormPow {K : Type*} [MetricSpace K]
    (p β : ℝ≥0) (f : C(K, ℝ)) : ℝ≥0∞ :=
  ⨆ (x : K) (y : K) (_ : x ≠ y),
    ENNReal.ofReal (dist (f x) (f y) ^ (p : ℝ) / dist x y ^ ((β : ℝ) * (p : ℝ)))

/-- The quotient for a fixed pair is continuous as a function of the field. -/
theorem continuous_holderPairQuotient {K : Type*} [MetricSpace K] (p β : ℝ≥0)
    (x y : K) :
    Continuous (fun f : C(K, ℝ) =>
      dist (f x) (f y) ^ (p : ℝ) / dist x y ^ ((β : ℝ) * (p : ℝ))) := by
  have hd : Continuous (fun f : C(K, ℝ) => dist (f x) (f y)) :=
    (continuous_eval_const x).dist (continuous_eval_const y)
  exact (hd.rpow_const (fun _ => Or.inr p.coe_nonneg)).div_const _

/-- The seminorm power is lower semicontinuous in the compact-open topology. -/
theorem lowerSemicontinuous_holderSeminormPow {K : Type*} [MetricSpace K] (p β : ℝ≥0) :
    LowerSemicontinuous (holderSeminormPow (K := K) p β) := by
  unfold holderSeminormPow
  exact lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun y =>
    lowerSemicontinuous_iSup fun _ =>
      (ENNReal.continuous_ofReal.comp (continuous_holderPairQuotient p β x y)).lowerSemicontinuous

/-- The extended seminorm power is Borel measurable. -/
theorem measurable_holderSeminormPow {K : Type*} [MetricSpace K] (p β : ℝ≥0) :
    Measurable (holderSeminormPow (K := K) p β) :=
  (lowerSemicontinuous_holderSeminormPow p β).measurable

private theorem holderPairQuotient_tendsto {K : Type*} [MetricSpace K]
    (p β : ℝ≥0) (f : C(K, ℝ)) {x y : K} (hxy : x ≠ y)
    {u v : ℕ → K} (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto
      (fun n => ENNReal.ofReal
        (dist (f (u n)) (f (v n)) ^ (p : ℝ) / dist (u n) (v n) ^ ((β : ℝ) * (p : ℝ))))
      atTop (𝓝 (ENNReal.ofReal
        (dist (f x) (f y) ^ (p : ℝ) / dist x y ^ ((β : ℝ) * (p : ℝ))))) := by
  have hnum := (f.continuous.tendsto x |>.comp hu).dist (f.continuous.tendsto y |>.comp hv)
  have hden := hu.dist hv
  exact ENNReal.tendsto_ofReal
    ((hnum.rpow_const (Or.inr p.coe_nonneg)).div
      (hden.rpow_const (Or.inl (dist_ne_zero.mpr hxy)))
      (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _).ne')

/-- Dense distinct pairs give the same supremum, including when it is infinite. -/
theorem holderSeminormPow_eq_iSup_dense {K : Type*} [MetricSpace K] {D : Set K}
    (hD : Dense D) (p β : ℝ≥0) (f : C(K, ℝ)) :
    holderSeminormPow p β f = ⨆ (x : D) (y : D) (_ : x ≠ y),
      ENNReal.ofReal
        (dist (f x) (f y) ^ (p : ℝ) / dist (x : K) y ^ ((β : ℝ) * (p : ℝ))) := by
  unfold holderSeminormPow
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.mp (hD x)
    obtain ⟨v, hvD, hv⟩ := mem_closure_iff_seq_limit.mp (hD y)
    refine le_of_tendsto (holderPairQuotient_tendsto p β f hxy hu hv) ?_
    filter_upwards [(hu.dist hv).eventually_ne (dist_ne_zero.mpr hxy)] with n hn
    have hne : (⟨u n, huD n⟩ : D) ≠ ⟨v n, hvD n⟩ :=
      fun h => hn (dist_eq_zero.mpr (congrArg Subtype.val h))
    exact le_iSup_of_le (⟨u n, huD n⟩ : D)
      (le_iSup_of_le (⟨v n, hvD n⟩ : D) (le_iSup_of_le hne le_rfl))
  · refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
    exact le_iSup_of_le (x : K)
      (le_iSup_of_le (y : K) (le_iSup_of_le (fun h => hxy (Subtype.ext h)) le_rfl))

end KPZDirectedLandscape.FieldProbability
