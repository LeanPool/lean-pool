/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorRate.Ray
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
import LeanPool.FPPFluctuations.Lattice.CorRate.Convex
import LeanPool.FPPFluctuations.Lattice.CorRate.Lower
import LeanPool.FPPFluctuations.Lattice.CorRate.Positive
import LeanPool.FPPFluctuations.Lattice.CorRate.Upper
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.Convex.Continuous
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Free lower-deviation rates

The rate in corridors.tex, lines 158–169, is finite and convex on a common interval
for all lattice rays. It is independent of the positive integer representative.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corRate_properties (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ aMax c : ℝ, 0 < aMax ∧ 0 < c ∧
      ∀ (k : ℤ), |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
        (∀ a < aMax,
          0 ≤ corRate P μ k z a ∧ corRate P μ k z a < ⊤ ∧
          Tendsto (corRateTerm P μ k z a) atTop (𝓝 (corRate P μ k z a))) ∧
        MonotoneOn (fun a => (corRate P μ k z a).toReal) (Iio aMax) ∧
        ConvexOn ℝ (Iio aMax) (fun a => (corRate P μ k z a).toReal) ∧
        ContinuousOn (fun a => (corRate P μ k z a).toReal) (Iio aMax) ∧
        (∀ a ≤ 0, corRate P μ k z a = 0) ∧
        (∀ a ∈ Icc 0 (aMax / 2), c * a ^ 2 ≤ (corRate P μ k z a).toReal) := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨A, hA, q, hq, hprob⟩ := corRate_exists_positive_budget F hgap P hP μ hμ
  obtain ⟨c, hc, hquad⟩ := corRate_exists_quadratic_lower F hW P hP μ hμ hA
  refine ⟨A, c, hA, hc, fun k hk z => ?_⟩
  have hp (a : ℝ) (ha : a < A) :
      0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val)) := by
    have hpow : 0 < q ^ (3 * corRadius k z.val * 1) :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ hq.ne')
    have h := hpow.trans_le (hprob k hk z.val a ha 1)
    simpa only [one_nsmul, Nat.cast_one, one_mul] using h
  have hlim (a : ℝ) (ha : a < A) := corRate_finite_limit P hP μ k z a (hp a ha)
  have hmono : MonotoneOn (fun a => (corRate P μ k z a).toReal) (Iio A) := by
    intro a _ b hb hab
    exact EReal.toReal_le_toReal (corRate_mono P μ k z hab)
      ((EReal.bot_lt_coe 0).trans_le (corRate_nonneg P μ k z a)).ne' (hlim b hb).1.ne
  have hcv := corRate_convex_of_positive P hP μ k z hp
  have hcont := hcv.continuousOn isOpen_Iio
  have hneg (a : ℝ) (ha : a < 0) : corRate P μ k z a = 0 :=
    corRate_eq_zero_of_neg F hW P hP μ hμ hk z ha (hp a (ha.trans hA))
  have hzero : corRate P μ k z 0 = 0 := by
    have hcont0 := hcont.continuousAt (isOpen_Iio.mem_nhds hA)
    have hconst : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds
    have ht : Tendsto (fun a : ℝ => (corRate P μ k z a).toReal) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine hconst.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with a ha
      rw [hneg a ha, EReal.toReal_zero]
    have he : (corRate P μ k z 0).toReal = 0 :=
      tendsto_nhds_unique hcont0.continuousWithinAt ht
    rw [← EReal.coe_toReal (hlim 0 hA).1.ne
      ((EReal.bot_lt_coe 0).trans_le (corRate_nonneg P μ k z 0)).ne', he, EReal.coe_zero]
  refine ⟨fun a ha => ⟨corRate_nonneg P μ k z a, (hlim a ha).1, (hlim a ha).2.1⟩,
    hmono, hcv, hcont, ?_, ?_⟩
  · intro a ha
    rcases lt_or_eq_of_le ha with ha | rfl
    · exact hneg a ha
    · exact hzero
  · intro a ha
    have haA : a < A := ha.2.trans_lt (by linarith)
    exact hquad k hk z a ha.1 haA.le (hp a haA)

end FPPLattice
