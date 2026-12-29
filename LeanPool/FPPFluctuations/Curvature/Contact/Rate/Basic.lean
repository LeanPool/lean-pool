/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Strict.Useful
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorRate
import LeanPool.FPPFluctuations.Lattice.CorRate.Positive

/-! Local bounds on the lower-deviation rate for useful laws (pl:503–506). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem corRate_exists_positive_budget_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1))
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ aMax : ℝ, 0 < aMax ∧ ∃ q : ℝ≥0∞, 0 < q ∧
      ∀ (k : ℤ), |k| ≤ 1 → ∀ (z : Vertex 1) (a : ℝ), a < aMax → ∀ n : ℕ,
        q ^ (3 * corRadius k z * n) ≤
          P (corFreeEvent 0 (n • z) ((n : ℝ) * (μ.val (point z) - a * corRadius k z))) :=
  corRate_exists_positive_budget F (exists_gap_of_useful F hU) P hP μ hμ

theorem corRate_properties_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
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
        (∀ a ∈ Icc 0 (aMax / 2), c * a ^ 2 ≤ (corRate P μ k z a).toReal) :=
  corRate_properties F hU.exp_moment hU.assumptionW.2 (exists_gap_of_useful F hU) P hP μ hμ

private theorem corRateTerm_le_of_power_budget (P : Measure (Config 1)) (μ : PtNorm 1)
    (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ) (n : ℕ) {q : ℝ≥0∞}
    (hq : 0 < q) (hqOne : q ≤ 1)
    (hprob : q ^ (3 * corRadius k z.val * (n + 1)) ≤
      P (corFreeEvent 0 ((n + 1) • z.val)
        (((n + 1 : ℕ) : ℝ) * (μ.val (point z.val) - a * corRadius k z.val)))) :
    corRateTerm P μ k z a n ≤ ((3 * (-ENNReal.log q).toReal : ℝ) : EReal) := by
  let d : ℝ := (n + 1 : ℝ) * corRadius k z.val
  have hd : 0 < d := mul_pos (by positivity) (by exact_mod_cast corRadius_pos k z.property)
  have hlogTop : ENNReal.log q ≠ ⊤ :=
    ((ENNReal.log_le_zero_iff.mpr hqOne).trans_lt (EReal.coe_lt_top 0)).ne
  have hlogBot : ENNReal.log q ≠ ⊥ := (ENNReal.bot_lt_log_iff.mpr hq).ne'
  have hlog := EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone hprob)
  rw [ENNReal.log_pow, EReal.mul_comm, ← EReal.neg_mul, EReal.mul_comm,
    ← EReal.coe_toReal (x := -ENNReal.log q) (by simpa using hlogBot) (by simpa using hlogTop)]
    at hlog
  rw [corRateTerm_eq_freeCost]
  change corFreeCost P z.val _ (n + 1) / (d : EReal) ≤ _
  apply (EReal.div_le_iff_le_mul (by exact_mod_cast hd) (EReal.coe_ne_top d)).2
  rw [← EReal.coe_mul]
  have hcast : ((3 * corRadius k z.val * (n + 1) : ℕ) : ℝ) = d * 3 := by
    push_cast
    dsimp [d]
    ring
  rw [← EReal.coe_natCast, ← EReal.coe_mul, hcast, mul_assoc] at hlog
  exact hlog

/-- Uniform linear bound near `0` (pl:503–505). -/
theorem exists_corRate_le_linear_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a₀ Λ : ℝ, 0 < a₀ ∧ 0 ≤ Λ ∧ ∀ (k : ℤ), |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
      ∀ a : ℝ, 0 ≤ a → a ≤ a₀ → corRate P μ k z a ≤ ((Λ * a : ℝ) : EReal) := by
  obtain ⟨A, hA, q, hq, hprob⟩ := corRate_exists_positive_budget_of_useful F hU P hP μ hμ
  obtain ⟨B, _, hB, _, hprops⟩ := corRate_properties_of_useful F hU P hP μ hμ
  let p := min q 1
  have hp : 0 < p := lt_min hq zero_lt_one
  have hpOne : p ≤ 1 := min_le_right _ _
  let C : ℝ := 3 * (-ENNReal.log p).toReal
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (EReal.toReal_nonneg (by
      rw [EReal.le_neg, neg_zero]
      exact ENNReal.log_le_zero_iff.mpr hpOne))
  let a₀ := min A B / 2
  have ha₀ : 0 < a₀ := half_pos (lt_min hA hB)
  have haA : a₀ < A := (half_lt_self (lt_min hA hB)).trans_le (min_le_left _ _)
  have haB : a₀ < B := (half_lt_self (lt_min hA hB)).trans_le (min_le_right _ _)
  refine ⟨a₀, C / a₀, ha₀, div_nonneg hC ha₀.le, fun k hk z a ha haa₀ => ?_⟩
  have hrate : corRate P μ k z a₀ ≤ (C : EReal) :=
    (iInf_le (corRateTerm P μ k z a₀) 0).trans
      (corRateTerm_le_of_power_budget P μ k z a₀ 0 hp hpOne
        ((pow_le_pow_left (min_le_left q 1) _).trans (hprob k hk z.val a₀ haA 1)))
  obtain ⟨hfinite, _, hconv, _, hzero, _⟩ := hprops k hk z
  have hbot (x : ℝ) (hx : x < B) : corRate P μ k z x ≠ ⊥ :=
    ((EReal.bot_lt_coe 0).trans_le (hfinite x hx).1).ne'
  have hbound : (corRate P μ k z a₀).toReal ≤ C :=
    EReal.toReal_le_toReal hrate (hbot a₀ haB) (EReal.coe_ne_top C)
  let t := a / a₀
  have ht : 0 ≤ t := div_nonneg ha ha₀.le
  have htOne : t ≤ 1 := (div_le_one ha₀).2 haa₀
  have hta : t * a₀ = a := div_mul_cancel₀ _ ha₀.ne'
  have hline := hconv.2 (x := 0) (y := a₀) (mem_Iio.mpr hB) (mem_Iio.mpr haB)
    (sub_nonneg.mpr htOne) ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, hta, hzero 0 le_rfl, EReal.toReal_zero] at hline
  rw [← EReal.coe_toReal (hfinite a (haa₀.trans_lt haB)).2.1.ne (hbot a (haa₀.trans_lt haB))]
  apply EReal.coe_le_coe_iff.mpr
  simpa only [t, div_mul_eq_mul_div, mul_comm a C] using
    hline.trans (mul_le_mul_of_nonneg_left hbound ht)

end FPPCurvature
