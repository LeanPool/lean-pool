/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Positive association and translation for free passage-time events. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- Event that the unrestricted passage time from `x` to `y` is at most `t`. -/
def corFreeEvent (x y : Vertex 1) (t : ℝ) : Set (Config 1) :=
  {ω | (passageTime ω x y : ℝ) ≤ t}

theorem corFreeEvent_measurable (x y : Vertex 1) (t : ℝ) :
    MeasurableSet (corFreeEvent x y t) :=
  measurableSet_le (measurable_passageTime_real x y) measurable_const

theorem corFreeEvent_mono (x y : Vertex 1) : Monotone (corFreeEvent x y) :=
  fun _ _ h _ hw => hw.trans h

private theorem corRate_walkCost_le {ω ξ : Config 1} (h : ω ≤ ξ) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) : walkCost ω γ ≤ walkCost ξ γ := by
  induction γ with
  | nil => exact le_rfl
  | cons d p ih => simpa only [walkCost_cons] using add_le_add (h _) ih

private theorem corFreeEvent_lower (x y : Vertex 1) (t : ℝ) :
    IsLowerSet (corFreeEvent x y t) := by
  intro ξ ω h hξ
  have := nonempty_walk x y
  have hp : passageTime ω x y ≤ passageTime ξ x y := by
    change passageTime ω x y ≤ ⨅ p : (latticeGraph 1).Walk x y, walkCost ξ p
    exact le_ciInf fun p => (passageTime_le_walkCost ω p).trans (corRate_walkCost_le h p)
  exact (NNReal.coe_le_coe.mpr hp).trans hξ

private theorem corFreeEvent_translate_measure {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (x y : Vertex 1) (t : ℝ) :
    P (corFreeEvent x (y + x) t) = P (corFreeEvent 0 y t) := by
  have he : translate x ⁻¹' corFreeEvent 0 y t = corFreeEvent x (y + x) t := by
    ext ω
    simp only [mem_preimage, corFreeEvent, mem_ofPred_eq, passageTime_translate, zero_add]
  rw [← he]
  exact (IsIIDWeights.measurePreserving_translate hP x).measure_preimage
    (corFreeEvent_measurable 0 y t).nullMeasurableSet

theorem corFreeEvent_measure_mul_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (x y : Vertex 1) (s t : ℝ) :
    P (corFreeEvent 0 x s) * P (corFreeEvent 0 y t) ≤ P (corFreeEvent 0 (x + y) (s + t)) := by
  rw [← corFreeEvent_translate_measure hP x y t]
  refine (measure_mul_measure_le_measure_inter_of_isLowerSet hP
    (corFreeEvent_lower 0 x s) (corFreeEvent_lower x (y + x) t)
    (corFreeEvent_measurable 0 x s) (corFreeEvent_measurable x (y + x) t)).trans
    (measure_mono ?_)
  rintro ω ⟨h₁, h₂⟩
  rw [add_comm y x] at h₂
  have h : (passageTime ω 0 (x + y) : ℝ) ≤
      (passageTime ω 0 x : ℝ) + (passageTime ω x (x + y) : ℝ) := by
    exact_mod_cast passageTime_triangle ω 0 x (x + y)
  exact h.trans (add_le_add h₁ h₂)

/-- Negative log probability of a fast unrestricted passage along `z`. -/
noncomputable def corFreeCost (P : Measure (Config 1)) (z : Vertex 1) (t : ℝ) (n : ℕ) :
    EReal :=
  -ENNReal.log (P (corFreeEvent 0 (n • z) ((n : ℝ) * t)))

theorem corFreeCost_nonneg (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (z : Vertex 1) (t : ℝ) (n : ℕ) : 0 ≤ corFreeCost P z t n := by
  rw [corFreeCost, EReal.le_neg, neg_zero]
  exact ENNReal.log_le_zero_iff.mpr (prob_le_one)

theorem corFreeCost_concat {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (z : Vertex 1) (n m : ℕ)
    (s t u : ℝ) (hu : (n : ℝ) * s + m * t ≤ ((n + m : ℕ) : ℝ) * u) :
    corFreeCost P z u (n + m) ≤ corFreeCost P z s n + corFreeCost P z t m := by
  have h := (corFreeEvent_measure_mul_le hP (n • z) (m • z) (n * s) (m * t)).trans
    (measure_mono (corFreeEvent_mono _ _ hu))
  rw [← add_nsmul] at h
  have hlog := ENNReal.log_monotone h
  rw [ENNReal.log_mul_add] at hlog
  have hfinite (A : Set (Config 1)) : ENNReal.log (P A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : (0 : EReal) ≠ ⊤)
      (ENNReal.log_le_zero_iff.mpr prob_le_one)
  have he := EReal.neg_add
    (Or.inr (hfinite (corFreeEvent 0 (m • z) (m * t))))
    (Or.inl (hfinite (corFreeEvent 0 (n • z) (n * s))))
  simpa only [corFreeCost, he, sub_eq_add_neg] using EReal.neg_le_neg_iff.mpr hlog

theorem corRateTerm_eq_freeCost (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ) (n : ℕ) :
    corRateTerm P μ k z a n =
      corFreeCost P z.val (μ.val (point z.val) - a * corRadius k z.val) (n + 1) /
        (((n + 1 : ℝ) * corRadius k z.val : ℝ) : EReal) := by
  simp only [corRateTerm, corFreeCost, corFreeEvent, Nat.cast_add, Nat.cast_one]

end FPPLattice
