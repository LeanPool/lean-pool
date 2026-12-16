/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Raw
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.GoodLevels
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith

/-! The measurable window event and selection of the first good level. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- Failure of either window comparison at the given level. -/
noncomputable def profileCostFailure (μ : PtNorm 1) (t h s a u ε C z : ℝ) : Set (Config 1) :=
  {ω | ∃ x y : Vertex 1, profileCostWindow s a x y ∧
    let l := ((y - x).1 : ℝ)
    let r := lineOffset t 0 (y - x)
    let K := profileK μ t l r
    let err := C * (z + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t
    profileCostFree μ t ω x y < (1 - ε) * K - err ∨
      (|r| ≤ u * l ∧
        ((1 + ε) * K + err < (stripTime x.1 y.1 ω x y).toReal -
          tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∨
         (1 + ε) * K + err < profileCostFree μ t ω x y))}

private theorem profileCost_measurable_failure (μ : PtNorm 1) (t h s a u ε C z : ℝ) :
    MeasurableSet (profileCostFailure μ t h s a u ε C z) := by
  classical
  let E (x y : Vertex 1) : Set (Config 1) :=
    let l := ((y - x).1 : ℝ)
    let r := lineOffset t 0 (y - x)
    let K := profileK μ t l r
    let err := C * (z + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t
    {ω | profileCostWindow s a x y ∧
      (profileCostFree μ t ω x y < (1 - ε) * K - err ∨
        (|r| ≤ u * l ∧
          ((1 + ε) * K + err < (stripTime x.1 y.1 ω x y).toReal -
            tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∨
          (1 + ε) * K + err < profileCostFree μ t ω x y)))}
  change MeasurableSet {ω | ∃ x y, ω ∈ E x y}
  rw [show {ω | ∃ x y, ω ∈ E x y} = ⋃ x, ⋃ y, E x y from by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => ?_
  let l := ((y - x).1 : ℝ)
  let r := lineOffset t 0 (y - x)
  let K := profileK μ t l r
  let err := C * (z + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t
  change MeasurableSet ({ω | profileCostWindow s a x y} ∩
    ({ω | profileCostFree μ t ω x y < (1 - ε) * K - err} ∪
      ({ω | |r| ≤ u * l} ∩
        ({ω | (1 + ε) * K + err < (stripTime x.1 y.1 ω x y).toReal -
            tangentLine μ t (deriv (slopeCost μ) t) (y - x)} ∪
          {ω | (1 + ε) * K + err < profileCostFree μ t ω x y}))))
  have hfree : Measurable fun ω => profileCostFree μ t ω x y :=
    (measurable_passageTime_real x y).sub measurable_const
  have hstrip : Measurable fun ω => (stripTime x.1 y.1 ω x y).toReal -
      tangentLine μ t (deriv (slopeCost μ) t) (y - x) :=
    ((measurable_stripTime x.1 y.1 x y).ennreal_toReal).sub measurable_const
  exact (MeasurableSet.const _).inter ((measurableSet_lt hfree measurable_const).union
    ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const hstrip).union
      (measurableSet_lt measurable_const hfree))))

/-- Pass from measurable bad events at deterministic levels to the common random level. -/
theorem profileCost_window_from_levels (P : Measure (Config 1)) (μ : PtNorm 1)
    (t h s a u ε C B : ℝ) (hBC : B ≤ C)
    (htail : ∀ n : ℕ, 1 ≤ n → P (profileCostFailure μ t h s a u ε C n) ≤
      ENNReal.ofReal (B * Real.exp (-(n : ℝ)))) :
    ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
      (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-((1 / 2) * v ^ (1 : ℝ)))))
        ∧
      ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
        s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
        (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
            C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
          (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
        (|lineOffset t 0 (y - x)| ≤ u * ((y.1 - x.1 : ℤ) : ℝ) →
          (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
            (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
          (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
            (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t) := by
  let G (n : ℕ) := (profileCostFailure μ t h s a u ε C n)ᶜ
  have hG (n : ℕ) : MeasurableSet (G n) := (profileCost_measurable_failure μ t h s a u ε C n).compl
  have htail' (n : ℕ) (hn : 1 ≤ n) : P (G n)ᶜ ≤ ENNReal.ofReal (B * Real.exp (-(1 * (n : ℝ) ^ (1 :
    ℝ)))) := by
    simpa only [G, compl_compl, Real.rpow_one, one_mul] using htail n hn
  obtain ⟨Z, hZ, hZ₁, hZtail, hZgood⟩ := profileCost_exists_good_level P G hG
    (c := 1) (θ := 1) one_pos one_pos htail'
  refine ⟨fun ω => (Z ω : ℝ), (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hZ,
    fun ω => by change 1 ≤ (Z ω : ℝ); exact_mod_cast hZ₁ ω, ?_, ?_⟩
  · intro v hv
    refine (hZtail v hv).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Real.rpow_one, one_mul]
    exact mul_le_mul_of_nonneg_right hBC (Real.exp_pos _).le
  · filter_upwards [hZgood] with ω hω x y hx hy hl hl'
    have hwin : profileCostWindow s a x y := ⟨hx, hy, hl, hl'⟩
    change ω ∉ profileCostFailure μ t h s a u ε (C : ℝ) (Z ω) at hω
    constructor
    · by_contra! hbad
      exact hω ⟨x, y, hwin, Or.inl hbad⟩
    · intro hnear
      constructor
      · by_contra! hbad
        exact hω ⟨x, y, hwin, Or.inr ⟨hnear, Or.inl hbad⟩⟩
      · by_contra! hbad
        exact hω ⟨x, y, hwin, Or.inr ⟨hnear, Or.inr hbad⟩⟩

end FPPCurvature
