/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Mean
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import LeanPool.FPPFluctuations.Lattice.ScTight.Representative
import LeanPool.FPPFluctuations.Lattice.ScLim

/-! Uniform Lipschitz bounds for the penalized fields and their limiting law. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)

theorem sc_bal_limit_lipschitz_penalized (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (f : Plane → ℝ)
    (hrep : ∀ z, b.penalized μ 0 N φ ω z = (f z : EReal))
    (L : ℝ≥0) (hd : ∀ i u, DifferentiableAt ℝ (φ i) u)
    (hL : ∀ i u, |deriv (φ i) u| ≤ (L : ℝ)) :
    ∀ z z', |f z - f z'| ≤ (L : ℝ) * (|z 0 - z' 0| + |z 1 - z' 1|) := by
  intro x y
  have honedir (z z' : Plane) : f z - f z' ≤ (L : ℝ) * (|z 0 - z' 0| + |z 1 - z' 1|) := by
    let B := (L : ℝ) * (|z 0 - z' 0| + |z 1 - z' 1|)
    have hcomp (i : Fin 2) (u : ℝ) :
        φ i (u - z i) - φ i (u - z' i) ≤ (L : ℝ) * |z i - z' i| := by
      have hh := sc_tight_penalty_lipschitz (hd i) (hL i) (u - z i) (u - z' i)
      rw [show (u - z i) - (u - z' i) = -(z i - z' i) by ring, abs_neg] at hh
      exact (le_abs_self _).trans hh
    have h : ((f z - B : ℝ) : EReal) ≤ (f z' : EReal) := by
      rw [← hrep z']
      refine le_iInf₂ fun i k => ?_
      have he : (f z : EReal) ≤ b.penaltyPair μ 0 N φ ω z i k := by
        rw [← hrep z]
        exact iInf_le_of_le i (iInf_le _ k)
      rw [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg]
      refine (add_le_add_left he _).trans ?_
      simp only [← EReal.coe_neg, ScStripFrame.penaltyPair, add_assoc,
        ← EReal.coe_add]
      apply add_le_add_right
      rw [EReal.coe_le_coe_iff]
      dsimp only [B]
      rw [mul_add]
      linarith only [hcomp 0 (b.startHeight μ i), hcomp 1 (b.endHeight μ N k)]
    exact sub_le_comm.mp (EReal.coe_le_coe_iff.mp h)
  apply abs_le.mpr
  have h := honedir y x
  rw [abs_sub_comm (y 0), abs_sub_comm (y 1)] at h
  exact ⟨by linarith only [h], honedir x y⟩

theorem sc_bal_limit_axis_bound_ae (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 Λ)) (L : ℝ≥0)
    (hLip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ x y : Plane,
      |U j ω x - U j ω y| ≤ (L : ℝ) * (|x 0 - y 0| + |x 1 - y 1|)) :
    ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ x y : Plane,
      |f x - f y| ≤ (L : ℝ) * (|x 0 - y 0| + |x 1 - y 1|) := by
  let S := {f : Field | ∀ x y : Plane, |f x - f y| ≤ (L : ℝ) * (|x 0 - y 0| + |x 1 - y 1|)}
  have hS : IsClosed S := by
    rw [show S = (⋂ x : Plane, ⋂ y : Plane, {f : Field |
      |f x - f y| ≤ (L : ℝ) * (|x 0 - y 0| + |x 1 - y 1|)}) by ext f; simp [S]]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((sc_bal_limit_eval_continuous x).sub (sc_bal_limit_eval_continuous y)).abs
        continuous_const
  apply sc_ae_closed_of_law_limit _ Λ hlim S hS
  filter_upwards [hLip] with j hj
  change ∀ᵐ f ∂Measure.map (U j) P, f ∈ S
  exact (ae_map_iff (hU j).aemeasurable hS.measurableSet).mpr hj

theorem sc_bal_limit_lipschitz_of_axis_bound (f : Plane → ℝ) (L : ℝ≥0)
    (h : ∀ x y : Plane, |f x - f y| ≤ (L : ℝ) * (|x 0 - y 0| + |x 1 - y 1|)) :
    LipschitzWith (2 * L) f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
  apply (h x y).trans
  rw [mul_comm (2 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  have hb (i : Fin 2) : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) i
  linarith only [hb 0, hb 1]

theorem sc_bal_limit_differentiable_ae (Λ : ProbabilityMeasure Field) (K : ℝ≥0)
    (hLip : ∀ᵐ (f : Field) ∂(Λ : Measure Field), LipschitzWith K (f : Plane → ℝ)) :
    ∀ᵐ (z : Plane) ∂(volume : Measure Plane), ∀ᵐ (f : Field) ∂(Λ : Measure Field),
      DifferentiableAt ℝ (f : Plane → ℝ) z := by
  classical
  let S := {f : Field | LipschitzWith K (f : Plane → ℝ)}
  have hS : IsClosed S :=
    (isClosed_setOfPred_lipschitzWith K).preimage
      (continuous_pi fun x => sc_bal_limit_eval_continuous x)
  let g (f : Field) : Field := if f ∈ S then f else ContinuousMap.const _ 0
  have hg : Measurable g := measurable_id.ite hS.measurableSet measurable_const
  have h := ae_ae_differentiableAt_of_lipschitzWith (Λ : Measure Field)
    (fun f => (g f : Plane → ℝ))
    ((continuous_eval : Continuous fun fx : Field × Plane => fx.1 fx.2).measurable.comp
      ((hg.comp measurable_fst).prodMk measurable_snd)) K (fun f => by
        by_cases hf : f ∈ S
        · simpa only [g, ite_eq_left hf] using (show LipschitzWith K (f : Plane → ℝ) from hf)
        · simp only [g, ite_eq_right hf, ContinuousMap.coe_const]
          exact LipschitzWith.const' 0)
  filter_upwards [h] with z hz
  filter_upwards [hz, hLip] with f hf hL
  simpa only [g, ite_eq_left (show f ∈ S from hL)] using hf

end FPPLattice
