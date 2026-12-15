/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.BadPieces
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry

/-! Reflection and reversal exchange the terminal and initial rectangles. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- Violation of the lower bound with the last site in a fixed rectangle. -/
noncomputable def allWalkTerminalFailure (μ : PtNorm 1) (t m a b c C v : ℝ) : Set (Config 1) :=
  {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
    (y.1 : ℝ) ∈ Icc a (a + m) ∧
    regTransverse t 0 y ∈ Icc b (b + scaleR μ m t ^ 2) ∧
    regStopCost μ t (deriv (slopeCost μ) t) ω p <
      c * |regTransverse t x y| / scaleR μ m t +
      c * (max (-regStopDx x y) 0 / m) * scaleR μ m t -
      C * (v + max (regStopDx x y) 0 / m) * scaleR μ m t}

private noncomputable def allWalkCostTest (μ : PtNorm 1) (t m c C v : ℝ) (x y : Vertex 1) : ℝ :=
  regLinear μ t (deriv (slopeCost μ) t) x y +
    (c * |regTransverse t x y| / scaleR μ m t +
      c * (max (-regStopDx x y) 0 / m) * scaleR μ m t -
      C * (v + max (regStopDx x y) 0 / m) * scaleR μ m t)

private theorem allWalk_mem_failure_iff (μ : PtNorm 1) (t m a b c C v : ℝ) (ω : Config 1) :
    ω ∈ allWalkFailure μ t m a b c C v ↔
      ∃ x y : Vertex 1, (x.1 : ℝ) ∈ Icc a (a + m) ∧
        regTransverse t 0 x ∈ Icc b (b + scaleR μ m t ^ 2) ∧
        (passageTime ω x y : ℝ) < allWalkCostTest μ t m c C v x y := by
  constructor
  · rintro ⟨x, y, p, hx, ht, hp⟩
    exact ⟨x, y, hx, ht, (regLow_exists_walkCost_lt_iff ω x y _).mp
      ⟨p, by dsimp [regStopCost] at hp; dsimp [allWalkCostTest]; linarith only [hp]⟩⟩
  · rintro ⟨x, y, hx, ht, hp⟩
    obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff ω x y _).mpr hp
    exact ⟨x, y, p, hx, ht, by dsimp [allWalkCostTest] at hp; dsimp [regStopCost]; linarith only
      [hp]⟩

private theorem allWalk_mem_terminal_iff (μ : PtNorm 1) (t m a b c C v : ℝ) (ω : Config 1) :
    ω ∈ allWalkTerminalFailure μ t m a b c C v ↔
      ∃ x y : Vertex 1, (y.1 : ℝ) ∈ Icc a (a + m) ∧
        regTransverse t 0 y ∈ Icc b (b + scaleR μ m t ^ 2) ∧
        (passageTime ω x y : ℝ) < allWalkCostTest μ t m c C v x y := by
  constructor
  · rintro ⟨x, y, p, hx, ht, hp⟩
    exact ⟨x, y, hx, ht, (regLow_exists_walkCost_lt_iff ω x y _).mp
      ⟨p, by dsimp [regStopCost] at hp; dsimp [allWalkCostTest]; linarith only [hp]⟩⟩
  · rintro ⟨x, y, hx, ht, hp⟩
    obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff ω x y _).mpr hp
    exact ⟨x, y, p, hx, ht, by dsimp [allWalkCostTest] at hp; dsimp [regStopCost]; linarith only
      [hp]⟩

private theorem allWalk_measurable_failure (μ : PtNorm 1) (t m a b c C v : ℝ) :
    MeasurableSet (allWalkFailure μ t m a b c C v) := by
  rw [show allWalkFailure μ t m a b c C v =
    ⋃ (x : Vertex 1) (y : Vertex 1), {ω : Config 1 | (x.1 : ℝ) ∈ Icc a (a + m) ∧
      regTransverse t 0 x ∈ Icc b (b + scaleR μ m t ^ 2) ∧
      (passageTime ω x y : ℝ) < allWalkCostTest μ t m c C v x y} by
      ext ω
      rw [allWalk_mem_failure_iff, mem_iUnion]
      simp only [mem_iUnion, mem_ofPred_eq]]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt (measurable_passageTime_real x y) measurable_const))

theorem allWalk_measure_terminal_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t m a b c C v : ℝ) :
    P (allWalkTerminalFailure μ t m a b c C v) =
      P (allWalkFailure μ t m (-a - m) (-b - scaleR μ m t ^ 2) c C v) := by
  let s : Option (Fin 1) → ℤ := fun _ => -1
  let Φ := signedPermIso (σ := Equiv.refl _) (s := s) (fun _ => Or.inr rfl)
  have hΦ (x : Vertex 1) : Φ x = -x := by
    apply vertexCoord_injective
    funext j
    rw [show vertexCoord (Φ x) j = (-1 : ℤ) * vertexCoord x j from
      congrFun (vertexCoord_signedPerm _ _ _) j]
    cases j <;> simp [vertexCoord]
  have hcost (x y : Vertex 1) :
      allWalkCostTest μ t m c C v (-y) (-x) = allWalkCostTest μ t m c C v x y := by
    have hdx : regStopDx (-y) (-x) = regStopDx x y := by
      simp only [regStopDx, Prod.fst_neg, Int.cast_neg]
      ring
    have htr : regTransverse t (-y) (-x) = regTransverse t x y := by
      rw [regLocal_transverse_neg]
      unfold regTransverse
      ring
    simp only [allWalkCostTest, regLocal_linear_eq, hdx, htr, Prod.fst_neg, Int.cast_neg]
    ring
  have hrect (x : Vertex 1) :
      (((-x).1 : ℝ) ∈ Icc (-a - m) (-a - m + m) ∧
        regTransverse t 0 (-x) ∈ Icc (-b - scaleR μ m t ^ 2)
          (-b - scaleR μ m t ^ 2 + scaleR μ m t ^ 2)) ↔
      ((x.1 : ℝ) ∈ Icc a (a + m) ∧ regTransverse t 0 x ∈ Icc b (b + scaleR μ m t ^ 2)) := by
    have htr := regLocal_transverse_neg t 0 x
    rw [neg_zero] at htr
    simp only [Prod.fst_neg, Int.cast_neg, htr, mem_Icc]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
      exact ⟨⟨by linarith only [h₂], by linarith only [h₁]⟩,
        by linarith only [h₄], by linarith only [h₃]⟩
  have he : allWalkTerminalFailure μ t m a b c C v =
      transport Φ ⁻¹' allWalkFailure μ t m (-a - m) (-b - scaleR μ m t ^ 2) c C v := by
    ext ω
    rw [mem_preimage, allWalk_mem_terminal_iff, allWalk_mem_failure_iff]
    have htime (x y : Vertex 1) :
        passageTime (transport Φ ω) (-y) (-x) = passageTime ω x y := by
      rw [passageTime_transport, hΦ, hΦ, neg_neg, neg_neg, passageTime_symm]
    constructor
    · rintro ⟨x, y, hx, hy, hp⟩
      obtain ⟨hx', hy'⟩ := (hrect y).2 ⟨hx, hy⟩
      exact ⟨-y, -x, hx', hy', by rwa [htime, hcost]⟩
    · rintro ⟨x, y, hx, hy, hp⟩
      obtain ⟨y', rfl⟩ := neg_surjective x
      obtain ⟨x', rfl⟩ := neg_surjective y
      obtain ⟨hx', hy'⟩ := (hrect y').1 ⟨hx, hy⟩
      exact ⟨x', y', hx', hy', by rwa [htime, hcost] at hp⟩
  rw [he]
  exact (IsIIDWeights.measurePreserving_transport hP Φ).measure_preimage
    (allWalk_measurable_failure μ t m _ _ c C v).nullMeasurableSet

end FPPCurvature
