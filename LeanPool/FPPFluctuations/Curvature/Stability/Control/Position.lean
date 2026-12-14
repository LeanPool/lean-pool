/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Rectangle covers and deterministic position and subwalk bounds for pl:2787. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators
open CurvatureVariance.Infra.FPP

namespace FPPCurvature

/-- Failure of the all-walk estimate in one rectangle, with the selected endpoint in the box. -/
@[expose] def visitControlBadRect (μ : PtNorm 1) (t m a b v c C : ℝ) (final : Bool) :
    Set (Config 1) :=
  {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
    let z := if final then y else x
    a ≤ z.1 ∧ (z.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ b + scaleW μ m t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω π <
      c * |lineOffset t 0 (y - x)| / scaleR μ m t +
      c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
      C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t}

private theorem visitControl_grid_index {u a m L : ℝ} (hm : 0 < m)
    (hu : a ≤ u) (hu' : u ≤ a + L * m) :
    ∃ i : Fin (⌊L⌋₊ + 1), a + (i.val : ℝ) * m ≤ u ∧ u ≤ a + (i.val : ℝ) * m + m := by
  let r := (u - a) / m
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hu) hm.le
  have hrL : r ≤ L := (div_le_iff₀ hm).mpr (by linarith)
  refine ⟨⟨⌊r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hrL)⟩, ?_, ?_⟩
  · have h := (le_div_iff₀ hm).mp (Nat.floor_le hr)
    linarith
  · have h := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one r)
    linarith

theorem visitControl_offset_sub (t h : ℝ) (x y : Vertex 1) :
    lineOffset t 0 (y - x) = lineOffset t h y - lineOffset t h x := by
  simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem visitControl_reducedCost_append (μ : PtNorm 1) (t p : ℝ) (ω : Config 1)
    {x y z : Vertex 1} (q : (latticeGraph 1).Walk x y) (r : (latticeGraph 1).Walk y z) :
    reducedCost μ t p ω (q.append r) = reducedCost μ t p ω q + reducedCost μ t p ω r := by
  simp only [reducedCost, walkCost_append, NNReal.coe_add, tangentLine,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

/-- A union bound over the grid, with the lower bound available from either covered endpoint. -/
theorem visitControl_grid (P : Measure (Config 1)) (μ : PtNorm 1)
    {t m a b L B v c C : ℝ} (hm : 0 < m) (hQ : 0 < scaleR μ m t)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C)
    (hrect : ∀ a' b' final, P (visitControlBadRect μ t m a' b' v c C final) ≤
      ENNReal.ofReal (C * Real.exp (-(c * v)))) :
    ∃ E : Set (Config 1),
      P E ≤ ENNReal.ofReal (2 * (L + 1) * (B + 1) * C * Real.exp (-(c * v))) ∧
      ∀ ω ∉ E, ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y) (final : Bool),
        let z := if final then y else x
        a ≤ z.1 → (z.1 : ℝ) ≤ a + L * m →
        b ≤ lineOffset t 0 z → lineOffset t 0 z ≤ b + B * scaleW μ m t →
        ∀ d : ℝ, (y.1 : ℝ) - x.1 ≤ d * m → 0 ≤ d →
        c * |lineOffset t 0 (y - x)| / scaleR μ m t - C * (v + d) * scaleR μ m t ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  classical
  let I := Fin (⌊L⌋₊ + 1) × Fin (⌊B⌋₊ + 1) × Bool
  let E' : I → Set (Config 1) := fun i =>
    visitControlBadRect μ t m (a + (i.1.val : ℝ) * m)
      (b + (i.2.1.val : ℝ) * scaleW μ m t) v c C i.2.2
  refine ⟨⋃ i, E' i, ?_, ?_⟩
  · calc
      P (⋃ i, E' i) ≤ ∑ i, P (E' i) := measure_iUnion_fintype_le P E'
      _ ≤ ∑ _i : I, ENNReal.ofReal (C * Real.exp (-(c * v))) :=
        Finset.sum_le_sum fun i _ => hrect _ _ i.2.2
      _ = ENNReal.ofReal
          (((⌊L⌋₊ : ℝ) + 1) * (((⌊B⌋₊ : ℝ) + 1) * 2) * (C * Real.exp (-(c * v)))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp [I]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (L + 1) * ((B + 1) * 2) * (C * Real.exp (-(c * v))) := by
            gcongr <;> first | exact Nat.floor_le hL | exact Nat.floor_le hB
          _ = _ := by ring
  · intro ω hω x y π final z hz₁ hz₂ hz₃ hz₄ d hd hd₀
    have hW : 0 < scaleW μ m t := by unfold scaleW; positivity
    obtain ⟨i, hi₁, hi₂⟩ := visitControl_grid_index hm hz₁ hz₂
    obtain ⟨j, hj₁, hj₂⟩ := visitControl_grid_index hW hz₃ hz₄
    have hbad : ω ∉ E' (i, j, final) := fun hh => hω (mem_iUnion.mpr ⟨_, hh⟩)
    have hlow : _ ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π :=
      le_of_not_gt fun hlt => hbad ⟨x, y, π, hi₁, hi₂, hj₁, hj₂, hlt⟩
    have hd' : max ((y - x).1 : ℝ) 0 / m ≤ d := by
      apply (div_le_iff₀ hm).2
      rw [max_le_iff, Prod.fst_sub, Int.cast_sub]
      exact ⟨hd, mul_nonneg hd₀ hm.le⟩
    have hp : 0 ≤ c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t := by positivity
    have hc' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left hd' v) hC.le) hQ.le
    linarith only [hlow, hp, hc']

/-- The two outer pieces control the position and cost of the middle of a walk. -/
theorem visitControl_position_and_subwalk (μ : PtNorm 1) (ω : Config 1)
    {t h a n H c C : ℝ} (hQ : 0 < scaleR μ n t) (hH : 1 ≤ H) (hc : 0 < c)
    (hC : 0 < C) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    (hx : |lineOffset t h x| ≤ H * scaleW μ n t)
    (hπ : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t)
    (hstart : ∀ (u : Vertex 1) (p : (latticeGraph 1).Walk x u), a ≤ u.1 → (u.1 : ℝ) ≤ a + n →
      c * |lineOffset t h u - lineOffset t h x| / scaleR μ n t - C * (H + 1) * scaleR μ n t ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p)
    (hend : ∀ (v : Vertex 1) (r : (latticeGraph 1).Walk v y), a ≤ v.1 → (v.1 : ℝ) ≤ a + n →
      c * |lineOffset t h y - lineOffset t h v| / scaleR μ n t - C * (H + 1) * scaleR μ n t ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω r) :
    (∀ z ∈ π.support, a ≤ z.1 → (z.1 : ℝ) ≤ a + n →
      |lineOffset t h z| ≤ (1 + (1 + 4 * C) / c) * H * scaleW μ n t) ∧
    (∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
        (r : (latticeGraph 1).Walk v y), π = p.append (q.append r) →
        a ≤ u.1 → (u.1 : ℝ) ≤ a + n → a ≤ v.1 → (v.1 : ℝ) ≤ a + n →
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ (1 + 4 * C) * H * scaleR μ n t) := by
  let Q := scaleR μ n t
  let cost := fun {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) =>
    reducedCost μ t (deriv (slopeCost μ) t) ω p
  have hbudget : H * Q + 2 * (C * (H + 1) * Q) ≤ (1 + 4 * C) * H * Q := by
    have h := mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hH)) hQ.le
    nlinarith only [h]
  have hdrop (d : ℝ) : 0 ≤ c * |d| / Q := by positivity
  constructor
  · intro z hz hza hzn
    obtain ⟨p, r, heq⟩ := Walk.mem_support_iff_exists_append.mp hz
    have hs := hstart z p hza hzn
    have he := hend z r hza hzn
    rw [heq, visitControl_reducedCost_append] at hπ
    have hd : c * |lineOffset t h z - lineOffset t h x| / Q ≤ (1 + 4 * C) * H * Q := by
      have hh := hdrop (lineOffset t h y - lineOffset t h z)
      change cost p + cost r ≤ H * Q at hπ
      change c * |lineOffset t h z - lineOffset t h x| / Q - C * (H + 1) * Q ≤ cost p at hs
      change c * |lineOffset t h y - lineOffset t h z| / Q - C * (H + 1) * Q ≤ cost r at he
      linarith only [hs, he, hπ, hh, hbudget]
    have hd' : |lineOffset t h z - lineOffset t h x| ≤ (1 + 4 * C) / c * H * scaleW μ n t := by
      calc
        _ ≤ ((1 + 4 * C) * H * Q * Q) / c := (le_div_iff₀ hc).2 (by
          rw [mul_comm _ c]
          exact (div_le_iff₀ hQ).mp hd)
        _ = _ := by
          unfold scaleW
          change _ = (1 + 4 * C) / c * H * Q ^ 2
          ring
    calc
      _ ≤ |lineOffset t h z - lineOffset t h x| + |lineOffset t h x| := by
        simpa only [sub_add_cancel] using
          abs_add_le (lineOffset t h z - lineOffset t h x) (lineOffset t h x)
      _ ≤ _ := by linarith only [hd', hx]
  · intro u v p q r heq hua hun hva hvn
    rw [heq, visitControl_reducedCost_append, visitControl_reducedCost_append] at hπ
    have hs := hstart u p hua hun
    have he := hend v r hva hvn
    have hxd := hdrop (lineOffset t h u - lineOffset t h x)
    have hyd := hdrop (lineOffset t h y - lineOffset t h v)
    change cost p + (cost q + cost r) ≤ H * Q at hπ
    change c * |lineOffset t h u - lineOffset t h x| / Q - C * (H + 1) * Q ≤ cost p at hs
    change c * |lineOffset t h y - lineOffset t h v| / Q - C * (H + 1) * Q ≤ cost r at he
    change cost q ≤ (1 + 4 * C) * H * Q
    linarith only [hs, he, hπ, hxd, hyd, hbudget]

end FPPCurvature
