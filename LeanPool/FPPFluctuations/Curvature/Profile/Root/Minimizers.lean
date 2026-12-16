/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Ring

/-! Replacement of ordered subwalks of the three rooted minimizers. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

/-- A rooted tilted strip minimizer or a fixed endpoint geodesic in the strip or plane. -/
def IsProfileRootMinimizer (μ : PtNorm 1) (t : ℝ) (N : ℕ) {j : ℤ} (ω : Config 1)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)) : Prop :=
  (IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx N j) =
      (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
    (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
      ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
    (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))

theorem profileRoot_vtx_origin : vtx 0 0 = (0 : Vertex 1) := rfl

theorem profileRoot_tangent_add (μ : PtNorm 1) (t p : ℝ) (x y z : Vertex 1) :
    tangentLine μ t p (z - x) =
      tangentLine μ t p (y - x) + tangentLine μ t p (z - y) := by
  simp only [tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem profileRoot_reducedCost_take_add_drop (μ : PtNorm 1) (t p : ℝ)
    (ω : Config 1) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (i : ℕ) :
    reducedCost μ t p ω (π.take i) + reducedCost μ t p ω (π.drop i) =
      reducedCost μ t p ω π := by
  have hc := congrArg (fun w : ℝ≥0 => (w : ℝ)) (walkCost_take_add_drop ω π i)
  simp only [NNReal.coe_add] at hc
  simp only [reducedCost, profileRoot_tangent_add μ t p x (π.getVert i) y]
  linarith only [hc]

theorem profileRoot_strip_drop {a b : ℤ} {x y : Vertex 1} {π : (latticeGraph 1).Walk x y}
    (hπ : IsStripWalk a b π) (i : ℕ) : IsStripWalk a b (π.drop i) := by
  intro d hd
  apply hπ d
  rw [Walk.darts_drop] at hd
  exact List.mem_of_mem_drop hd

theorem profileRoot_strip_take {a b : ℤ} {x y : Vertex 1} {π : (latticeGraph 1).Walk x y}
    (hπ : IsStripWalk a b π) (i : ℕ) : IsStripWalk a b (π.take i) := by
  intro d hd
  apply hπ d
  rw [Walk.darts_take] at hd
  exact List.mem_of_mem_take hd

/-- A prefix can be replaced by any strip walk to the same vertex. -/
theorem profileRoot_prefix_le (μ : PtNorm 1) (t : ℝ) (N : ℕ) {j : ℤ}
    (ω : Config 1) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j))
    (hπ : IsProfileRootMinimizer μ t N ω π)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω)
    (i : ℕ) (ρ : (latticeGraph 1).Walk (vtx 0 0) (π.getVert i))
    (hρ : IsStripWalk 0 N ρ) :
    walkCost ω (π.take i) ≤ walkCost ω ρ := by
  have hc := walkCost_take_add_drop ω π i
  have happend := walkCost_append ω ρ (π.drop i)
  have hcost : walkCost ω π ≤ walkCost ω (ρ.append (π.drop i)) := by
    rcases hπ with ⟨hp, hmin⟩ | ⟨_, _, hp, hmin⟩ | ⟨_, hmin⟩
    · have h := profileRoot_regFlat_le_walk μ t (deriv (slopeCost μ) t) N j ω
        (ρ.append (π.drop i)) (hρ.append (profileRoot_strip_drop hp i))
      have hto := EReal.toReal_le_toReal h hbot.ne' (EReal.coe_ne_top _)
      rw [EReal.toReal_coe, reducedCost,
        show vtx N j - vtx 0 0 = vtx N j by rw [profileRoot_vtx_origin, sub_zero], ← hmin] at hto
      exact_mod_cast (sub_le_sub_iff_right _).mp hto
    · rw [← ENNReal.coe_le_coe, hmin]
      exact stripTime_le_walkCost 0 N ω _ (hρ.append (profileRoot_strip_drop hp i))
    · rw [hmin]
      exact passageTime_le_walkCost ω _
  rw [← hc, happend] at hcost
  exact le_of_add_le_add_right hcost

/-- A plane geodesic allows replacement of a prefix by every lattice walk. -/
theorem profileRoot_free_prefix_le {ω : Config 1} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : walkCost ω π = passageTime ω x y)
    (i : ℕ) (ρ : (latticeGraph 1).Walk x (π.getVert i)) :
    walkCost ω (π.take i) ≤ walkCost ω ρ := by
  have h := passageTime_le_walkCost ω (ρ.append (π.drop i))
  rw [← hπ, ← walkCost_take_add_drop ω π i, walkCost_append] at h
  exact le_of_add_le_add_right h

/-- Lower bounds on two consecutive pieces can be compared with the cost of a substitute prefix. -/
theorem profileRoot_twoPieces_le (μ : PtNorm 1) (t : ℝ) (N : ℕ) {j : ℤ}
    (ω : Config 1) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j))
    (hπ : IsProfileRootMinimizer μ t N ω π)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω)
    {i k : ℕ} (hik : i ≤ k)
    (hN : (π.getVert k).1 ≤ N) :
    (passageTime ω (vtx 0 0) (π.getVert i) : ℝ≥0∞) +
      (passageTime ω (π.getVert i) (π.getVert k) : ℝ≥0∞) ≤
        stripTime 0 (π.getVert k).1 ω (vtx 0 0) (π.getVert k) := by
  refine le_iInf₂ fun ρ hρ => ?_
  have hprefix := profileRoot_prefix_le μ t N ω π hπ hbot k ρ
    (fun d hd => stripEdgeSet_mono (a' := 0) (b' := N) le_rfl hN (hρ d hd))
  let p := π.take k
  have hp : p.getVert i = π.getVert i := by
    rw [Walk.take_getVert, min_eq_right hik]
  have h₁ := passageTime_le_walkCost ω (p.take i)
  have h₂ := passageTime_le_walkCost ω (p.drop i)
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← hp]
  exact ((add_le_add h₁ h₂).trans_eq (walkCost_take_add_drop ω p i)).trans hprefix

end FPPCurvature
