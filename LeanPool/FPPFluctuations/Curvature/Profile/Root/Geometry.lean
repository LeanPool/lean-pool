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
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Ring

/-! Strip competitors and tangent charges for the estimates rooted at the origin. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance.Infra.FPP

theorem profileRoot_regLinear_eq (μ : PtNorm 1) (t p : ℝ) (x y : Vertex 1) :
    regLinear μ t p x y = tangentLine μ t p (y - x) := by
  simp only [regLinear, scLinear, tangentLine, mul_comm (slopeCost μ t)]

theorem profileRoot_regStripCost_eq (μ : PtNorm 1) (t p : ℝ) (N : ℕ) (j : ℤ)
    (ω : Config 1) :
    regStripCost μ t p 0 N 0 j ω =
      (stripTime 0 N ω (vtx 0 0) (vtx N j) : EReal) -
        (tangentLine μ t p (vtx N j - vtx 0 0) : EReal) := by
  have hn : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  simp only [regStripCost, min_eq_left hn, max_eq_right hn, ite_eq_left hn,
    profileRoot_regLinear_eq]

theorem profileRoot_regFlat_le_walk (μ : PtNorm 1) (t p : ℝ) (N : ℕ) (j : ℤ)
    (ω : Config 1) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j))
    (hπ : IsStripWalk 0 N π) :
    regFlat μ t p 0 N 0 ω ≤ (reducedCost μ t p ω π : EReal) := by
  refine (iInf_le (fun j => regStripCost μ t p 0 N 0 j ω) j).trans ?_
  rw [profileRoot_regStripCost_eq, reducedCost, EReal.coe_sub]
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost 0 N ω π hπ)
  exact EReal.sub_le_sub (by simpa only [EReal.coe_nnreal_eq_coe_real] using h) le_rfl

/-- A lower bound for all crossings bounds the extended-real infimum. -/
theorem profileRoot_le_regFlat (μ : PtNorm 1) (t p : ℝ) (N : ℕ) (ω : Config 1)
    (R : ℝ)
    (hwalk : ∀ j (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
      IsStripWalk 0 N π → R ≤ reducedCost μ t p ω π) :
    (R : EReal) ≤ regFlat μ t p 0 N 0 ω := by
  refine le_iInf fun j => ?_
  rw [profileRoot_regStripCost_eq]
  let T := stripTime 0 N ω (vtx 0 0) (vtx N j)
  let a := tangentLine μ t p (vtx N j - vtx 0 0)
  change _ ≤ (T : EReal) - (a : EReal)
  by_cases hT : T = ⊤
  · simp [hT]
  have h : ENNReal.ofReal (R + a) ≤ T := by
    refine le_iInf₂ fun π hπ => ?_
    have hp := hwalk j π hπ
    change R ≤ (walkCost ω π : ℝ) - a at hp
    simpa only [ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (show R + a ≤ (walkCost ω π : ℝ) by linarith)
  have hlo : R + a ≤ T.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hT).mp h
  rw [← EReal.coe_toReal (x := (T : EReal)) (by simpa using hT) (by simp),
    EReal.toReal_coe_ennreal, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith only [hlo]

theorem profileRoot_round_offset (t : ℝ) (N : ℕ) :
    |lineOffset t 0 (vtx N (round ((N : ℝ) * t)))| ≤ 1 / 2 := by
  simpa only [lineOffset, vtx, sub_zero, Int.cast_natCast, mul_comm t, abs_sub_comm] using
    abs_sub_round ((N : ℝ) * t)

/-- The horizontal edge gives an admissible width-one crossing. -/
theorem profileRoot_exists_unit_walk :
    ∃ π : (latticeGraph 1).Walk (vtx 0 0) (vtx 1 0),
      IsStripWalk 0 1 π ∧ π.IsTrail ∧ π.length = 1 := by
  have ha : (latticeGraph 1).Adj (vtx 0 0) (vtx 1 0) :=
    latticeGraph_adj_add_longitudinal (vtx 0 0)
  refine ⟨ha.toWalk, ?_, ?_, rfl⟩
  · intro d hd
    have he : d = ⟨(vtx 0 0, vtx 1 0), ha⟩ := by
      simpa only [Adj.darts_toWalk, List.mem_singleton] using hd
    subst d
    constructor
    · intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact (show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 by decide)
      · exact (show (0 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 1 by decide)
    · rintro ⟨c, _, hc⟩
      have h₀ : (0 : ℤ) = c := hc _ (Sym2.mem_mk_left _ _)
      have h₁ : (1 : ℤ) = c := hc _ (Sym2.mem_mk_right _ _)
      omega
  · exact (Adj.isPath_toWalk ha).isTrail

/-- A uniform bound on the unit horizontal tangent charge in the slope chart. -/
theorem profileRoot_abs_unit_charge_le (μ : PtNorm 1) (t : ℝ) (ht : |t| ≤ 5 / 4) :
    |tangentLine μ t (deriv (slopeCost μ) t) (vtx 1 0 - vtx 0 0)| ≤
      |slopeCost μ 0| + (5 / 2) * μ.val (pt2 0 1) := by
  have hm : 0 ≤ μ.val (pt2 0 1) := apply_nonneg μ.val _
  have hLip : LipschitzWith (μ.val (pt2 0 1)).toNNReal (slopeCost μ) := by
    apply LipschitzWith.of_dist_le'
    intro x y
    simpa only [Real.dist_eq] using abs_slopeCost_sub_le μ x y
  have hp := norm_deriv_le_of_lipschitz (x₀ := t) hLip
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ hm] at hp
  have hg := abs_add_le (slopeCost μ t - slopeCost μ 0) (slopeCost μ 0)
  rw [sub_add_cancel] at hg
  have hs := abs_slopeCost_sub_le μ t 0
  rw [sub_zero] at hs
  have hbound := mul_le_mul hp ht (abs_nonneg _) hm
  have htbound := mul_le_mul_of_nonneg_left ht hm
  change |slopeCost μ t * (↑((1 : ℤ) - 0) : ℝ) +
    deriv (slopeCost μ) t * ((↑((0 : ℤ) - 0) : ℝ) - t * ↑((1 : ℤ) - 0))| ≤ _
  simp only [sub_zero, Int.cast_one, mul_one, sub_self, Int.cast_zero, zero_sub]
  have h := abs_add_le (slopeCost μ t) (deriv (slopeCost μ) t * -t)
  rw [abs_mul, abs_neg] at h
  linarith only [hg, hs, hbound, htbound, h]

end FPPCurvature
