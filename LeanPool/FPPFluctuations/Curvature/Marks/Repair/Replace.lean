/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds and approximate minimizers for one-layer replacements. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem repair_cutSite_sub (L : ℕ) (i y w : ℤ) :
    cutSite L (i + 1) w - cutSite L i y = vtx L (w - y) := by
  apply Prod.ext
  · change (i + 1) * (L : ℤ) - i * L = L
    ring
  · rfl

theorem repair_layerKernel_eq_cutReduced {μ : PtNorm 1} {t : ℝ} {L : ℕ}
    (i y w : ℤ) (ω : Config 1)
    (hprice : kernelPrice μ t (vtx L (w - y)) =
      tangentLine μ t (deriv (slopeCost μ) t) (vtx L (w - y))) :
    layerKernel μ t L i ω y w = cutReduced μ t L ω i (i + 1) y w := by
  rw [layerKernel, cutReduced, repair_cutSite_sub, hprice]

theorem repair_layerKernel_le_walk {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i y w : ℤ}
    (ω : Config 1) (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L (i + 1) w))
    (hp : IsLayeredWalk L i (i + 1) p) :
    layerKernel μ t L i ω y w ≤ (kernelCost μ t ω p : EReal) := by
  rw [kernelCost, layerKernel, EReal.coe_sub, repair_cutSite_sub, ← EReal.coe_nnreal_eq_coe_real]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le p hp)) le_rfl

theorem repair_exists_walk_of_layerKernel_lt {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i y w : ℤ}
    {ω : Config 1} {r : ℝ} (h : layerKernel μ t L i ω y w < (r : EReal)) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L (i + 1) w),
      IsLayeredWalk L i (i + 1) p ∧ kernelCost μ t ω p < r := by
  let c := kernelPrice μ t (vtx L (w - y))
  have hlt : (layeredTime L i (i + 1) ω y w : EReal) < ((r + c : ℝ) : EReal) := by
    change (layeredTime L i (i + 1) ω y w : EReal) - (c : EReal) < (r : EReal) at h
    rw [EReal.coe_add, ← EReal.sub_add_cancel (a := (layeredTime L i (i + 1) ω y w : EReal))
      (b := c)]
    exact EReal.add_lt_add_right_coe h c
  have hr : 0 ≤ r + c :=
    EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hlt.le)
  have h' : layeredTime L i (i + 1) ω y w < ENNReal.ofReal (r + c) := by
    apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hr]
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp h'
  obtain ⟨hl, hcost⟩ := iInf_lt_iff.mp hp
  refine ⟨p, hl, ?_⟩
  have hh := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hcost
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal hr] at hh
  rw [kernelCost, repair_cutSite_sub]
  exact sub_lt_iff_lt_add.mpr hh

theorem repair_lineOffset_crossing (t : ℝ) (L : ℕ) (i y w : ℤ) :
    lineOffset t 0 (cutSite L (i + 1) w - cutSite L i y) = (w : ℝ) - y - t * L := by
  rw [repair_cutSite_sub]
  simp only [lineOffset, vtx, Int.cast_sub, Int.cast_natCast, sub_zero]

/-- At the slope line through the entrance, the height parameter of the one-layer test
depends only on the transverse displacement of the exit. -/
theorem repair_profileH_crossing (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i y w : ℤ) :
    profileH μ t (y - t * (i * L)) L (cutSite L i y) (cutSite L (i + 1) w) =
      2 + |(w : ℝ) - y - t * L| / scaleW μ L t := by
  have hy : lineOffset t (y - t * (i * L)) (cutSite L i y) = 0 := by
    simp only [lineOffset, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
    ring
  have hw : lineOffset t (y - t * (i * L)) (cutSite L (i + 1) w) = (w : ℝ) - y - t * L := by
    simp only [lineOffset, cutSite, vtx, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one]
    ring
  rw [profileH, hy, hw, abs_zero, zero_add]

theorem repair_crossing_bounds_of_tests {μ : PtNorm 1} {t : ℝ} {L : ℕ}
    {i y w : ℤ} {c₁ uStar ε Cε z : ℝ} {ω : Config 1} (hL : (0 : ℝ) < L) (hε : ε ≤ 1)
    (htests : IntervalTests μ t (y - t * (i * L)) L i (i + 1) c₁ uStar ε Cε z ω)
    (hshape : |(w : ℝ) - y - t * L| ≤ uStar * L)
    (hK : 0 ≤ profileK μ t L ((w : ℝ) - y - t * L))
    (hprice : kernelPrice μ t (vtx L (w - y)) =
      tangentLine μ t (deriv (slopeCost μ) t) (vtx L (w - y))) :
    let E := Cε * (z + Real.log 3 +
      Real.log (2 + |(w : ℝ) - y - t * L| / scaleW μ L t)) ^ Cε * scaleR μ L t
    ((-E : ℝ) : EReal) ≤ layerKernel μ t L i ω y w ∧
      layerKernel μ t L i ω y w ≤
        (((1 + ε) * profileK μ t L ((w : ℝ) - y - t * L) + E : ℝ) : EReal) := by
  dsimp only
  have hlen : (((i + 1 : ℤ) : ℝ) - (i : ℝ)) * L = L := by push_cast; ring
  have hlt : i < i + 1 := by omega
  have hlow := htests.2.1 i (i + 1) le_rfl hlt le_rfl y w
  have hhigh := htests.2.2 i (i + 1) le_rfl hlt le_rfl y w
  rw [repair_lineOffset_crossing, hlen, testError, div_self hL.ne',
    show (2 : ℝ) + 1 = 3 by norm_num, repair_profileH_crossing] at hlow hhigh
  rw [repair_layerKernel_eq_cutReduced i y w ω hprice]
  refine ⟨le_trans ?_ hlow, hhigh hshape⟩
  exact EReal.coe_le_coe_iff.mpr (le_sub_iff_add_le.mpr (by
    linarith only [mul_nonneg (sub_nonneg.mpr hε) hK]))

end FPPCurvature
