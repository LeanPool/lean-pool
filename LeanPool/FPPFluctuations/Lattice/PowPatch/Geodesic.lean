/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Dyadic regularity gives finite minimization for strip geodesics in a fixed configuration. -/

public section

open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem powPatch_walk_support_bounded {μ : PtNorm 1} {n K : ℕ} {x u : Vertex 1}
    {A a l C : ℝ} {ω : Config 1} (hA : 0 < A) (ha : 0 < a) (hx : InStrip 0 n x)
    (hreg : PowRegularFrom μ n x K A a l ω) :
    ∃ B : ℕ, ∀ {v : Vertex 1} (p : (latticeGraph 1).Walk u v), (walkCost ω p : ℝ) ≤ C →
      ∀ w ∈ p.support, w ∈ stripCompareBox x B := by
  obtain ⟨b, _, hb, _, hμ⟩ := PtNorm.exists_bounds μ
  let d := b / (2 * A)
  have hd : 0 < d := by positivity
  obtain ⟨M, _, hM⟩ := powPatch_local_estimates A a d hA ha hd
  let H := max M (max l ‖point u - point x‖)
  refine ⟨⌈2 * (C + b * ‖point u - point x‖) / b + H⌉₊, ?_⟩
  intro v p hp w hw
  let W := ‖point w - point x‖
  let R := max H W
  have hMR : M ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hlR : l ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have huR : ‖point u - point x‖ ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hW : W ≤ R := le_max_right _ _
  have hH₀ : 0 ≤ H := (norm_nonneg _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hRH : R ≤ H + W := max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left hH₀)
  have hd' : A * d = b / 2 := by dsimp [d]; field_simp
  have hlow := (abs_le.mp (hM hx hreg hMR hlR huR hW).1).1
  rw [hd'] at hlow
  obtain ⟨j, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hpass : (passageTime ω u (p.getVert j) : ℝ) ≤ C :=
    (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (p.take j))).trans
      ((locTest_real_walkCost_take_le ω p j).trans hp)
  have htri : W ≤ ‖point (p.getVert j) - point u‖ + ‖point u - point x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hnorm := (hμ (point (p.getVert j) - point u)).1
  have hmul := mul_le_mul_of_nonneg_left htri hb.le
  have hRmul := mul_le_mul_of_nonneg_left hRH (by positivity : 0 ≤ b / 2)
  apply stripCompare_mem_box
  refine le_trans ?_ (Nat.le_ceil _)
  change W ≤ 2 * (C + b * ‖point u - point x‖) / b + H
  rw [← sub_le_iff_le_add, le_div_iff₀ hb]
  nlinarith only [hlow, hpass, hnorm, hmul, hRmul]

/-- Regularity at arbitrarily large dyadic radii supplies a simple minimizing strip walk
between any two strip vertices, even in a deterministic configuration. -/
theorem powPatch_exists_strip_geodesic {μ : PtNorm 1} {n K : ℕ} {x u v : Vertex 1}
    {A a l : ℝ} {ω : Config 1} (hn : 2 ≤ n) (hA : 0 < A) (ha : 0 < a) (hx : InStrip 0 n x)
    (hreg : PowRegularFrom μ n x K A a l ω) (hu : InStrip 0 n u) (hv : InStrip 0 n v) :
    ∃ p : (latticeGraph 1).Walk u v, IsStripWalk 0 n p ∧ p.IsPath ∧
      (walkCost ω p : ℝ≥0∞) = stripTime 0 n ω u v := by
  classical
  have hn' : 0 + 2 ≤ (n : ℤ) := by exact_mod_cast hn
  obtain ⟨q, hq, _, _⟩ := exists_isStripWalk_isPath_length_le hn' hu hv
  obtain ⟨B, hB⟩ := powPatch_walk_support_bounded (u := u) (C := (walkCost ω q : ℝ))
    hA ha hx hreg
  let candidates := ((latticeGraph 1).finsetWalkLengthLT (stripCompareBox x B).card u v).filter
    (fun p => IsStripWalk 0 n p ∧ p.IsPath)
  have hmem {p : (latticeGraph 1).Walk u v} (hp : IsStripWalk 0 n p)
      (hc : walkCost ω p ≤ walkCost ω q) : p.bypass ∈ candidates := by
    have hcheap : walkCost ω p.bypass ≤ walkCost ω q := (walkCost_bypass_le ω p).trans hc
    have hsub : p.bypass.support.toFinset ⊆ stripCompareBox x B :=
      fun w hw => hB p.bypass (NNReal.coe_le_coe.mpr hcheap) w (List.mem_toFinset.mp hw)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup p.bypass_isPath.support_nodup, Walk.length_support] at hcard
    exact Finset.mem_filter.mpr ⟨mem_finsetWalkLengthLT_iff.mpr (by omega), hp.bypass,
      p.bypass_isPath⟩
  obtain ⟨p, hp, hmin⟩ := candidates.exists_min_image (walkCost ω) ⟨q.bypass, hmem hq le_rfl⟩
  obtain ⟨hps, hpath⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨p, hps, hpath, le_antisymm (le_iInf₂ fun r hr => ?_)
    (stripTime_le_walkCost 0 n ω p hps)⟩
  apply ENNReal.coe_le_coe.mpr
  rcases le_or_gt (walkCost ω r) (walkCost ω q) with hcheap | hcost
  · exact (hmin _ (hmem hr hcheap)).trans (walkCost_bypass_le ω r)
  · exact ((hmin _ (hmem hq le_rfl)).trans (walkCost_bypass_le ω q)).trans hcost.le

end FPPLattice
