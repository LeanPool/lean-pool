/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.ScPen.Gap
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A uniform supporting-plane gap for terminal displacements outside the bounded-slope window. -/

public section

namespace FPPLattice

open CurvatureVariance Set Filter
open scoped Topology

private theorem powTree_symmSecant_tendsto (μ : PtNorm 1) {t : ℝ}
    (ht : DifferentiableAt ℝ (slopeCost μ) t) :
    Tendsto (symmSecant μ t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (slopeCost μ) t)) := by
  let f := slopeCost μ
  have hp : Tendsto (fun u : ℝ => (f (t + u) - f t) / u) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv f t)) := by
    simpa only [f, div_eq_inv_mul, smul_eq_mul] using ht.hasDerivAt.tendsto_slope_zero
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ hz => ne_of_gt hz
  have h₁ := hp.mono_left hfilter
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun u : ℝ => -u) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
        continuous_neg.continuousAt
      rw [neg_zero] at h
      exact h.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
      exact neg_ne_zero.mpr (ne_of_gt (show 0 < u from hu))
  have h₂ : Tendsto (fun u : ℝ => (f (t + -u) - f t) / -u) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv f t)) := hp.comp hneg
  have h := (h₁.add h₂).div_const 2
  rw [show (deriv f t + deriv f t) / 2 = deriv f t by ring] at h
  refine h.congr' ?_
  filter_upwards with u
  rw [div_neg, ← sub_eq_add_neg, ← sub_div, div_div, symmSecant, sub_eq_add_neg t u]
  simp only [f, sub_sub_sub_cancel_right, mul_comm u]

theorem powTree_exists_far_tangent_gap (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) :
    ∃ c : ℝ, 0 < c ∧ ∀ {t X Y : ℝ}, |t| ≤ 3 / 2 → DifferentiableAt ℝ (slopeCost μ) t →
      0 ≤ X → X / 4 ≤ |Y - t * X| →
      powTangent μ t (pt2 X Y) + c * (|X| + |Y|) ≤ μ.val (pt2 X Y) := by
  obtain ⟨c, r, hc, hr, hgap⟩ := sc_exists_shape_gap μ hstrict (1 / 11) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro t X Y ht hd hX hfar
  have hsum : (1 / 11 : ℝ) * (|X| + |Y|) ≤ |Y - t * X| := by
    have htX : |t * X| ≤ (3 / 2) * X := by
      rw [abs_mul, abs_of_nonneg hX]
      exact mul_le_mul_of_nonneg_right ht hX
    have hY := abs_add_le (Y - t * X) (t * X)
    rw [sub_add_cancel] at hY
    rw [abs_of_nonneg hX]
    linarith only [hY, htX, hfar]
  have h := (powTree_symmSecant_tendsto μ hd).mul_const (Y - t * X)
  have hconst : Tendsto (fun _ : ℝ => X * slopeCost μ t) (𝓝[>] (0 : ℝ))
      (𝓝 (X * slopeCost μ t)) := tendsto_const_nhds
  have htend := (hconst.add h).add_const (c * (|X| + |Y|))
  rw [powTree_tangent_pt2]
  apply le_of_tendsto htend
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < r :=
    (eventually_lt_nhds hr).filter_mono inf_le_left
  filter_upwards [hpos, hsmall] with u hu hu'
  exact hgap t u X Y (ht.trans (by norm_num)) hu hu'.le hX hsum

end FPPLattice
