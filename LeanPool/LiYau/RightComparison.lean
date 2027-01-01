/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Endpoint comparison from interior forward variations -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.Envelope
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K : Set Y} {U : Set X} {φ : X → Y → ℝ} {a : X → Y} {x : X}

theorem right_gain {g : ℝ → ℝ} {a L t : ℝ} (p : -L < a) (d : HasDerivAt g a t) :
    ∀ᶠ y in 𝓝[>] t, g t + L*t < g y + L*y := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
  filter_upwards [h.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with y hy i
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr (show t < y from i))] at hy
  linarith

theorem compare_right {g : ℝ → ℝ} {a b L : ℝ} (s : a ≤ b) (c : ContinuousOn g (Icc a b))
    (p : ∀ t ∈ Ico a b, ∀ᶠ y in 𝓝[>] t, g t + L * t < g y + L * y) :
    g a + L*a ≤ g b + L*b := by
  obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr s)
    (show ContinuousOn (fun t => g t + L*t) (Icc a b) from
      c.add (continuousOn_const.mul continuousOn_id))
  rcases ht.2.eq_or_lt with rfl|e
  · exact m (left_mem_Icc.mpr s)
  have eventuallyAfter : ∀ᶠ y in 𝓝[>] t, t < y := self_mem_nhdsWithin
  have eventuallyBefore : ∀ᶠ y in 𝓝[>] t, y < b :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)
  obtain ⟨y, h, i, j⟩ :=
    ((p t ⟨ht.1, e⟩).and (eventuallyAfter.and eventuallyBefore)).exists
  exact (h.not_ge (m ⟨ht.1.trans (show t < y from i).le,(show y < b from j).le⟩)).elim

theorem compare_interior {g : ℝ → ℝ} {b : ℝ} (s : 0 ≤ b) (c : ContinuousOn g (Icc 0 b))
    (p : ∀ t ∈ Ioo 0 b, ∀ᶠ y in 𝓝[>] t, g t - g y ≤ y - t) :
    g 0 - g b ≤ b := by
  rcases s.eq_or_lt with e|e
  · subst b; simp
  by_contra! h
  obtain ⟨L,l,r⟩ := exists_between (show 1 < (g 0 - g b)/b by rwa [lt_div_iff₀ e,one_mul])
  rw [lt_div_iff₀ e] at r
  have u := c.continuousWithinAt (left_mem_Icc.mpr s)
  have v : Tendsto (fun t => g t + L*t) (𝓝[>] 0) (𝓝 (g 0 + L*0)) :=
    (u.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT e)).add (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_const.mul continuous_id |>.tendsto _))
  obtain ⟨a,j,k⟩ := ((v.eventually (lt_mem_nhds
    (show g b + L*b < g 0 + L*0 by linarith))).and (Ioo_mem_nhdsGT e)).exists
  apply j.not_ge
  refine compare_right k.2.le (c.mono (Icc_subset_Icc k.1.le le_rfl)) ?_
  intro t ht
  filter_upwards [p t ⟨k.1.trans_le ht.1,ht.2⟩,self_mem_nhdsWithin] with y hy i
  nlinarith [show t < y from i]

end
end LiYau.Envelope
