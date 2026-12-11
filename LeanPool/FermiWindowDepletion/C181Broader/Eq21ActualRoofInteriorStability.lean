/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofHausdorff
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Eq21 Actual Roof Interior Stability -/

public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology

namespace C181Broader

/-- A full ball in one native compact fits pointwise in a nearby convex
compact at its center, quantified by the genuine Hausdorff distance.
Hahn--Banach separation plus the dual norm gives the exact interior
stability; no false all-boundary convergence is asserted. -/
theorem eq21_actual_hausdorff_ball_center_mem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L : NonemptyCompacts E) (hl : Convex ℝ (L : Set E)) (x : E)
    {r e : ℝ} (hr : 0 < r) (he : 0 < e) (her : e < r)
    (hball : Metric.closedBall x r ⊆ (K : Set E))
    (hclose : dist K L < e) : x ∈ (L : Set E) := by
  by_contra hOut
  obtain ⟨f, c, hfL, hfx⟩ := geometric_hahn_banach_closed_point hl L.isCompact.isClosed hOut
  have hfpos : 0 < ‖f‖ := by
    apply norm_pos_iff.mpr
    intro hf
    obtain ⟨y, hy⟩ := L.nonempty
    have h := hfL y hy
    rw [hf, zero_apply] at h hfx
    exact (lt_asymm h) hfx
  have hclose' : Metric.hausdorffDist (K : Set E) (L : Set E) < e := hclose
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
    K.isCompact.isBounded L.isCompact.isBounded
  have heval (v : E) (hv : ‖v‖ ≤ r) : f v ≤ ‖f‖*e := by
    have hz : x + v ∈ (K : Set E) := hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hv)
    obtain ⟨y, hy, hdy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hz hclose' hfin
    have hlt : f y < f x := (hfL y hy).trans hfx
    have ht : f v ≤ f ((x + v)-y) := by rw [map_sub, map_add]; linarith only [hlt]
    calc
      _ ≤ _ := ht
      _ ≤ ‖f ((x + v)-y)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖f‖*‖(x + v)-y‖ := f.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hdy.le) (norm_nonneg _)
  have habs (v : E) (hv : ‖v‖ ≤ r) : ‖f v‖ ≤ ‖f‖*e := by
    have hneg := heval (-v) (by rwa [norm_neg])
    rw [map_neg] at hneg
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_le.mp hneg, heval v hv⟩
  have hn : ‖f‖ ≤ ‖f‖*e / r := by
    apply f.opNorm_le_bound (div_nonneg (mul_nonneg (norm_nonneg _) he.le) hr.le)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t := r/‖v‖
    have ht : 0 < t := div_pos hr hvp
    have hvb : ‖t • v‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hvp.ne']
    have ha := habs (t • v) hvb
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le] at ha
    have ha' := mul_le_mul_of_nonneg_right ha hvp.le
    have hh : t*‖f v‖*‖v‖ = r*‖f v‖ := by dsimp only [t]; field_simp
    rw [hh] at ha'
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hr).2 (by simpa only [mul_comm ‖f v‖ r] using ha')
  have hlt : ‖f‖*e / r < ‖f‖ :=
    (div_lt_iff₀ hr).2 (mul_lt_mul_of_pos_left her hfpos)
  exact (not_lt_of_ge hn) hlt

/-- Every genuine interior point of the physical Hausdorff limit is a
member of every sufficiently late convex roof. -/
theorem eq21_actual_interior_eventually_mem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ → NonemptyCompacts E) (L : NonemptyCompacts E)
    (hK : Tendsto K atTop (𝓝 L)) (hc : ∀ n, Convex ℝ (K n : Set E))
    (x : E) (hx : x ∈ interior (L : Set E)) : ∀ᶠ n in atTop, x ∈ (K n : Set E) := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have hB : Metric.closedBall x t ⊆ (L : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans (hBall.trans interior_subset)
  have hev := (tendsto_iff_dist_tendsto_zero.1 hK).eventually (Iio_mem_nhds (half_pos ht))
  filter_upwards [hev] with n hn
  exact eq21_actual_hausdorff_ball_center_mem L (K n) (hc n) x ht (half_pos ht)
    (half_lt_self ht) hB (by rw [dist_comm]; exact hn)

/-- Off the limiting closed set, membership in approximating roofs is
eventually false. This needs no convexity. -/
theorem eq21_actual_exterior_eventually_not_mem {E : Type*} [MetricSpace E]
    (K : ℕ → NonemptyCompacts E) (L : NonemptyCompacts E)
    (hK : Tendsto K atTop (𝓝 L)) (x : E)
    (hx : x ∉ (L : Set E)) : ∀ᶠ n in atTop, x ∉ (K n : Set E) := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.1 L.isCompact.isClosed.isOpen_compl x hx
  have hev := (tendsto_iff_dist_tendsto_zero.1 hK).eventually (Iio_mem_nhds hr)
  filter_upwards [hev] with n hn hxK
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (K n).nonempty
    L.nonempty (K n).isCompact.isBounded L.isCompact.isBounded
  obtain ⟨y, hy, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hxK hn hfin
  exact hBall (by rw [Metric.mem_ball, dist_comm]; exact hd) hy

end C181Broader
