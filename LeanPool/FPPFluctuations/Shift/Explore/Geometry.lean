/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Tactic.Linarith

/-! Compact cell neighborhoods and local finiteness of the exploration in the strip. -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Shift
open Strip

private theorem exploration_closed_strip (n : ℝ) : IsClosed (strip n) := by
  exact (isClosed_le continuous_const Pt.continuous_lon).inter
    (isClosed_le Pt.continuous_lon continuous_const)

private theorem exploration_cell_bounds {n : ℝ} {i : ℤ × ℤ} {x : Pt 1}
    (hx : x ∈ cellK n i) :
    |(i.1 : ℝ) - Pt.lon x| ≤ 4 ∧ |(i.2 : ℝ) - Pt.tr x 0| ≤ 4 := by
  have ht := cthickening_subset_thickening' (δ₁ := 2) (δ₂ := 3)
    (by norm_num) (by norm_num) (Array.cell i) hx.1
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp ht
  have hx1 := Infra.Slab.abs_lon_sub_le x y
  have hx2 := Paper.Proofs.Labels.abs_tr_sub_le_dist x y 0
  change Pt.lon y ∈ Ico (i.1 : ℝ) (i.1 + 1) ∧ Pt.tr y 0 ∈ Ico (i.2 : ℝ) (i.2 + 1) at hy
  constructor
  · rw [abs_le] at hx1 ⊢
    exact ⟨by linarith [hy.1.1, hy.1.2], by linarith [hy.1.1, hy.1.2]⟩
  · rw [abs_le] at hx2 ⊢
    exact ⟨by linarith [hy.2.1, hy.2.2], by linarith [hy.2.1, hy.2.2]⟩

theorem exploration_cellK_isClosed (n : ℝ) (i : ℤ × ℤ) : IsClosed (cellK n i) :=
  isClosed_cthickening.inter (exploration_closed_strip n)

theorem exploration_cellK_finite_hits (n : ℝ) (z : Pt 1) (r : ℝ) :
    {i : ℤ × ℤ | (cellK n i ∩ closedBall z r).Nonempty}.Finite := by
  refine ((finite_Icc (⌈Pt.lon z - (r + 4)⌉ : ℤ) ⌊Pt.lon z + (r + 4)⌋).prod
    (finite_Icc (⌈Pt.tr z 0 - (r + 4)⌉ : ℤ) ⌊Pt.tr z 0 + (r + 4)⌋)).subset ?_
  rintro i ⟨x, hx, hr⟩
  have h := exploration_cell_bounds hx
  have h₁ := (Infra.Slab.abs_lon_sub_le x z).trans (mem_closedBall.mp hr)
  have h₂ := (Paper.Proofs.Labels.abs_tr_sub_le_dist x z 0).trans (mem_closedBall.mp hr)
  rw [abs_le] at h₁ h₂
  rw [abs_le] at h
  refine ⟨⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩,
    ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩⟩
  · linarith [h.1.1, h₁.1]
  · linarith [h.1.2, h₁.2]
  · linarith [(abs_le.mp h.2).1, h₂.1]
  · linarith [(abs_le.mp h.2).2, h₂.2]

theorem exploration_cellK_isCompact (n : ℝ) (i : ℤ × ℤ) : IsCompact (cellK n i) := by
  have hb : ∀ x ∈ cellK n i, dist x (label i) ≤ 8 := by
    intro x hx
    have h := exploration_cell_bounds hx
    have h₁ : |Pt.lon x - Pt.lon (label i)| ≤ 4 := by
      simpa [label, pt, abs_sub_comm] using h.1
    have h₂ : |Pt.tr x 0 - Pt.tr (label i) 0| ≤ 4 := by
      simpa [label, pt, Pt.tr_mk, EuclideanSpace.single, PiLp.single_apply, abs_sub_comm] using h.2
    have he := Paper.Proofs.Labels.dist_sq_eq_lon_tr x (label i)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply] at he
    rw [← sq_abs (Pt.lon x - Pt.lon (label i)), ← sq_abs (Pt.tr x 0 - Pt.tr (label i) 0)] at he
    nlinarith [abs_nonneg (Pt.lon x - Pt.lon (label i)),
      abs_nonneg (Pt.tr x 0 - Pt.tr (label i) 0), dist_nonneg (x := x) (y := label i)]
  exact (isCompact_closedBall (label i) 8).of_isClosed_subset (exploration_cellK_isClosed n i)
    (fun x hx => mem_closedBall.mpr (hb x hx))

theorem exploration_isClosed_union (n : ℝ) (s : Set (ℤ × ℤ)) :
    IsClosed (⋃ i : s, cellK n i) := by
  apply LocallyFinite.isClosed_iUnion _ (fun i : s => exploration_cellK_isClosed n i)
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  refine ((exploration_cellK_finite_hits n x 1).preimage Subtype.val_injective.injOn).subset ?_
  rintro i ⟨y, hy, hz⟩
  exact ⟨y, hy, ball_subset_closedBall hz⟩

theorem exploration_cellK_of_near {n : ℝ} {i : ℤ × ℤ} {x : Pt 1} (hx : x ∈ strip n)
    (h : (cthickening (1 / 4) (Array.cell i) ∩ ball x (5 / 4)).Nonempty) :
    x ∈ cellK n i := by
  obtain ⟨y, hy, hyx⟩ := h
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (δ₁ := 1 / 4) (δ₂ := 1 / 2)
      (by norm_num) (by norm_num) (Array.cell i) hy)
  refine ⟨mem_cthickening_of_dist_le x z 2 _ hz ?_, hx⟩
  have ht := dist_triangle x y z
  rw [dist_comm x y] at ht
  have hxy := mem_ball.mp hyx
  linarith

end FPPFluctuations.Shift
